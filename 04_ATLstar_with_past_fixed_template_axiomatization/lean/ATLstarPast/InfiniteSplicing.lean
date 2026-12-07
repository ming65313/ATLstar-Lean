import ATLstarPast.LastStepSoundness

namespace ATLstarPast
open Expr Game
universe u

theorem propagate_back {p : Nat → Prop} {first last : Nat} (order : first ≤ last)
    (step : ∀ i, p (i + 1) → p i) (atLast : p last) : p first := by
  induction last with
  | zero =>
    have eq : first = 0 := by omega
    exact eq ▸ atLast
  | succ last ih =>
    by_cases eq : first = last + 1
    · exact eq ▸ atLast
    · exact ih (by omega) (step last atLast)

namespace Game

variable {n : Nat} (game : Game.{u} n) (lab : game.HistoryValuation)

structure RoundPrefix (root : game.Path) (start : Nat) (C : Coalition n)
    (original : game.Strategy) (a d : Formula n) where
  word : game.Path
  cut : Nat
  time : start ≤ cut
  same : game.SameHistory word root start
  before : ∀ j, start ≤ j → j < cut → game.FollowsAt start C original word j
  safe : ∀ j, start ≤ j → j < cut → game.HoldsWith lab a word j
  ready : game.HoldsWith lab d word cut

theorem dual_cycle (C : Coalition n) (a b c d alternative : Formula n)
    (ha : a.isState = true) (hc : c.isState = true)
    (shift : ∀ v k, game.HoldsWith lab alternative v (k + 1) →
      game.HoldsWith lab alternative v k)
    (premise : ∀ v k, game.HoldsWith lab d v k →
      game.HoldsWith lab (dual C (disj (untilF a (conj a b))
        (disj (untilF a (conj a (conj c (nextTime d)))) (conj (always a) alternative)))) v k)
    {root : game.Path} {start : Nat} (hd : game.HoldsWith lab d root start) :
    game.HoldsWith lab (dual C
      (disj (untilF a (conj a b)) (conj (always a) (disj (always (eventually c)) alternative))))
      root start := by
  classical
  apply (game.dual_holds _ _ _ _ _).mpr
  intro original
  apply Classical.byContradiction
  intro impossible
  let R := RoundPrefix game lab root start C original a d
  let runsafe (out : game.Path) := game.HoldsWith lab (disj (untilF a (conj a b))
    (conj (always a) (disj (always (eventually c)) alternative))) out start
  have extend (run : R) : ∃ next : R, run.cut < next.cut ∧
      game.SameHistory next.word run.word run.cut ∧
      game.HoldsWith lab c next.word (next.cut - 1) := by
    obtain ⟨out, follows, response⟩ := (game.dual_holds _ _ _ _ _).mp
      (premise run.word run.cut run.ready) (game.restrict original (game.earlier run.word.val start run.cut))
    have full := game.continue_outcome run.time run.same run.before follows
    have safe_before (j : Nat) (hj : start ≤ j) (hj' : j < run.cut) :
        game.HoldsWith lab a out j :=
      (game.state_history_invariant lab a ha
        (SameHistory.mono game follows.1 (Nat.le_of_lt hj'))).mpr (run.safe j hj hj')
    cases Game.holds_disj.mp response with
    | inl finish =>
      obtain ⟨last, hlast, hit, safe⟩ := finish
      apply False.elim (impossible ⟨out, full, Game.holds_disj.mpr (Or.inl
        ⟨last, Nat.le_trans run.time hlast, hit, fun j hj hj' => ?_⟩)⟩)
      by_cases prior : j < run.cut
      · exact safe_before j hj prior
      · exact safe j (by omega) hj'
    | inr response =>
      cases Game.holds_disj.mp response with
      | inl round =>
        obtain ⟨t, ht, hp, safe⟩ := round
        have safeThrough : ∀ j, start ≤ j → j < t + 1 → game.HoldsWith lab a out j := by
          intro j hj hj'
          by_cases prior : j < run.cut
          · exact safe_before j hj prior
          · by_cases equal : j = t
            · exact equal ▸ hp.1
            · exact safe j (by omega) (by omega)
        let next : R := ⟨out, t + 1, Nat.le_trans run.time (Nat.le_trans ht (Nat.le_succ t)),
          full.1, fun j hj _ => full.2 j hj, safeThrough, hp.2.2⟩
        exact ⟨next, show run.cut < t + 1 by omega, follows.1, by simpa [next] using hp.2.1⟩
      | inr forever =>
        have allA : game.HoldsWith lab (always a) out start := by
          apply Game.holds_always.mpr
          intro t ht
          by_cases prior : t < run.cut
          · exact safe_before t ht prior
          · exact Game.holds_always.mp forever.1 t (by omega)
        have alt := propagate_back run.time (shift out) forever.2
        exact (impossible ⟨out, full, Game.holds_disj.mpr
          (Or.inr ⟨allA, Game.holds_disj.mpr (Or.inr alt)⟩)⟩).elim
  let starting : R := ⟨root, start, Nat.le_refl _, SameHistory.refl game _ _,
    fun _ hj hj' => (Nat.not_lt_of_ge hj hj').elim,
    fun _ hj hj' => (Nat.not_lt_of_ge hj hj').elim, hd⟩
  let step (run : R) : R := Classical.choose (extend run)
  let sequence (i : Nat) : R := Nat.rec starting (fun _ run => step run) i
  have success (i : Nat) :
      (sequence i).cut < (sequence (i + 1)).cut ∧
      game.SameHistory (sequence (i + 1)).word (sequence i).word (sequence i).cut ∧
      game.HoldsWith lab c (sequence (i + 1)).word ((sequence (i + 1)).cut - 1) :=
    Classical.choose_spec (extend (sequence i))
  have bound (i : Nat) : start + i ≤ (sequence i).cut := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih => have := (success i).1; omega
  have monotone {i j : Nat} (hij : i ≤ j) : (sequence i).cut ≤ (sequence j).cut := by
    induction j with
    | zero =>
      have eq : i = 0 := by omega
      exact eq ▸ Nat.le_refl _
    | succ j ih =>
      by_cases eq : i = j + 1
      · exact eq ▸ Nat.le_refl _
      · exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (success j).1)
  have agrees {i j : Nat} (hij : i ≤ j) :
      game.SameHistory (sequence j).word (sequence i).word (sequence i).cut := by
    induction j with
    | zero =>
      have eq : i = 0 := by omega
      exact eq ▸ SameHistory.refl game _ _
    | succ j ih =>
      by_cases eq : i = j + 1
      · exact eq ▸ SameHistory.refl game _ _
      · have h' : i ≤ j := by omega
        exact SameHistory.trans game
          (SameHistory.mono game (success j).2.1 (monotone h')) (ih h')
  let diagonal (t : Nat) := (sequence t).word.val t
  have diagonal_eq (i j : Nat) (hj : j ≤ (sequence i).cut) :
      diagonal j = (sequence i).word.val j := by
    by_cases order : i ≤ j
    · exact agrees order j hj
    · exact (agrees (show j ≤ i by omega) j (by have := bound j; omega)).symm
  let limit : game.Path := ⟨diagonal, fun j => by
    have ht : j + 1 ≤ (sequence (j + 1)).cut := by have := bound (j + 1); omega
    rw [diagonal_eq (j + 1) j (by omega), diagonal_eq (j + 1) (j + 1) ht]
    exact (sequence (j + 1)).word.property j⟩
  have same (i : Nat) : game.SameHistory limit (sequence i).word (sequence i).cut :=
    fun j hj => diagonal_eq i j hj
  have follows : game.Outcome root start C original limit := by
    refine ⟨SameHistory.trans game (SameHistory.mono game (same 0) (sequence 0).time)
      (sequence 0).same, fun j hj => ?_⟩
    have ht : j + 1 ≤ (sequence (j + 1)).cut := by have := bound (j + 1); omega
    exact (game.followsAt_congr (SameHistory.mono game (same (j + 1)) ht)).mpr
      ((sequence (j + 1)).before j hj (by omega))
  have aForever : game.HoldsWith lab (always a) limit start := by
    apply Game.holds_always.mpr
    intro j hj
    have ht : j < (sequence (j + 1)).cut := by have := bound (j + 1); omega
    exact (game.state_history_invariant lab a ha
      (SameHistory.mono game (same (j + 1)) (Nat.le_of_lt ht))).mpr
      ((sequence (j + 1)).safe j hj ht)
  have recurring : game.HoldsWith lab (always (eventually c)) limit start := by
    apply Game.holds_always.mpr
    intro j _
    obtain ⟨inc, _, mark⟩ := success j
    have large := bound j
    refine Game.holds_eventually.mpr ⟨(sequence (j + 1)).cut - 1, by omega, ?_⟩
    exact (game.state_history_invariant lab c hc
      (SameHistory.mono game (same (j + 1)) (Nat.sub_le _ _))).mpr mark
  exact impossible ⟨limit, follows, Game.holds_disj.mpr
    (Or.inr ⟨aForever, Game.holds_disj.mpr (Or.inl recurring)⟩)⟩

end Game
end ATLstarPast



