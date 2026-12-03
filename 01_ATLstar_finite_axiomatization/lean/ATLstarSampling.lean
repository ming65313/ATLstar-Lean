import ATLstarLTL

/-! The sampling translation J of (c-4.2). At the last delimiter the sampled
clock stays there forever. Until ignores all intervening unmarked times. -/
namespace ATLstar.LTL.Sampling
variable {P : Nat → Prop}

structure Clock (P : Nat → Prop) where
  time : Nat → Nat
  marked : ∀ i, P (time i)
  advance : ∀ i, (time (i+1) = time i ∧ ∀ n, time i<n → ¬ P n) ∨
    (time i<time (i+1) ∧ ∀ n, time i<n → n<time (i+1) → ¬ P n)

private theorem first {T : Nat → Prop} (h : ∃ n, T n) : ∃ n, T n ∧ ∀ j, j<n → ¬ T j := by
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    classical
    by_cases prev : ∃ j, j<n ∧ T j
    · obtain ⟨j,hj,hp⟩ := prev
      exact ih j hj hp
    · exact ⟨n,hn,fun j hj hp => prev ⟨j,hj,hp⟩⟩

private noncomputable def nextMark (P : Nat → Prop) (k : Nat) : Nat := by
  classical
  exact if h : ∃ n, k<n ∧ P n then Classical.choose (first h) else k

private theorem next_spec (P : Nat → Prop) (k : Nat) :
    (nextMark P k=k ∧ ∀ n, k<n → ¬ P n) ∨
    (k<nextMark P k ∧ P (nextMark P k) ∧ ∀ n, k<n → n<nextMark P k → ¬ P n) := by
  classical
  unfold nextMark
  split
  · rename_i h
    obtain ⟨⟨lt,p⟩,min⟩ := Classical.choose_spec (first h)
    exact Or.inr ⟨lt,p,fun n hn less hp => min n less ⟨hn,hp⟩⟩
  · rename_i no
    exact Or.inl ⟨rfl,fun n hn hp => no ⟨n,hn,hp⟩⟩

noncomputable def ofStart (P : Nat → Prop) (start) (h : P start) : Clock P := by
  let t : Nat → Nat := Nat.rec start (fun _ prev => nextMark P prev)
  refine ⟨t,?_,?_⟩
  · intro i
    induction i with
    | zero => exact h
    | succ i ih =>
      rcases next_spec P (t i) with ⟨eq,_⟩ | ⟨_,hp,_⟩
      · exact Eq.mpr (congrArg P eq) ih
      · exact hp
  · intro i
    exact (next_spec P (t i)).imp id (fun ⟨lt,_,skip⟩ => ⟨lt,skip⟩)

variable (C : Clock P)

theorem Clock.monotone {i j} (h : i≤j) : C.time i≤C.time j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rcases C.advance (i+d) with ⟨eq,_⟩ | ⟨lt,_⟩
    · exact Nat.le_trans ih (Nat.le_of_eq eq.symm)
    · exact Nat.le_trans ih (Nat.le_of_lt lt)

theorem Clock.reach (i n) (hn : C.time i≤n) (hp : P n) :
    ∃ j, i≤j ∧ C.time j=n ∧ ∀ l, i≤l → l<j → C.time l<n := by
  generalize gap : n-C.time i=d
  induction d using Nat.strongRecOn generalizing i with
  | ind d ih =>
    by_cases eq : C.time i=n
    · exact ⟨i,by omega,eq,by omega⟩
    · rcases C.advance i with ⟨_,none⟩ | ⟨lt,none⟩
      · exact (none n (by omega) hp).elim
      · have upper : C.time (i+1)≤n := by
          apply Nat.le_of_not_lt
          exact fun bad => none n (by omega) bad hp
        obtain ⟨j,hj,ej,earlier⟩ := ih (n-C.time (i+1)) (by omega) (i+1) upper rfl
        exact ⟨j,by omega,ej,fun l hl low => by
          by_cases atStart : l=i
          · simpa [atStart] using (show C.time i<n by omega)
          · exact earlier l (by omega) low⟩

private def either (a b : LTL) := neg (conj (neg a) (neg b))
private def last (c : LTL) := nextTime (neg (untilF (neg bot) c))

private theorem either_holds (w) (a b : LTL) (k) :
    (either a b).holds w k ↔ a.holds w k ∨ b.holds w k := by
  classical
  unfold either
  simp only [holds]
  grind

private theorem last_holds (w) (c : LTL) (k) :
    (last c).holds w k ↔ ∀ n, k<n → ¬ c.holds w n := by
  change (¬ ∃ n, k+1 ≤ n ∧ c.holds w n ∧ ∀ j, k+1≤j → j<n → ¬ False) ↔ _
  constructor
  · exact fun h n hn hp => h ⟨n,by omega,hp,by simp⟩
  · exact fun h ⟨n,hn,hp,_⟩ => h n (by omega) hp

def translate (c : LTL) (tests : Nat → LTL) : LTL → LTL
  | .atom j => tests j
  | .bot => .bot
  | .neg a => .neg (translate c tests a)
  | .conj a b => .conj (translate c tests a) (translate c tests b)
  | .nextTime a =>
    either (.nextTime (.untilF (.neg c) (.conj c (translate c tests a))))
      (.conj (last c) (translate c tests a))
  | .untilF a b =>
    .untilF (either (.neg c) (translate c tests a)) (.conj c (translate c tests b))

theorem translate_correct (w : Word) (c : LTL) (tests : Nat → LTL)
    (clock : Clock (c.holds w)) (a : LTL) (i) :
    (translate c tests a).holds w (clock.time i) ↔
      a.holds (fun k p => (tests p).holds w (clock.time k)) i := by
  induction a generalizing i with
  | atom => rfl
  | bot => rfl
  | neg a ih => exact not_congr (ih i)
  | conj a b ia ib => exact and_congr (ia i) (ib i)
  | nextTime a ih =>
    rw [← show (a.holds _ (i+1)) = (nextTime a).holds (fun k p => (tests p).holds w (clock.time k)) i from rfl,
      ← ih (i+1)]
    simp only [translate,either_holds,holds,last_holds]
    rcases clock.advance i with ⟨eq,none⟩ | ⟨lt,none⟩
    · rw [eq]
      exact ⟨fun h => h.elim (fun ⟨n,hn,⟨hp,_⟩,_⟩ => (none n (by omega) hp).elim) And.right,
        fun h => Or.inr ⟨none,h⟩⟩
    · constructor
      · rintro (⟨n,hn,⟨hp,ha⟩,before⟩ | ⟨off,_⟩)
        · have eq : n=clock.time (i+1) := by
            have low : ¬ n<clock.time (i+1) := fun h => none n (by omega) h hp
            have high : ¬ clock.time (i+1)<n := fun h => before _ (by omega) h (clock.marked _)
            omega
          exact eq ▸ ha
        · exact (off _ lt (clock.marked _)).elim
      · intro ha
        exact Or.inl ⟨_,by omega,⟨clock.marked _,ha⟩,fun k hk hk' => none k (by omega) hk'⟩
  | untilF a b ia ib =>
    simp only [translate,holds,either_holds]
    constructor
    · rintro ⟨n,hn,⟨hp,hb⟩,before⟩
      obtain ⟨j,hj,eq,early⟩ := clock.reach i n hn hp
      refine ⟨j,hj,(ib j).mp (eq.symm ▸ hb),fun k hk kj => (ia k).mp ?_⟩
      exact (before _ (clock.monotone hk) (early k hk kj)).resolve_left (not_not_intro (clock.marked k))
    · rintro ⟨j,hj,hb,before⟩
      refine ⟨_,clock.monotone hj,⟨clock.marked j,(ib j).mpr hb⟩,?_⟩
      intro n hn nj
      classical
      by_cases hp : c.holds w n
      · obtain ⟨k,hk,eq,_⟩ := clock.reach i n hn hp
        have kj : k<j := Nat.lt_of_not_ge (fun ge => by have := clock.monotone ge; omega)
        exact Or.inr (eq ▸ (ia k).mpr (before k hk kj))
      · exact Or.inl hp

end ATLstar.LTL.Sampling
