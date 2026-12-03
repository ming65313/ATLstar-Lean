import ATLstarSubgames

/-! Positional determinacy for an arbitrary total arena with finitely many
priorities (s6-3 and c9). The least priority visited infinitely often decides
the winner. The complement of the largest opposing dominion replaces the
manuscript's iteration of successive removals. -/
namespace ATLstar.Game
universe u
variable {V : Type u}

def Recurs (event : Nat → Prop) := ∀ j, ∃ t, j ≤ t ∧ event t

def ParityWin (color : V → Nat) (side : Nat → Bool) (p : Bool) : Condition V :=
  fun path => ∃ c, side c = p ∧ Recurs (fun j => color (path j) = c) ∧
    ∀ d, d < c → ¬ Recurs (fun j => color (path j) = d)

theorem recurs_shift (event : Nat → Prop) (k : Nat) :
    Recurs (fun j => event (k+j)) ↔ Recurs event := by
  constructor
  · intro h j
    obtain ⟨t,ht,ev⟩ := h j
    exact ⟨k+t, by omega, ev⟩
  · intro h j
    obtain ⟨t,ht,ev⟩ := h (k+j)
    exact ⟨t-k, by omega, by simpa [show k+(t-k)=t by omega] using ev⟩

theorem parity_shift (color : V → Nat) (side) (p) : ShiftInvariant (ParityWin color side p) := by
  intro path k
  unfold ParityWin
  constructor <;> rintro ⟨c,hc,inf,lower⟩
  · exact ⟨c,hc,(recurs_shift _ k).mp inf, fun d hd h => lower d hd ((recurs_shift _ k).mpr h)⟩
  · exact ⟨c,hc,(recurs_shift _ k).mpr inf, fun d hd h => lower d hd ((recurs_shift _ k).mp h)⟩

theorem parity_unique {color : V → Nat} {side p q path}
    (hp : ParityWin color side p path) (hq : ParityWin color side q path) : p=q := by
  obtain ⟨i,hi,inf,low⟩ := hp
  obtain ⟨j,hj,inf',low'⟩ := hq
  by_cases lt : i < j
  · exact (low' i lt inf).elim
  by_cases gt : j < i
  · exact (low j gt inf').elim
  have eq : i=j := by omega
  exact hi.symm.trans (eq ▸ hj)

private theorem tail_avoids {event : Nat → Prop} (h : ¬ Recurs event) : ∃ k, ∀ t, k ≤ t → ¬ event t := by
  classical
  apply Classical.byContradiction
  intro no
  apply h
  intro j
  apply Classical.byContradiction
  intro none
  exact no ⟨j,fun t ht ev => none ⟨t,ht,ev⟩⟩

private theorem eq_complement {x y : Bool} (h : x ≠ y) : x = !y := by
  cases x <;> cases y <;> simp_all

variable (G : Arena V)

private theorem outsideAttr (p) (target : V → Prop) : Viable G (fun v => ¬ Attr G p target v) :=
  fun _ => complement_serial G p target

/-- If the least-priority player wins at every point outside the attractor
of that priority, the attractor and the outside strategy cover the whole arena. -/
private theorem cover_low (color : V → Nat) (side : Nat → Bool) (lo : Nat)
    (floor : ∀ v, lo ≤ color v)
    (outside : ∀ z, WinningRegion (subgame G (outsideAttr G (side lo) (fun v => color v = lo)))
      (side lo) (restrictW (ParityWin color side (side lo))) z) :
    Dominion G (side lo) (ParityWin color side (side lo)) (fun _ => True) := by
  classical
  let p := side lo
  let target := fun v => color v = lo
  let area := Attr G p target
  let K := subgame G (outsideAttr G p target)
  have subshift : ShiftInvariant (restrictW (K := fun v => ¬ area v) (ParityWin color side p)) :=
    parity_shift (fun z : {v // ¬ area v} => color z.val) side p
  obtain ⟨localMove,localWin⟩ := winning_dominion K p _ subshift
  obtain ⟨reach,legal,closed,hits⟩ := attr_positional_closed G p target
  let move v := if h : area v then reach v else (localMove ⟨v,h⟩).val
  refine ⟨move, ⟨fun v => ?_, fun _ _ _ _ => trivial, fun path _ edges => ?_⟩⟩
  · by_cases h : area v
    · simpa [move,h] using legal v
    · simpa [move,h,K,subgame] using localWin.legal ⟨v,h⟩
  · by_cases often : Recurs (fun j => target (path j))
    · refine ⟨lo,rfl,often,fun d hd inf => ?_⟩
      obtain ⟨j,_,eq⟩ := inf 0
      have bound := floor (path j)
      omega
    · obtain ⟨k,none⟩ := tail_avoids often
      have off (j : Nat) (hj : k ≤ j) : ¬ area (path j) := by
        intro start
        have stay (l : Nat) : area (path (j+l)) := by
          induction l with
          | zero => exact start
          | succ l ih =>
            apply closed _ _ ih (none _ (by omega)) (edges _).1
            intro own
            simpa [move,ih] using (edges (j+l)).2 own
        obtain ⟨l,visit⟩ := hits (fun l => path (j+l)) (fun l => (edges (j+l)).1)
          (fun l own => by simpa [move,stay l,Nat.add_assoc] using (edges (j+l)).2 own) start
        exact none _ (by omega) visit
      let z (l : Nat) : {v // ¬ area v} := ⟨path (k+l),off _ (by omega)⟩
      apply (parity_shift color side p path k).mp
      apply localWin.wins z (outside (z 0))
      intro l
      exact ⟨(edges (k+l)).1, fun own => Subtype.ext (by simpa [z,move,off _ (show k ≤ k+l by omega),Nat.add_assoc] using (edges (k+l)).2 own)⟩

/-- Uniform positional determinacy on all bounded-priority arenas. There is
no restriction on the cardinality of the vertex or move sets. -/
theorem parity_determined (colors : Nat) (lo : Nat) (color : V → Nat) (side : Nat → Bool)
    (bounds : ∀ v, lo ≤ color v ∧ color v < lo+colors) (v : V) (p : Bool) :
    WinningRegion G p (ParityWin color side p) v ∨
    WinningRegion G (!p) (ParityWin color side (!p)) v := by
  classical
  induction colors generalizing V lo p with
  | zero =>
    have h := bounds v
    omega
  | succ colors ih =>
    let a := side lo
    let b := !a
    let obj := ParityWin color side
    let B := WinningRegion G b (obj b)
    let safe := outside_viable G (p := b) (parity_shift color side b)
    let R := subgame G safe
    let low := fun z : {s // ¬ B s} => color z.val = lo
    let inner := outsideAttr R a low
    let H := subgame R inner
    have noB (z : {s // ¬ B s}) : ¬ WinningRegion R b (restrictW (obj b)) z :=
      no_wins_outside G (parity_shift color side b) z
    have localA (z : {s // ¬ Attr R a low s}) :
        WinningRegion H a (restrictW (restrictW (obj a))) z := by
      let col := fun t : {s // ¬ Attr R a low s} => color t.val.val
      have smaller (t) : lo+1 ≤ col t ∧ col t < lo+1+colors := by
        have original := bounds t.val.val
        have notLow : ¬ low t.val := fun h => t.property (.target h)
        change color t.val.val ≠ lo at notLow
        dsimp [col]
        omega
      rcases ih H (lo+1) col smaller z a with wins | loses
      · exact wins
      · obtain ⟨D, dom, mem⟩ := loses
        have trap (s t) (off : ¬ Attr R a low s) (other : R.owner s ≠ b) (e : R.edge s t) :
            ¬ Attr R a low t := by
          have owner : R.owner s = a := by simpa [b] using (eq_complement other)
          exact outside_own R a low off owner t e
        have lifted := lift_trap R inner (W := restrictW (obj b)) trap dom
        exact (noB z.val ⟨_,lifted,z.property,mem⟩).elim
    have allA : Dominion R a (restrictW (obj a)) (fun _ => True) :=
      cover_low R (fun z => color z.val) side lo (fun z => (bounds z.val).1) localA
    have cannotExit (s t) (off : ¬ B s) (other : G.owner s ≠ a) (edge : G.edge s t) : ¬ B t := by
      have owner : G.owner s = b := eq_complement other
      exact outside_stays G (parity_shift color side b) off owner edge
    have exterior : ¬ B v → WinningRegion G a (obj a) v :=
      fun out => ⟨_, lift_trap G safe (W := obj a) cannotExit allA, out, trivial⟩
    have partition : WinningRegion G a (obj a) v ∨ WinningRegion G b (obj b) v :=
      if h : B v then Or.inr h else Or.inl (exterior h)
    change WinningRegion G p (obj p) v ∨ WinningRegion G (!p) (obj (!p)) v
    dsimp only [b] at partition
    by_cases same : p = a
    · simpa only [same] using partition
    · rw [eq_complement same]
      simpa using partition.symm

/-- Two opposing winning choices cannot overlap, since playing them against
each other produces one path, with a unique least recurring priority. -/
theorem parity_disjoint (color : V → Nat) (side : Nat → Bool) (p : Bool) (v : V) :
    WinningRegion G p (ParityWin color side p) v →
    ¬ WinningRegion G (!p) (ParityWin color side (!p)) v := by
  classical
  rintro ⟨D,⟨f,hf⟩,dv⟩ ⟨E,⟨g,hg⟩,ev⟩
  let step s := if G.owner s = p then f s else g s
  let path : Nat → V := Nat.rec (motive := fun _ => V) v (fun _ s => step s)
  have edge (j) : G.edge (path j) (path (j+1)) := by
    change G.edge (path j) (step (path j))
    by_cases h : G.owner (path j) = p <;> simp [step,h,hf.legal,hg.legal]
  have winP := hf.wins path dv (fun j => ⟨edge j, fun own => by change step (path j) = _; simp [step,own]⟩)
  have winQ := hg.wins path ev (fun j => ⟨edge j, fun own => by
    have other : G.owner (path j) ≠ p := by rw [own]; cases p <;> decide
    change step (path j) = _
    simp [step,other]⟩)
  have absurd := parity_unique winP winQ
  cases p <;> cases absurd

/-- Both players obtain one policy for all their winning starting vertices. -/
theorem positional_determinacy {m : Nat} (priority : V → Fin m) (side : Nat → Bool) :
    ∃ (region : Bool → V → Prop) (move : Bool → V → V),
      (∀ p, WinsOn G p (ParityWin (fun v => (priority v).val) side p) (region p) (move p)) ∧
      ∀ v, region false v ↔ ¬ region true v := by
  classical
  let obj := ParityWin (fun v => (priority v).val) side
  let region p := WinningRegion G p (obj p)
  have dom (p) : Dominion G p (obj p) (region p) := winning_dominion G p _ (parity_shift (fun v => (priority v).val) side p)
  refine ⟨region,fun p => (dom p).choose,fun p => (dom p).choose_spec,fun v => ⟨?_,?_⟩⟩
  · exact parity_disjoint G _ side false v
  · exact fun h => (parity_determined G m 0 _ side
      (fun s => ⟨Nat.zero_le _,by simp⟩) v false).resolve_right h

end ATLstar.Game

