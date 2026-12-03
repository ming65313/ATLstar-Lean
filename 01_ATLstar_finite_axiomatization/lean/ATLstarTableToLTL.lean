import ATLstarPrefixFormula
import ATLstarTransitionMonoid
import ATLstarQuantifiedPositions

/-! Equations (c-4.1)--(c-4.4) combined. A single family of pure LTL
formulas recognizes a finite aperiodic Muller table from every start state. -/
namespace ATLstar.Automata
open LTL
namespace Table
variable {A : Type} (M : Table A)

theorem visits_and_formulas_of_encoding (D : List Nat) (letter : Nat → A) (test : Nat → LTL)
    (onto : ∀ a, a ∈ D.map letter) :
    ∃ (V : M.State → M.State → LTL → LTL) (rho : M.State → LTL), ∀ (input : Nat → A) (w : Word),
      MonoidTable.Exclusive D test w →
      (∀ k, ∃ a ∈ D, (test a).holds w k) →
      (∀ a ∈ D, ∀ k, (test a).holds w k → letter a=input k) →
      M.Visits V input w ∧ ∀ q k, (rho q).holds w k ↔ M.accept (Inf (M.atOffset input q k)) := by
  classical
  let N := M.transitionMonoid
  let weight := fun a => M.ofWord [letter a]
  obtain ⟨R,hR⟩ := N.prefix_formulas D weight test
  let V := M.visitTest R
  let aTest := fun a => someTest (D.filter (fun x => decide (letter x=a))) test
  refine ⟨V,M.acceptanceTest (D.map letter) aTest V,?_⟩
  intro input w exclusive covers reads
  have test_iff (a l) : (aTest a).holds w l ↔ input l=a := by
    simp only [aTest,someTest_holds]
    simp only [List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨x,⟨mem,eq⟩,hx⟩
      exact (reads x mem l hx).symm.trans eq
    · intro eq
      obtain ⟨x,mem,hx⟩ := covers l
      exact ⟨x,⟨mem,(reads x mem l hx).trans eq⟩,hx⟩
  have segmentAt (i d) : N.Segment (N.Letters D weight test w) i (i+d) (M.inputSegment input i d) := by
    induction d with
    | zero => exact .empty i
    | succ d ih =>
      obtain ⟨x,mem,hx⟩ := covers (i+d)
      exact .snoc ih ⟨x,mem,congrArg (fun a => M.ofWord [a]) (reads x mem _ hx),hx⟩
  have det (l) (a b : N.Elem) (pa : N.Letters D weight test w l a) (pb : N.Letters D weight test w l b) : a=b := by
    obtain ⟨x,mem,rfl,hx⟩ := pa
    obtain ⟨y,mem',rfl,hy⟩ := pb
    exact congrArg weight (exclusive x mem y mem' l hx hy)
  have vok : M.Visits V input w := M.visitTest_correct R input w (fun f t i => by
    refine (hR w exclusive f t i).trans ?_
    constructor
    · rintro ⟨l,path,ht⟩
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le path.bound
      exact ⟨d,(segmentAt i d).unique det path,ht⟩
    · rintro ⟨d,rfl,ht⟩
      exact ⟨_,segmentAt i d,ht⟩)
  exact ⟨vok,M.acceptanceTest_correct (D.map letter) onto aTest V vok test_iff⟩

end Table

def bitTest {p : Nat} (b : BitVec p) : LTL := .neg (someTest (List.range p)
  (fun j => if b.getLsbD j then .neg (.atom j) else .atom j))

theorem bitTest_correct {p} (b : BitVec p) (input : Nat → BitVec p) (w : Word)
    (letters : ∀ k j, j<p → ((input k).getLsbD j=true ↔ w k j)) (k) :
    (bitTest b).holds w k ↔ input k=b := by
  classical
  change (¬ (someTest _ _).holds w k) ↔ _
  rw [someTest_holds]
  constructor
  · intro no
    apply BitVec.eq_of_getElem_eq
    intro j hj
    have h := letters k j hj
    have ok : ¬ (if b.getLsbD j then .neg (.atom j) else .atom j : LTL).holds w k :=
      fun bad => no ⟨j,List.mem_range.mpr hj,bad⟩
    change (input k).getLsbD j=b.getLsbD j
    cases hb : b.getLsbD j <;> cases hbit : (input k).getLsbD j <;>
      simp only [hb,hbit,Bool.false_eq_true,↓reduceIte,holds] at ok h ⊢ <;> grind
  · rintro eq ⟨j,hj,bad⟩
    have h := letters k j (List.mem_range.mp hj)
    rw [eq] at h
    cases hb : b.getLsbD j <;> simp_all [holds]

private def clip (p : Nat) : LTL → LTL
  | .atom j => if j<p then .atom j else .bot
  | .bot => .bot
  | .neg a => .neg (clip p a)
  | .conj a b => .conj (clip p a) (clip p b)
  | .nextTime a => .nextTime (clip p a)
  | .untilF a b => .untilF (clip p a) (clip p b)

private theorem clip_width (p) (a : LTL) : letterWidth (clip p a) ≤ p := by
  induction a with
  | atom j => simp only [clip]; split <;> simp [letterWidth] <;> omega
  | bot => simp [clip,letterWidth]
  | neg a ih | nextTime a ih => exact ih
  | conj a b ia ib | untilF a b ia ib => exact Nat.max_le.mpr ⟨ia,ib⟩

private theorem clip_correct (p) (a : LTL) (w : Word) (k) :
    (clip p a).holds w k ↔ a.holds (fun n j => j<p ∧ w n j) k := by
  induction a generalizing k with
  | atom j => simp only [clip]; split <;> simp_all [holds] <;> omega
  | bot => rfl
  | neg a ih => exact not_congr (ih k)
  | conj a b ia ib => exact and_congr (ia k) (ib k)
  | nextTime a ih => exact ih _
  | untilF a b ia ib => simp only [clip,holds,ia,ib]

/-- Equation (c-4.4) for every start state and every position. The resulting
formulas only use the original p input letters. -/
theorem table_to_ltl {p} (M : Table (BitVec p)) : ∃ rho : M.State → LTL,
    (∀ q, letterWidth (rho q)≤p) ∧ ∀ input w,
    (∀ k j, j<p → ((input k).getLsbD j=true ↔ w k j)) →
    ∀ q k, (rho q).holds w k ↔ M.accept (Inf (M.atOffset input q k)) := by
  let D := List.range (2^p)
  let name := BitVec.ofNat p
  have code (b : BitVec p) : b.toNat∈D := List.mem_range.mpr b.isLt
  have onto (b : BitVec p) : b∈D.map name := List.mem_map.mpr ⟨b.toNat,code b,by simp [name]⟩
  obtain ⟨_,raw,meaning⟩ := M.visits_and_formulas_of_encoding D name (fun a => bitTest (name a)) onto
  refine ⟨fun q => clip p (raw q),fun _ => clip_width ..,?_⟩
  intro input w letters q k
  rw [clip_correct]
  let short := fun n j => j<p ∧ w n j
  have bits (k j) (hj : j<p) : (input k).getLsbD j=true ↔ short k j := (letters k j hj).trans ⟨fun hp => ⟨hj,hp⟩,And.right⟩
  have test (a k) := bitTest_correct (name a) input short bits k
  apply (meaning input short ?_ ?_ ?_).2 q k
  · intro a ha b hb n pa pb
    have eq := ((test a n).mp pa).symm.trans ((test b n).mp pb)
    have la := List.mem_range.mp ha
    have lb := List.mem_range.mp hb
    simpa [name,Nat.mod_eq_of_lt la,Nat.mod_eq_of_lt lb] using congrArg BitVec.toNat eq
  · intro n
    exact ⟨(input n).toNat,code _,(test _ _).mpr (by simp [name])⟩
  · intro a _ n pa
    exact ((test a n).mp pa).symm

end ATLstar.Automata
