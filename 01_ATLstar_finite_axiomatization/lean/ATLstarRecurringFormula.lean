import ATLstarMuller
import ATLstarPureCalculus

/-! Formula (c-4.4). A finite-prefix reachability modality gives a pure
formula for the infinitely recurring states, and hence for Muller acceptance. -/
namespace ATLstar.Automata
open LTL Linear.Connective

def someTest {Q : Type} (xs : List Q) (test : Q → LTL) : LTL :=
  xs.foldr (fun q tail => disj (test q) tail) .bot

theorem someTest_holds {Q : Type} (xs : List Q) (test : Q → LTL) (w k) :
    (someTest xs test).holds w k ↔ ∃ q ∈ xs, (test q).holds w k := by
  classical
  induction xs with
  | nil => simp [someTest,holds]
  | cons q xs ih =>
    change (¬ (¬ (test q).holds w k ∧ ¬ (someTest xs test).holds w k)) ↔ _
    rw [ih]
    simp only [List.mem_cons]
    grind

namespace Table
variable {A : Type} (M : Table A)

/-- Read a possibly empty prefix beginning at time k, before reading the
letter at time k+d. -/
def atOffset (input : Nat → A) (q : M.State) (k d : Nat) :=
  M.runFrom q (fun j => input (k+j)) d

theorem offset_add (input : Nat → A) (q : M.State) (k i j) :
    M.atOffset input q k (i+j)=M.atOffset input (M.atOffset input q k i) (k+i) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change M.step (M.atOffset input q k (i+j)) (input (k+(i+j))) = M.step _ (input ((k+i)+j))
    rw [ih,Nat.add_assoc]
    rfl

/-- The interface supplied by finite-prefix formulas V in c4-5. -/
def Visits (V : M.State → M.State → LTL → LTL) (input : Nat → A) (w : Word) : Prop :=
  ∀ q r t k, (V q r t).holds w k ↔ ∃ d, M.atOffset input q k d=r ∧ t.holds w (k+d)

def returnTest (alphabet : List A) (test : A → LTL) (V : M.State → M.State → LTL → LTL)
    (r : M.State) : LTL :=
  someTest alphabet (fun a => .conj (test a) (.nextTime (V (M.step r a) r top)))

theorem return_correct (alphabet : List A) (full : ∀ a, a∈alphabet) (test : A → LTL)
    (V : M.State → M.State → LTL → LTL) {input w} (vok : M.Visits V input w)
    (reads : ∀ a k, (test a).holds w k ↔ input k=a) (r k) :
    (M.returnTest alphabet test V r).holds w k ↔ ∃ d, 0<d ∧ M.atOffset input r k d=r := by
  rw [returnTest,someTest_holds]
  constructor
  · rintro ⟨a,_,ha,hv⟩
    obtain ⟨d,hd,_⟩ := (vok _ _ _ (k+1)).mp hv
    refine ⟨1+d,by omega,?_⟩
    rw [M.offset_add input r k 1 d]
    simpa [atOffset,Table.runFrom,(reads a k).mp ha] using hd
  · rintro ⟨d,hd,h⟩
    obtain ⟨l,eq⟩ := Nat.exists_eq_add_of_le hd
    rw [eq,M.offset_add] at h
    refine ⟨input k,full _,(reads _ _).mpr rfl,(vok _ _ _ _).mpr ⟨l,?_,by simp [top,holds]⟩⟩
    exact h

def infiniteTest (alphabet : List A) (test : A → LTL) (V : M.State → M.State → LTL → LTL)
    (q r : M.State) : LTL :=
  .conj (V q r top) (.neg (V q r (.neg (M.returnTest alphabet test V r))))

theorem infiniteTest_correct (alphabet : List A) (full : ∀ a, a∈alphabet) (test : A → LTL)
    (V : M.State → M.State → LTL → LTL) {input w} (vok : M.Visits V input w)
    (reads : ∀ a k, (test a).holds w k ↔ input k=a) (q r k) :
    (M.infiniteTest alphabet test V q r).holds w k ↔ Inf (M.atOffset input q k) r := by
  let ret := M.returnTest alphabet test V r
  have again (i) (atR : M.atOffset input q k i=r) :
      ret.holds w (k+i) ↔ ∃ j, i<j ∧ M.atOffset input q k j=r := by
    rw [M.return_correct alphabet full test V vok reads]
    constructor
    · rintro ⟨d,hd,hit⟩
      exact ⟨i+d,by omega,by rw [M.offset_add,atR]; exact hit⟩
    · rintro ⟨j,hj,hit⟩
      refine ⟨j-i,by omega,?_⟩
      rw [← atR,← M.offset_add,show i+(j-i)=j by omega]
      exact hit.trans atR.symm
  change ((V q r top).holds w k ∧ ¬ (V q r (.neg ret)).holds w k) ↔ _
  rw [vok,vok]
  constructor
  · rintro ⟨⟨i,hi,_⟩,noLast⟩
    have advance (l) (hl : M.atOffset input q k l=r) : ∃ j, l<j ∧ M.atOffset input q k j=r :=
      (again l hl).mp (Classical.byContradiction (fun none => noLast ⟨l,hl,none⟩))
    intro n
    induction n with
    | zero => exact ⟨i,by omega,hi⟩
    | succ n ih =>
      obtain ⟨l,hn,hl⟩ := ih
      obtain ⟨j,hj,h⟩ := advance l hl
      exact ⟨j,by omega,h⟩
  · intro inf
    obtain ⟨i,_,hi⟩ := inf 0
    refine ⟨⟨i,hi,by simp [top,holds]⟩,?_⟩
    rintro ⟨d,atR,off⟩
    obtain ⟨j,lt,hit⟩ := inf (d+1)
    exact off ((again d atR).mpr ⟨j,by omega,hit⟩)

private def subsets {Q : Type} : List Q → List (List Q)
  | [] => [[]]
  | a::xs => subsets xs ++ (subsets xs).map (a :: ·)

private theorem filter_mem_subsets {Q : Type} (xs : List Q) (f : Q → Bool) :
    xs.filter f ∈ subsets xs := by
  induction xs with
  | nil => simp [subsets]
  | cons a xs ih =>
    by_cases h : f a=true <;> simp [subsets,h,ih]

noncomputable def acceptanceTest (alphabet : List A) (test : A → LTL)
    (V : M.State → M.State → LTL → LTL) (q : M.State) : LTL := by
  classical
  let families := (subsets M.states).filter (fun xs => decide (M.accept (· ∈ xs)))
  exact someTest families (fun xs => .neg (someTest M.states (fun r =>
    if r∈xs then .neg (M.infiniteTest alphabet test V q r) else M.infiniteTest alphabet test V q r)))

theorem acceptanceTest_correct (alphabet : List A) (full : ∀ a, a∈alphabet) (test : A → LTL)
    (V : M.State → M.State → LTL → LTL) {input w} (vok : M.Visits V input w)
    (reads : ∀ a k, (test a).holds w k ↔ input k=a) (q k) :
    (M.acceptanceTest alphabet test V q).holds w k ↔ M.accept (Inf (M.atOffset input q k)) := by
  classical
  let recurring := Inf (M.atOffset input q k)
  have exactSet (xs : List M.State) :
      (¬ (someTest M.states (fun r => if r∈xs then .neg (M.infiniteTest alphabet test V q r)
         else M.infiniteTest alphabet test V q r)).holds w k) ↔ (fun r => r∈xs)=recurring := by
    rw [someTest_holds]
    constructor
    · intro h
      funext r
      apply propext
      have ok := fun bad => h ⟨r,M.full r,bad⟩
      have meaning := M.infiniteTest_correct alphabet full test V vok reads q r k
      by_cases mem : r∈xs <;> simp [mem,holds] at ok <;> change (r∈xs ↔ Inf _ r) <;> grind
    · intro eq
      rintro ⟨r,_,bad⟩
      have er : r∈xs ↔ recurring r := Iff.of_eq (congrFun eq r)
      have meaning := M.infiniteTest_correct alphabet full test V vok reads q r k
      by_cases mem : r∈xs <;> simp [mem,holds] at bad <;> grind
  unfold acceptanceTest
  rw [someTest_holds]
  simp only [List.mem_filter,decide_eq_true_eq,holds,exactSet]
  constructor
  · rintro ⟨xs,⟨_,accept⟩,eq⟩
    exact Eq.mp (congrArg M.accept eq) accept
  · intro yes
    let xs := M.states.filter (fun r => decide (recurring r))
    have eq : (fun r => r ∈ xs) = recurring := by funext r; simp [xs,M.full]
    exact ⟨xs,⟨filter_mem_subsets ..,eq.symm ▸ yes⟩,eq⟩

end Table
end ATLstar.Automata
