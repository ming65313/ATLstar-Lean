import ATLstarLocalDivisor
import ATLstarOrderedAttempts
import ATLstarRecurringFormula

/-! The transition monoid of c4-5 consists of the functions induced by actual
finite words. The identity is realized by the empty word. -/
namespace ATLstar.Automata.Table
open LTL
variable {A : Type} (M : Table A)

def wordAction (xs : List A) (q : M.State) := xs.foldl M.step q
def Generated (f : M.State → M.State) := ∃ xs : List A, M.wordAction xs = f
abbrev Transform := {f // M.Generated f}

def ofWord (xs : List A) : M.Transform := ⟨M.wordAction xs,xs,rfl⟩
def compose (x y : M.Transform) : M.Transform := by
  refine ⟨fun q => y.val (x.val q),?_⟩
  obtain ⟨u,hu⟩ := x.property
  obtain ⟨v,hv⟩ := y.property
  exact ⟨u++v,funext fun q => by simp [wordAction,← hu,← hv,List.foldl_append]⟩

private noncomputable def functionPool : List (M.State → M.State) := by
  classical
  exact (boundedLists M.states M.states.length).map fun xs q =>
    (xs[M.states.idxOf q]?).getD M.initial

private theorem functionPool_full (f : M.State → M.State) : f∈M.functionPool := by
  classical
  unfold functionPool
  apply List.mem_map.mpr
  refine ⟨M.states.map f,boundedLists_full _ M.full _ _ (by simp),funext fun q => ?_⟩
  have atQ : M.states[M.states.idxOf q]? = some q := List.getElem?_eq_some_iff.mpr
    ⟨List.idxOf_lt_length_of_mem (M.full q),List.getElem_idxOf _⟩
  simp [atQ]

private noncomputable def transforms : List M.Transform := by
  classical
  exact (M.functionPool.filter (fun f => decide (M.Generated f))).attach.map fun s =>
    ⟨s.val,by simpa using (List.mem_filter.mp s.property).2⟩

private theorem compose_power (x : M.Transform) (n) (q) :
    (mulPower M.compose (M.ofWord []) x n).val q = power x.val n q := by
  induction n with | zero => rfl | succ n ih => exact congrArg x.val ih

noncomputable def transitionMonoid : MonoidTable where
  Elem := M.Transform
  elems := M.transforms
  full := fun f => by
    classical
    unfold transforms
    apply List.mem_map.mpr
    exact ⟨⟨f.val,List.mem_filter.mpr ⟨M.functionPool_full _,decide_eq_true f.property⟩⟩,
      List.mem_attach ..,rfl⟩
  one := M.ofWord []
  mul := M.compose
  one_mul := fun _ => rfl
  mul_one := fun _ => rfl
  assoc := fun _ _ _ => rfl
  stable := fun x => by
    obtain ⟨u,hu⟩ := x.property
    by_cases empty : u=[]
    · subst u
      exact ⟨1,by decide,Subtype.ext (funext fun q => by simp only [M.compose_power,← hu]; rfl)⟩
    · obtain ⟨k,hk,eq⟩ := M.stable u empty
      exact ⟨k,hk,Subtype.ext (funext fun q => by simp only [M.compose_power,← hu]; exact eq q)⟩

def inputSegment (input : Nat → A) (k : Nat) : Nat → M.Transform
  | 0 => M.ofWord []
  | d+1 => M.compose (inputSegment input k d) (M.ofWord [input (k+d)])

theorem segment_apply (input : Nat → A) (k d q) :
    (M.inputSegment input k d).val q = M.atOffset input q k d := by
  induction d with | zero => rfl | succ d ih => exact congrArg (fun r => M.step r (input (k+d))) ih

noncomputable def visitTest (R : M.Transform → LTL → LTL) (q r : M.State) (t : LTL) : LTL := by
  classical
  exact someTest (M.transitionMonoid.elems.filter (fun f => decide (f.val q=r))) (fun f => R f t)

theorem visitTest_correct (R : M.Transform → LTL → LTL) (input : Nat → A) (w : Word)
    (prefixes : ∀ f t k, (R f t).holds w k ↔ ∃ d, M.inputSegment input k d=f ∧ t.holds w (k+d)) :
    M.Visits (M.visitTest R) input w := by
  classical
  intro q r t k
  unfold visitTest
  rw [someTest_holds]
  simp only [List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨f,⟨_,hit⟩,hr⟩
    obtain ⟨d,rfl,ht⟩ := (prefixes f t k).mp hr
    exact ⟨d,(M.segment_apply ..).symm.trans hit,ht⟩
  · rintro ⟨d,hit,ht⟩
    exact ⟨M.inputSegment input k d,⟨M.transitionMonoid.full _,(M.segment_apply ..).trans hit⟩,(prefixes _ _ _).mpr ⟨d,rfl,ht⟩⟩

end ATLstar.Automata.Table
