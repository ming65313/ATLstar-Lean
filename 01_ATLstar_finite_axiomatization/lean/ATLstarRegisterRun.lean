import ATLstarNumberRegister

/-! Read the memory update on individual paths. The universal next clauses
imply a pure LTL law, so an infinite-path argument can be internalized
using the already proved completeness of the pure calculus. -/
namespace ATLstar.FineTypes.Register
open Formula BooleanReasoning ModalDerivations StrategicGoal
universe u
variable {n : Nat} {S : Type} (R : Register S)
local notation "F" => Formula n

def linearBit (entry : Nat × F) := iffF entry.2 (nextTime (atom entry.1))
noncomputable def linearLaw : F := andList (R.updates.map linearBit)

theorem list_under {s : F} (fs : List F) (each : ∀ f∈fs,Entails s f) : Entails s (andList fs) := by
  induction fs with
  | nil => exact entails_top _
  | cons a fs ih =>
    cases fs with
    | nil => exact each a (by simp)
    | cons b bs => exact pair_under (each a (by simp)) (ih (fun f h => each f (List.mem_cons_of_mem _ h)))

private theorem forget_AX (a : F) : Entails (ax a) (nextTime a) := .base .a2 (nextTime a) bot bot 0 0 rfl

theorem linearize_updates (updates : List (Nat × F)) : Entails (andList (updates.map bitLaw)) (andList (updates.map linearBit)) := by
  apply list_under
  intro f hf
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hf
  have item : Entails (andList (updates.map bitLaw)) (bitLaw z) := project_item (List.mem_map.mpr ⟨z,hz,rfl⟩)
  let b : F := atom z.1
  have flip : Provable (iffF (nextTime (neg b)) (neg (nextTime b))) := .base .t2 b bot bot 0 0 rfl
  have pos : Entails (ax b) (nextTime b) := forget_AX b
  have negNext : Entails (ax (neg b)) (neg (nextTime b)) := chain (forget_AX _) (from_one flip
    (fun _ h => (eval_imp ..).mpr ((eval_iffF ..).mp h).mp))
  apply chain item
  apply from_two pos negNext
  simp only [bitLaw,linearBit,b,eval_iffF,eval_imp,eval_conj,eval_neg]
  grind

theorem linearize : Entails (R.laws (n:=n)) R.linearLaw := linearize_updates R.updates

theorem IsBoolean_pure {a : F} (plain : IsBoolean a) : a.PureLTL := by
  induction a with
  | atom | bot => trivial
  | neg a ia => exact ia plain
  | conj a b ia ib => exact ⟨ia plain.1,ib plain.2⟩
  | _ => cases plain

theorem linear_pure : (R.linearLaw (n:=n)).PureLTL := by
  apply (Formula.pure_andList _).mpr
  intro f hf
  obtain ⟨_,mem,rfl⟩ := List.mem_map.mp hf
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
  have h : (R.bitInput (n:=n) j).PureLTL := IsBoolean_pure (tau_boolean ..)
  exact ⟨⟨h,True.intro⟩,⟨True.intro,h⟩⟩

variable (M : CGS.{u} n)
noncomputable def label (names : List Nat) (w : M.Path) (k : Nat) : BitVec names.length :=
  reading names (fun f => M.Holds f w k)

theorem eval_holds (w : M.Path) (k) (a : F) :
    eval (fun f => M.Holds f w k) a ↔ M.Holds a w k := by
  induction a with
  | atom | bot | can | nextTime | untilF => rfl
  | neg a ih => exact not_congr ih
  | conj a b ia ib => exact and_congr ia ib

theorem label_bit (names : List Nat) (w : M.Path) (k) (j : Fin names.length) :
    (label M names w k).getLsbD j=true ↔ M.Holds (atom names[j]) w k := read_bit .. 

theorem holds_number (i : S) (w : M.Path) (k) :
    M.Holds (R.number i) w k ↔ R.decode (label M R.bits w k)=i :=
  (eval_holds M w k _).symm.trans (tau_correct ..)

theorem run_next (w : M.Path) (k) (law : M.Holds R.linearLaw w k) :
    R.decode (label M R.bits w (k+1))=R.change (label M R.names w k) := by
  have code : label M R.bits w (k+1)=R.encode (R.change (label M R.names w k)) := by
    apply BitVec.eq_of_getElem_eq
    intro j hj
    let i : R.Pos := ⟨j,hj⟩
    have mem : linearBit (R.bits[i],R.bitInput (n:=n) i)∈R.updates.map linearBit :=
      List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩,rfl⟩
    have bit := (M.holds_iff ..).mp ((M.holds_andList ..).mp law _ mem)
    have testBit : M.Holds (R.bitInput i) w k ↔ (R.encode (R.change (label M R.names w k))).getLsbD j=true :=
      (eval_holds M w k _).symm.trans (tau_correct ..)
    exact Bool.eq_iff_iff.mpr ((label_bit M R.bits w (k+1) i).trans (bit.symm.trans testBit))
  exact (congrArg R.decode code).trans (R.restore _)

end ATLstar.FineTypes.Register
