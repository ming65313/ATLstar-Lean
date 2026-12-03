import ATLstarWitnessRun
import ATLstarRealization

/-! The strategic truth lemma (c-11.1) with its certificate hypothesis discharged
by (s-6). All premises are formulas or name/type checks of the manuscript. -/
namespace ATLstar
universe u
open Formula
variable {n : Nat}

theorem transfer_template (A B : CGS.{u} n) (v : A.Path) (w : B.Path)
    (table : List (Nat × Formula n)) (alphabet : List Nat) (f : Formula n)
    (pureLTL : f.ltlOver alphabet = true)
    (agree : ∀ p ∈ alphabet, ∀ j, A.value p (v.val j) ↔ B.Holds ((atom p).replace table) w j)
    (k : Nat) : A.Holds f v k ↔ B.Holds (f.replace table) w k := by
  induction f generalizing k with
  | atom p => exact agree p (List.contains_iff_mem.mp pureLTL) k
  | bot => rfl
  | neg a ih => exact not_congr (ih pureLTL k)
  | conj a b ia ib =>
    exact and_congr (ia (Bool.and_eq_true_iff.mp pureLTL).1 k) (ib (Bool.and_eq_true_iff.mp pureLTL).2 k)
  | nextTime a ih => exact ih pureLTL (k+1)
  | untilF a b ia ib =>
    have ah := ia (Bool.and_eq_true_iff.mp pureLTL).1
    have bh := ib (Bool.and_eq_true_iff.mp pureLTL).2
    change (∃ t, k ≤ t ∧ A.Holds b v t ∧ ∀ j, k ≤ j → j<t → A.Holds a v j) ↔
      ∃ t, k ≤ t ∧ B.Holds (b.replace table) w t ∧ ∀ j, k ≤ j → j<t → B.Holds (a.replace table) w j
    simp only [ah, bh]
  | can => cases pureLTL

theorem replace_key (table : List (Nat × Formula n)) (unique : (table.map Prod.fst).Nodup)
    {p f} (mem : (p,f) ∈ table) : (atom p).replace table = f := by
  induction table with
  | nil => cases mem
  | cons entry xs ih =>
    obtain ⟨q,g⟩ := entry
    rcases List.mem_cons.mp mem with eq | tail
    · cases eq
      simp [replace, subst]
    · have neq : q ≠ p := fun eq => (List.nodup_cons.mp unique).1
        (eq ▸ List.mem_map.mpr ⟨(p,f), tail, rfl⟩)
      simpa [replace, subst, neq] using ih (List.nodup_cons.mp unique).2 tail

theorem name_mem {m : Nat} (name : Fin m → Nat) (i : Fin m) :
    name i ∈ (List.finRange m).map name := List.mem_map.mpr ⟨i, by simp, rfl⟩

namespace WitnessData
variable (d : WitnessData n) (M : CGS.{u} n)

def xNames := (List.finRange d.inputs).map d.x
def zNames := (List.finRange (d.extraStates+1)).map d.z
def vNames := (List.finRange (d.extraStates+1)).map d.v

theorem template_meaning (cert : Valid.{u} d.certificate)
    (names : (d.xNames ++ d.zNames ++ d.vNames).Nodup)
    (stateTest : ∀ j, (d.test j).isState = true)
    (followPure : ∀ i, (d.follow i).ltlOver (d.xNames ++ d.vNames) = true)
    (q : d.Index) (v : M.Path) :
    let r := M.track (fun a s => d.delta a (d.inputAt M s)) q v
    ((d.rho q).ltlOver d.xNames = true → (M.Holds (d.objective q) v 0 ↔ d.Accepts r)) ∧
    (M.Holds (d.marked q) v 0 ↔ ∀ j, M.value (d.e (r j)) (v.val (j+1))) := by
  obtain ⟨xz, vs, xz_v⟩ := List.nodup_append.mp names
  obtain ⟨xs, zs, x_z⟩ := List.nodup_append.mp xz
  have sepX (h l) : d.z h ≠ d.x l := Ne.symm (x_z _ (name_mem d.x l) _ (name_mem d.z h))
  have sepV (h l) : d.z h ≠ d.v l := xz_v _ (List.mem_append_right _ (name_mem d.z h)) _ (name_mem d.v l)
  have inj (h l) (eq : d.z h = d.z l) : h = l := by
    apply Fin.ext
    apply zs.eq_of_getElem_eq (by simp [zNames]) (by simp [zNames])
    simpa [zNames] using eq
  let table := d.inputsTable ++ d.marksTable
  have keys : (table.map Prod.fst).Nodup := by
    have x_v := fun a (ha : a ∈ d.xNames) b (hb : b ∈ d.vNames) =>
      xz_v a (List.mem_append_left _ ha) b hb
    simpa [table, inputsTable, marksTable, xNames, vNames, List.map_map, Function.comp_def] using
      (List.nodup_append.mpr ⟨xs, vs, x_v⟩ : (d.xNames ++ d.vNames).Nodup)
  let base : LTL.Word := fun j p => M.Holds ((atom p).replace table) v j
  let input := fun j => d.inputAt M (v.val j)
  have inputMeaning (j l) : base j (d.x l) ↔ (input j).getLsbD l.val = true := by
    have entry : (d.x l, d.test l) ∈ table := List.mem_append_left _ (List.mem_map.mpr ⟨l, by simp, rfl⟩)
    change M.Holds ((atom _).replace table) v j ↔ _
    rw [replace_key table keys entry, M.holds_at_state (stateTest l)]
    exact (d.inputAt_bit M _ l).symm
  let r := d.run input q
  have tracks (j : Nat) : r j = M.track (fun a s => d.delta a (d.inputAt M s)) q v j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [M.track_next]; exact congrArg (fun a => d.delta a (input j)) ih
  have markValue (j) : base (j+1) (d.v (r j)) ↔ M.value (d.e (r j)) (v.val (j+1)) := by
    let h := r j
    have entry : (d.v h, atom (d.e h)) ∈ table :=
      List.mem_append_right _ (List.mem_map.mpr ⟨h, by simp, rfl⟩)
    change M.Holds ((atom _).replace table) v (j+1) ↔ _
    rw [replace_key table keys entry]
    rfl
  have eqv := d.read_certificate cert base input q inj sepX sepV inputMeaning
  let chain := LTL.chain.{u} n (d.labelRun base r)
  let path := LTL.chainPath.{u} n (d.labelRun base r)
  have wordAtom (p) (hp : p ∈ d.xNames ++ d.vNames) (j) :
      chain.value p (path.val j) ↔ base j p := by
    apply d.labelRun_other
    intro l eq
    rcases List.mem_append.mp hp with hx | hv
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      exact sepX l a eq
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv
      exact sepV l a eq
  have follow := transfer_template chain M path v table _ (d.follow q) (followPure q) wordAtom 0
  refine ⟨fun rhoPure => ?_,follow.symm.trans (eqv.2.trans ?_)⟩
  · have rho := transfer_template chain M path v d.inputsTable d.xNames (d.rho q) rhoPure (by
    intro p hp j
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hp
    have entry : (d.x l,d.test l) ∈ d.inputsTable := List.mem_map.mpr ⟨l,by simp,rfl⟩
    have distinct : (d.inputsTable.map Prod.fst).Nodup := by
      simpa [inputsTable,xNames,List.map_map,Function.comp_def] using xs
    rw [replace_key _ distinct entry]
    exact (wordAtom _ (List.mem_append_left _ (name_mem d.x l)) j).trans
      ((inputMeaning j l).trans ((d.inputAt_bit M _ l).trans (M.holds_at_state (stateTest l) v j).symm))) 0
    exact rho.symm.trans (eqv.1.trans (iff_of_eq (congrArg d.Accepts (funext tracks))))
  · constructor
    · exact fun h j => tracks j ▸ (markValue j).mp (h j)
    · exact fun h j => (markValue j).mpr (tracks j ▸ h j)

/-- The full rule guarantees purity of both templates. For the strategic truth lemma
only the mark template must be pure: its proof does not inspect the objective. -/
theorem candidate_iff_objective (cert : Valid.{u} d.certificate)
    (names : (d.xNames ++ d.zNames ++ d.vNames).Nodup)
    (stateTest : ∀ j, (d.test j).isState = true)
    (followPure : ∀ i, (d.follow i).ltlOver (d.xNames ++ d.vNames) = true)
    (i : d.Index) (w : M.Path) (k : Nat) (wit : M.Holds d.witnessCondition w k) :
    M.value (d.p i) (w.val k) ↔ M.Holds (can d.coalition (d.objective i)) w k := by
  apply d.candidate_of_witnessCondition M stateTest _ i w k wit
  intro q v marks
  exact ((d.template_meaning M cert names stateTest followPure q v).2).mpr marks

end WitnessData
end ATLstar

