import ATLstarCertificates

/-! Equations (s-5) and (s-6) on template words. A valid certificate can be
applied to any run and any mark stream by placing the state letters on that
word. Tests and mark streams are not assumed ultimately periodic. -/
namespace ATLstar
open Formula
universe u
variable {n : Nat}

namespace WitnessData
variable (d : WitnessData n)
abbrev Index := Fin (d.extraStates+1)

def run (input : Nat → BitVec d.inputs) (i : d.Index) : Nat → d.Index
  | 0 => i
  | k+1 => d.delta (run input i k) (input k)

abbrev Recurrent (r : Nat → d.Index) (i : d.Index) := ∀ j, ∃ k, j ≤ k ∧ r k = i

def Accepts (r : Nat → d.Index) : Prop :=
  ∃ i, d.accept i = true ∧ d.Recurrent r i ∧ ∀ h, h < i → ¬ d.Recurrent r h

theorem law_of_run (M : CGS.{u} n) (w : M.Path) (k : Nat) (r : d.RunAt M w k) :
    M.Holds d.runLaw w k := by
  apply (M.holds_always _ w k).mpr
  intro j hj
  refine ⟨(M.holds_orList _ w j).mpr ?_, (M.holds_andList _ w j).mpr ?_,
    (M.holds_andList (List.flatMap _ _) w j).mpr ?_⟩
  · obtain ⟨i, hi⟩ := r.active j hj
    exact ⟨_, List.mem_map.mpr ⟨i, by simp, rfl⟩, hi⟩
  · intro f hf
    obtain ⟨i, _, hf⟩ := List.mem_flatMap.mp hf
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hf
    have ne : l ≠ i := by simpa using hl
    exact fun pair => ne (r.unique j hj l i pair.2 pair.1)
  · intro f hf
    obtain ⟨i, _, hf⟩ := List.mem_flatMap.mp hf
    obtain ⟨bs, _, rfl⟩ := List.mem_map.mp hf
    apply (M.holds_imp _ _ w j).mpr
    intro pair
    exact r.step j hj i bs pair.1 ((d.holds_pattern M w bs _ j).mp pair.2)

/-- Realize the z-labels of a prescribed run on top of a word containing the
x and v streams. The separation hypotheses follow from the rule's name checks. -/
noncomputable def labelRun (base : LTL.Word) (r : Nat → d.Index) : LTL.Word := by
  classical
  exact fun j p => if ∃ h, d.z h = p then d.z (r j) = p else base j p

theorem labelRun_at (base : LTL.Word) (r : Nat → d.Index)
    (inj : ∀ i h, d.z i = d.z h → i = h) (j) (q : d.Index) :
    d.labelRun base r j (d.z q) ↔ r j = q := by
  have existsName : ∃ h, d.z h = d.z q := ⟨q, rfl⟩
  simp only [labelRun, ite_eq_left existsName]
  exact ⟨inj _ _, congrArg d.z⟩

theorem labelRun_other (base : LTL.Word) (r : Nat → d.Index) (j p : Nat)
    (fresh : ∀ i, d.z i ≠ p) : d.labelRun base r j p ↔ base j p := by
  simp [labelRun, fresh]

theorem bounded_iff_not_recurrent (r : Nat → d.Index) (i : d.Index) :
    (∃ k, ∀ t, k ≤ t → r t ≠ i) ↔ ¬ d.Recurrent r i := by
  classical
  constructor
  · rintro ⟨k,h⟩ inf
    obtain ⟨j, hj, eq⟩ := inf k
    exact h j hj eq
  · intro no
    apply Classical.byContradiction
    intro unbounded
    apply no
    intro k
    apply Classical.byContradiction
    intro none
    exact unbounded ⟨k, fun t ht eq => none ⟨t, ht, eq⟩⟩

/-- Read the two consequences of Cert at the original starting index. -/
theorem read_certificate (valid : Valid.{u} d.certificate) (base : LTL.Word)
    (input : Nat → BitVec d.inputs) (i : d.Index)
    (inj : ∀ h l, d.z h = d.z l → h = l)
    (sepX : ∀ h l, d.z h ≠ d.x l) (sepV : ∀ h l, d.z h ≠ d.v l)
    (letters : ∀ j l, base j (d.x l) ↔ (input j).getLsbD l.val = true) :
    let r := d.run input i
    let word := d.labelRun base r
    let M := LTL.chain.{u} n word
    let w := LTL.chainPath.{u} n word
    (M.Holds (d.rho i) w 0 ↔ d.Accepts r) ∧
    (M.Holds (d.follow i) w 0 ↔ ∀ j, base (j+1) (d.v (r j))) := by
  let r := d.run input i
  let word := d.labelRun base r
  let M := LTL.chain.{u} n word
  let w := LTL.chainPath.{u} n word
  have label (j h) : M.value (d.z h) (w.val j) ↔ r j = h := d.labelRun_at base r inj j h
  have x (j l) : M.value (d.x l) (w.val j) ↔ (input j).getLsbD l.val = true :=
    (d.labelRun_other base r j _ (fun h => sepX h l)).trans (letters j l)
  have mark (j h) : M.value (d.v h) (w.val j) ↔ base j (d.v h) :=
    d.labelRun_other base r j _ (fun l => sepV l h)
  have runOK : d.RunAt M w 0 := by
    refine ⟨fun j _ => ⟨r j, (label j _).mpr rfl⟩, ?_, ?_⟩
    · intro j _ h l hh hl
      exact ((label j h).mp hh).symm.trans ((label j l).mp hl)
    · intro j _ h bs hh bits
      have eqBits : input j = bs := by
        apply BitVec.eq_of_getElem_eq
        intro l hl
        have eq := (x j ⟨l,hl⟩).symm.trans (bits ⟨l,hl⟩)
        change (input j)[l] = true ↔ bs[l] = true at eq
        grind
      apply (label (j+1) _).mpr
      change d.delta (r j) (input j) = _
      rw [(label j h).mp hh, eqBits]
  have cert := (d.certificate_at M w 0).mp (valid M w 0)
    (d.law_of_run M w 0 runOK) i ((label 0 i).mpr rfl)
  refine ⟨cert.1.trans ?_, cert.2.trans ?_⟩
  · rw [d.holds_parity]
    simp only [label, Nat.zero_le, forall_const, true_and, bounded_iff_not_recurrent,
      Accepts, Recurrent, r]
  · rw [d.holds_followLaw]
    simp only [label, mark, Nat.zero_le, forall_const]
    constructor
    · exact fun h j => h j _ rfl
    · exact fun h j l eq => eq ▸ h j

end WitnessData
end ATLstar
