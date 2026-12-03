import ATLstarLTLCompleteness
import ATLstarProofData

/-! The last step of c5-3: once a finite table and its two LTL templates have
been proved correct, the certificate has a finite proof in the object system.
The two-state example for F x discharges all the semantic hypotheses. -/
namespace ATLstar
universe u
open Formula
variable {n : Nat}

namespace Formula
/-- Purity without fixing names for the finite alphabet in advance. -/
def PureLTL : Formula n → Prop
  | .atom _ | .bot => True
  | .neg a | .nextTime a => a.PureLTL
  | .conj a b | .untilF a b => a.PureLTL ∧ b.PureLTL
  | .can .. => False

theorem pure_embed (f : LTL) : (f.embed (n:=n)).PureLTL := by
  induction f <;> simp_all [LTL.embed,PureLTL]

theorem PureLTL.toLTL {a : Formula n} (h : a.PureLTL) : ∃ f : LTL, f.embed = a := by
  induction a with
  | bot => exact ⟨.bot,rfl⟩
  | atom p => exact ⟨.atom p,rfl⟩
  | neg a ih =>
    obtain ⟨f,rfl⟩ := ih h
    exact ⟨.neg f,rfl⟩
  | nextTime a ih =>
    obtain ⟨f,rfl⟩ := ih h
    exact ⟨.nextTime f,rfl⟩
  | conj a b ia ib =>
    obtain ⟨f,rfl⟩ := ia h.1
    obtain ⟨g,rfl⟩ := ib h.2
    exact ⟨.conj f g,rfl⟩
  | untilF a b ia ib =>
    obtain ⟨f,rfl⟩ := ia h.1
    obtain ⟨g,rfl⟩ := ib h.2
    exact ⟨.untilF f g,rfl⟩
  | can => exact h.elim

theorem pure_of_alphabet {a : Formula n} {letters} (h : a.ltlOver letters = true) : a.PureLTL := by
  obtain ⟨f,rfl⟩ := LTL.of_ltlOver a letters h
  exact pure_embed f

theorem PureLTL.linear {a : Formula n} (pure : a.PureLTL) (valid : Valid.{u} a) :
    Linear.Hilbert (Linear.erase a) := by
  obtain ⟨f,rfl⟩ := pure.toLTL
  rw [Linear.erase_embed]
  exact LTL.Canonical.word_complete f ((LTL.valid_embed_iff n f).mp valid)

theorem PureLTL.provable {a : Formula n} (pure : a.PureLTL) (valid : Valid.{u} a) : Provable a := by
  obtain ⟨f,rfl⟩ := pure.toLTL
  exact (LTL.Canonical.word_complete f ((LTL.valid_embed_iff n f).mp valid)).toProvable n

theorem pure_andList (fs : List (Formula n)) : (andList fs).PureLTL ↔ ∀ f ∈ fs, PureLTL f := by
  induction fs with
  | nil => simp [andList,top,PureLTL]
  | cons f fs ih =>
    cases fs with
    | nil => simp [andList]
    | cons g gs =>
      change (PureLTL f ∧ PureLTL (andList (g::gs))) ↔ _
      simp only [ih,List.forall_mem_cons]

theorem pure_orList (fs : List (Formula n)) : (orList fs).PureLTL ↔ ∀ f ∈ fs, PureLTL f := by
  induction fs with
  | nil => simp [orList,PureLTL]
  | cons f fs ih =>
    cases fs with
    | nil => simp [orList]
    | cons g gs =>
      change (PureLTL f ∧ PureLTL (orList (g::gs))) ↔ _
      simp only [ih,List.forall_mem_cons]
end Formula

theorem WitnessData.pure_certificate (d : WitnessData n)
    (rho : ∀ i, (d.rho i).PureLTL) (follow : ∀ i, (d.follow i).PureLTL) :
    d.certificate.PureLTL := by
  simp [WitnessData.certificate,WitnessData.runLaw,WitnessData.pattern,WitnessData.parity,
    WitnessData.followLaw,imp,iffF,always,eventually,top,Formula.pure_andList,Formula.pure_orList,
    PureLTL,rho,follow]
  constructor <;> intro f i j _ eq <;> subst f <;> simp [PureLTL,Formula.pure_andList]

theorem WitnessData.certificate_provable (d : WitnessData n)
    (rho : ∀ i, (d.rho i).ltlOver d.xNames = true)
    (follow : ∀ i, (d.follow i).ltlOver (d.xNames ++ d.vNames) = true)
    (valid : Valid.{u} d.certificate) : Provable d.certificate :=
  (d.pure_certificate (fun i => pure_of_alphabet (rho i)) (fun i => pure_of_alphabet (follow i))).provable valid

namespace EventuallyCertificate
theorem certificate_provable (c : Coalition n) (test : Formula n) :
    Provable (data c test).certificate := by
  apply WitnessData.certificate_provable
  · change ∀ i : Fin 2, ((data c test).rho i).ltlOver [0] = true
    intro i
    by_cases h : i=0 <;> simp [data,h,ltlOver,top,eventually]
  · change ∀ i : Fin 2, ((data c test).follow i).ltlOver [0,3,4] = true
    intro i
    by_cases h : i=0 <;> simp [data,h,ltlOver,top,eventually,always,disj]
  · exact certificate_valid.{0} c test

theorem certificate_has_checked_records (c : Coalition n) (test : Formula n) :
    ∃ records, checkRecords records (data c test).certificate = true :=
  (provable_iff_checked_records _).mp (certificate_provable c test)
end EventuallyCertificate
end ATLstar
