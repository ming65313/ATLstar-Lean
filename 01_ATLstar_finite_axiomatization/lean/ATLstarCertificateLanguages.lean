import ATLstarCertificateProof

/-! Section c5-3 in both directions: a syntactically well-formed candidate
certificate is provable exactly when its two template languages describe the
specified run, from every initial index on every word. -/
namespace ATLstar.WitnessData
open Formula
variable {n : Nat} (d : WitnessData n)

noncomputable def inputStream (w : LTL.Word) (j : Nat) : BitVec d.inputs := by
  classical
  exact pack (fun l => decide (w j (d.x l)))

theorem inputStream_bit (w : LTL.Word) (j l) :
    (d.inputStream w j).getLsbD l.val = true ↔ w j (d.x l) := by
  classical
  simp only [inputStream,bit_pack,decide_eq_true_eq]

def OnWord (w : LTL.Word) (a : Formula n) := (LTL.chain.{0} n w).Holds a (LTL.chainPath n w) 0

def TemplateLanguages : Prop :=
  ∀ (w : LTL.Word) (i : d.Index),
    let r := d.run (d.inputStream w) i
    (OnWord w (d.rho i) ↔ d.Accepts r) ∧
    (OnWord w (d.follow i) ↔ ∀ j, w (j+1) (d.v (r j)))

private theorem pure_word_implies_linear (a : Formula n) (pure : a.PureLTL)
    (valid : ∀ w, OnWord w a) : Linear.Hilbert (Linear.erase a) := by
  obtain ⟨f,rfl⟩ := pure.toLTL
  rw [Linear.erase_embed]
  apply LTL.Canonical.valid_at_zero_complete
  intro w
  have truth := LTL.holds_inst (LTL.chain.{0} n w) (LTL.chainPath n w) Formula.atom f 0
  rw [Formula.subst_id] at truth
  exact truth.mp (valid w)

theorem linear_certificate_of_languages (rho : ∀ i, (d.rho i).PureLTL)
    (follow : ∀ i, (d.follow i).PureLTL) (languages : d.TemplateLanguages) :
    Linear.Hilbert (Linear.erase d.certificate) := by
  classical
  apply pure_word_implies_linear _ (d.pure_certificate rho follow)
  intro w
  let M := LTL.chain.{0} n w
  let path := LTL.chainPath.{0} n w
  apply (d.certificate_at M path 0).mpr
  intro law i initial
  have runLaw := d.run_of_law M path 0 law
  let r := d.run (d.inputStream w) i
  have live (j : Nat) : M.value (d.z (r j)) (path.val j) := by
    induction j with
    | zero => exact initial
    | succ j ih =>
      exact runLaw.step j (Nat.zero_le _) (r j) (d.inputStream w j) ih
        (fun l => (d.inputStream_bit w j l).symm)
  have label (j q) : M.value (d.z q) (path.val j) ↔ r j=q := by
    exact ⟨fun h => runLaw.unique j (Nat.zero_le _) _ _ (live j) h,fun eq => eq ▸ live j⟩
  have acceptance : M.Holds d.parity path 0 ↔ d.Accepts r := by
    rw [d.holds_parity]
    simp only [label,Nat.zero_le,forall_const,true_and,bounded_iff_not_recurrent,Accepts,Recurrent]
  have marks : M.Holds d.followLaw path 0 ↔ ∀ j, w (j+1) (d.v (r j)) := by
    rw [d.holds_followLaw]
    exact ⟨fun h j => h j (Nat.zero_le _) _ (live j),fun h j _ q hit => (label j q).mp hit ▸ h j⟩
  exact ⟨(languages w i).1.trans acceptance.symm,(languages w i).2.trans marks.symm⟩

theorem languages_of_valid_certificate (ok : d.Formed) (valid : Valid.{0} d.certificate) :
    d.TemplateLanguages := by
  intro w i
  let r := d.run (d.inputStream w) i
  obtain ⟨xz,_,xz_v⟩ := List.nodup_append.mp ok.templates
  obtain ⟨_,zs,x_z⟩ := List.nodup_append.mp xz
  have sepX h l : d.z h ≠ d.x l := Ne.symm (x_z _ (name_mem d.x l) _ (name_mem d.z h))
  have sepV h l : d.z h ≠ d.v l := xz_v _ (List.mem_append_right _ (name_mem d.z h)) _ (name_mem d.v l)
  have inj (h l) (eq : d.z h=d.z l) : h=l := by
    apply Fin.ext
    apply zs.eq_of_getElem_eq (by simp [zNames]) (by simp [zNames])
    simpa [zNames] using eq
  have result := d.read_certificate valid w (d.inputStream w) i inj sepX sepV
    (fun j l => (d.inputStream_bit w j l).symm)
  let tagged := d.labelRun w r
  have transfer (alphabet : List Nat) (f : Formula n) (pure : f.ltlOver alphabet = true)
      (apart : ∀ p ∈ alphabet, ∀ h, d.z h ≠ p) : OnWord tagged f ↔ OnWord w f := by
    have eq := transfer_template (LTL.chain.{0} n tagged) (LTL.chain.{0} n w)
      (LTL.chainPath n tagged) (LTL.chainPath n w) [] alphabet f pure
      (fun p hp j => d.labelRun_other w r j p (apart p hp)) 0
    have id : f.replace []=f := Formula.subst_id f
    simpa only [OnWord,id] using eq
  have offX (p) (mem : p∈d.xNames) (h) : d.z h≠p := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    exact sepX h j
  have offXV (p) (mem : p∈d.xNames++d.vNames) (h) : d.z h≠p := by
    rcases List.mem_append.mp mem with hx | hv
    · exact offX p hx h
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
      exact sepV h j
  exact ⟨(transfer _ _ (ok.rho i) offX).symm.trans result.1,
    (transfer _ _ (ok.follow i) offXV).symm.trans result.2⟩

theorem certificate_iff_languages (ok : d.Formed) : Provable d.certificate ↔ d.TemplateLanguages := by
  refine ⟨fun h => d.languages_of_valid_certificate ok (provable_valid h),fun h => ?_⟩
  have pureR := fun i => pure_of_alphabet (ok.rho i)
  have pureS := fun i => pure_of_alphabet (ok.follow i)
  have pr := d.linear_certificate_of_languages pureR pureS h
  obtain ⟨f,eq⟩ := (d.pure_certificate pureR pureS).toLTL
  rw [← eq,Linear.erase_embed] at pr
  exact eq ▸ pr.toProvable n

end ATLstar.WitnessData
