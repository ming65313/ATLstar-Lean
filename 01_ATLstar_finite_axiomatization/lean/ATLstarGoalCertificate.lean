import ATLstarMullerNumbering
import ATLstarNumberedTemplates

/-! Section c5. Construct a well-formed, provable certificate for each pure
goal. Its initial template is the supplied syntax (with a uniform shift of
template names if needed). Substitution restores the requested state tests. -/
namespace ATLstar.WitnessData
open Automata LTL
variable {n p : Nat}

def shifted (base : Nat) := substAtoms (fun j => LTL.atom (base+j))

private def header (N : Numbered (BitVec p)) (base : Nat) (C : Coalition n)
    (tests : Nat → Formula n) : WitnessData n where
  inputs := p
  extraStates := N.extra
  coalition := C
  test := fun j => tests j.val
  x := fun j => base+j.val
  z := fun i => base+p+i.val
  v := fun i => base+p+(N.extra+1)+i.val
  e := fun i => base+p+(N.extra+1)+(N.extra+1)+i.val
  p := fun i => base+p+(N.extra+1)+(N.extra+1)+(N.extra+1)+i.val
  rho := fun _ => .bot
  follow := fun _ => .bot
  delta := N.step
  accept := N.good

private theorem names_range (base width : Nat) :
    (List.finRange width).map (fun i => base+i.val) = List.range' base width := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp

private theorem header_names (N : Numbered (BitVec p)) (base) (C : Coalition n) (tests) :
    (header N base C tests).allNames = List.range' base (p+4*(N.extra+1)) := by
  simp only [header,allNames,reserved,xNames,zNames,vNames,eNames,pNames,names_range]
  let m := N.extra+1
  change List.range' base p ++ List.range' (base+p) m ++ List.range' (base+p+m) m ++
    List.range' (base+p+m+m) m ++ List.range' (base+p+m+m+m) m = _
  have append (k l : Nat) : List.range' base k ++ List.range' (base+k) l = List.range' base (k+l) := by
    simp
  simp only [Nat.add_assoc,append]
  congr 1
  omega

private theorem shifted_over (a : LTL) (width : letterWidth a≤p) (base) :
    ((shifted base a).embed (n:=n)).ltlOver (List.range' base p)=true := by
  induction a with
  | atom j =>
    change (List.range' base p).contains (base+j)=true
    simp only [List.contains_iff_mem,List.mem_range'_1]
    change j+1≤p at width
    omega
  | bot => rfl
  | neg a ih | nextTime a ih => exact ih width
  | conj a b ia ib | untilF a b ia ib =>
    exact Bool.and_eq_true_iff.mpr ⟨ia (Nat.le_trans (Nat.le_max_left ..) width),
      ib (Nat.le_trans (Nat.le_max_right ..) width)⟩

private theorem instantiate (N : Numbered (BitVec p)) (base) (C : Coalition n) (tests)
    (a : LTL) (width : letterWidth a≤p) :
    ((shifted base a).embed).replace (header N base C tests).inputsTable =
      (a.embed (n:=n)).subst tests := by
  induction a with
  | atom j =>
    change (Formula.atom (base+j)).replace _=tests j
    have hj : j<p := by change j+1≤p at width; omega
    apply replace_key
    · change (((List.finRange p).map (fun j : Fin p => (base+j.val,tests j.val))).map Prod.fst).Nodup
      simp only [List.map_map,Function.comp_def]
      rw [names_range]
      exact List.nodup_range'
    · exact List.mem_map.mpr ⟨⟨j,hj⟩,by simp,rfl⟩
  | bot => rfl
  | neg a ih => exact congrArg Formula.neg (ih width)
  | nextTime a ih => exact congrArg Formula.nextTime (ih width)
  | conj a b ia ib =>
    change Formula.conj _ _ = Formula.conj _ _
    exact congr (congrArg Formula.conj (ia (Nat.le_trans (Nat.le_max_left ..) width))) (ib (Nat.le_trans (Nat.le_max_right ..) width))
  | untilF a b ia ib =>
    change Formula.untilF _ _ = Formula.untilF _ _
    exact congr (congrArg Formula.untilF (ia (Nat.le_trans (Nat.le_max_left ..) width))) (ib (Nat.le_trans (Nat.le_max_right ..) width))

private theorem numbered_run (N : Numbered (BitVec p))
    (base : Nat) (C : Coalition n) (tests : Nat → Formula n) (rho follow : Fin (N.extra+1) → Formula n) (w : Word) (i : Fin (N.extra+1)) :
    let h := header N base C tests
    let c := {h with rho := rho,follow := follow}
    c.run (c.inputStream w) i = N.run i (h.inputStream w) := by
  dsimp only
  funext j
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (fun q => N.step q ((header N base C tests).inputStream w j)) ih

/-- The exact input goal, its instantiated objective, and the verified
finite record list all refer to the same certificate data. -/
theorem goal_certificate_layout (a : LTL) (width : letterWidth a≤p) (base : Nat) (C : Coalition n)
    (tests : Nat → Formula n) (state : ∀ j, j<p → (tests j).isState=true)
    (fresh : ∀ j, j<p → ∀ x∈(tests j).letters, x<base) :
    ∃ d : WitnessData n, ∃ i : d.Index,
      d.inputs=p ∧ (∀ j, d.test j=tests j.val) ∧ d.coalition=C ∧ d.Formed ∧ (∀ x∈d.allNames, base≤x) ∧
      d.rho i=(shifted base a).embed ∧ d.objective i=a.embed.subst tests ∧
      Linear.Hilbert (Linear.erase d.certificate) ∧ Provable d.certificate ∧
      ∃ records, checkRecords records d.certificate=true := by
  classical
  let M := ltlTable a p width
  obtain ⟨N,recognizes⟩ := numbered_of_muller M
  let h := header N base C tests
  obtain ⟨rr,ff,bounds,langs,_⟩ := h.templates_of_aperiodic N.stable
  let old := {h with rho:=rr, follow:=ff}
  let rho := fun i : h.Index => if i=N.initial then ((shifted base a).embed (n:=n)) else rr i
  let d := {h with rho,follow:=ff}
  have names : d.allNames = List.range' base (p+4*(N.extra+1)) := header_names N base C tests
  have high (x) (hx : x∈d.allNames) : base≤x := (List.mem_range'_1.mp (names ▸ hx)).1
  have initial : d.rho N.initial = (shifted base a).embed := by
    dsimp only [d,rho]
    split <;> first | rfl | contradiction
  have formed : d.Formed := by
    refine ⟨names ▸ List.nodup_range',fun j => state j j.isLt,?_,?_,fun i => (bounds i).2⟩
    · intro j
      apply List.all_eq_true.mpr
      intro x mem
      have lt := fresh j j.isLt x mem
      have nope : x∉d.allNames := fun hx => (Nat.not_le_of_lt lt) (high x hx)
      simp [nope]
    · intro i
      by_cases eq : i=N.initial
      · subst i
        rw [initial]
        change _ = true
        simpa only [d,h,header,xNames,names_range] using (shifted_over (n:=n) a width base)
      · exact (show d.rho i=rr i by simp [d,rho,eq]) ▸ (bounds i).1
  have lang : d.TemplateLanguages := by
    intro w i
    let input := h.inputStream w
    have newRun : d.run (d.inputStream w) i=N.run i input := numbered_run N base C tests rho ff w i
    have oldRun : old.run (old.inputStream w) i=N.run i input := numbered_run N base C tests rr ff w i
    have prior := langs w i
    change (OnWord w (rr i) ↔ old.Accepts (old.run (old.inputStream w) i)) ∧
      (OnWord w (ff i) ↔ ∀ j, w (j+1) (old.v (old.run (old.inputStream w) i j))) at prior
    change (OnWord w (rho i) ↔ d.Accepts (d.run (d.inputStream w) i)) ∧
      (OnWord w (ff i) ↔ ∀ j, w (j+1) (d.v (d.run (d.inputStream w) i j)))
    rw [oldRun] at prior
    rw [newRun]
    refine ⟨?_,prior.2⟩
    by_cases eq : i=N.initial
    · subst i
      rw [show rho N.initial=(shifted base a).embed from initial]
      refine (on_embed ..).trans ((subst_truth ..).trans ?_)
      have bits (k j) (hj : j<p) : (input k).getLsbD j=true ↔ w k (base+j) :=
        h.inputStream_bit w k ⟨j,hj⟩
      exact ((ltlTable_correct a width input (fun k j => w k (base+j)) bits).symm).trans
        (recognizes input).symm
    · have other : rho i=rr i := by simp [rho,eq]
      rw [other]
      exact prior.1
  have pure := d.linear_certificate_of_languages (fun i => Formula.pure_of_alphabet (formed.rho i))
    (fun i => Formula.pure_of_alphabet (formed.follow i)) lang
  have prov := (d.certificate_iff_languages formed).mpr lang
  refine ⟨d,N.initial,rfl,(fun _ => rfl),rfl,formed,high,initial,?_,pure,prov,(provable_iff_checked_records _).mp prov⟩
  unfold objective
  rw [initial]
  exact instantiate N base C tests a width


theorem goal_certificate (a : LTL) (width : letterWidth a≤p) (base : Nat) (C : Coalition n)
    (tests : Nat → Formula n) (state : ∀ j, j<p → (tests j).isState=true)
    (fresh : ∀ j, j<p → ∀ x∈(tests j).letters, x<base) :
    ∃ d : WitnessData n, ∃ i : d.Index,
      d.coalition=C ∧ d.Formed ∧ (∀ x∈d.allNames, base≤x) ∧
      d.rho i=(shifted base a).embed ∧ d.objective i=a.embed.subst tests ∧
      Linear.Hilbert (Linear.erase d.certificate) ∧ Provable d.certificate ∧
      ∃ records, checkRecords records d.certificate=true := by
  obtain ⟨d,i,_,_,h⟩ := goal_certificate_layout a width base C tests state fresh
  exact ⟨d,i,h⟩

private theorem zero_shift (a : LTL) : shifted 0 a=a := by
  induction a <;> simp_all [shifted,substAtoms]

/-- With template names starting at zero, the initial formula is literally
the original syntax. Constant state tests serve as a well-formed instance. -/
theorem pure_goal_certificate (a : LTL) (C : Coalition n) :
    ∃ d : WitnessData n, ∃ i : d.Index, d.coalition=C ∧ d.Formed ∧
      d.rho i=a.embed ∧ Linear.Hilbert (Linear.erase d.certificate) ∧
      ∃ rs, checkRecords rs d.certificate=true := by
  obtain ⟨d,i,eq,ok,_,initial,_,pure,_,records⟩ := goal_certificate (p:=letterWidth a) a
    (Nat.le_refl _) 0 C (fun _ => Formula.bot) (fun _ _ => rfl) (by simp [Formula.letters])
  exact ⟨d,i,eq,ok,(zero_shift a) ▸ initial,pure,records⟩

private theorem le_bound {xs : List Nat} {x} (mem : x∈xs) : x≤xs.foldr Nat.max 0 := by
  induction xs with
  | nil => simp at mem
  | cons j js ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact Nat.le_max_left .. 
    · exact Nat.le_trans (ih tail) (Nat.le_max_right ..)

/-- Fresh-data form for use in c6: the tests can contain arbitrary state
formulas; every reserved name also avoids a supplied finite context. -/
theorem certificate_with_tests (a : LTL) (width : letterWidth a≤p)
    (C : Coalition n) (tests : Nat → Formula n) (state : ∀ j, j<p → (tests j).isState=true)
    (context : List Nat) :
    ∃ d : WitnessData n, ∃ i : d.Index, d.inputs=p ∧ (∀ j, d.test j=tests j.val) ∧ d.coalition=C ∧ d.Formed ∧
      (∀ x∈context, x∉d.allNames) ∧ d.objective i=a.embed.subst tests ∧
      Provable d.certificate ∧ ∃ rs, checkRecords rs d.certificate=true := by
  let used := context ++ (List.range p).flatMap (fun j => (tests j).letters)
  let base := used.foldr Nat.max 0 + 1
  have lt {x} (mem : x∈used) : x<base := Nat.lt_succ_of_le (le_bound mem)
  obtain ⟨d,i,count,layout,eq,ok,high,_,obj,_,pr,rs⟩ := goal_certificate_layout a width base C tests state
    (fun j hj x hx => lt (List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,hx⟩)))
  exact ⟨d,i,count,layout,eq,ok,fun x hx hn => (Nat.not_le_of_lt (lt (List.mem_append_left _ hx))) (high x hn),
    obj,pr,rs⟩

theorem certificate_for_state_tests (a : LTL) (width : letterWidth a≤p)
    (C : Coalition n) (tests : Nat → Formula n) (state : ∀ j, j<p → (tests j).isState=true)
    (context : List Nat) :
    ∃ d : WitnessData n, ∃ i : d.Index, d.coalition=C ∧ d.Formed ∧
      (∀ x∈context, x∉d.allNames) ∧ d.objective i=a.embed.subst tests ∧
      Provable d.certificate ∧ ∃ rs, checkRecords rs d.certificate=true := by
  obtain ⟨d,i,_,_,h⟩ := certificate_with_tests a width C tests state context
  exact ⟨d,i,h⟩

end ATLstar.WitnessData
