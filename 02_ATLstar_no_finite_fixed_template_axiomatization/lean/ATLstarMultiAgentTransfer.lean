import ATLstarMultiAgentEncoding

namespace ATLstarMultiAgent
open ATLstarNonfinite.ATL ATLstarNonfinite.CTL ATLstarNonfinite.CTLAdmissible

namespace Interpretation
variable {n m : Nat} (K : Interpretation m) (d : Fin n)

noncomputable def coreTruth (a : Formula n) (i : Core m) : Prop :=
  (Game.coreGame n m K.codec.coreVal).holds d a (constPath (.inr i)) 0

noncomputable def translate : Formula n → Formula n
  | .atom p => Formula.disj
    (.conj (.neg (decode (m := m) d (goodFormula m))) (.atom (p+2*m+1)))
    (decode (m := m) d (selectTerms K.codec.outputFormula (K.codec.coreVal p)))
  | .bot => .bot
  | .neg a => .neg (translate a)
  | .conj a b => .conj (translate a) (translate b)
  | .nextTime a => .nextTime (translate a)
  | .untilF a b => .untilF (translate a) (translate b)
  | .can c a => Formula.disj
    (.conj (.neg (decode (m := m) d (goodFormula m))) (.can c (translate a)))
    (decode (m := m) d (selectTerms K.codec.outputFormula (K.coreTruth d (.can c a))))

noncomputable def translateState (a : Formula n) : Formula n :=
  Formula.disj
    (.conj (.neg (decode (m := m) d (goodFormula m))) (.can 0 (K.translate d a)))
    (.conj (decode (m := m) d (goodFormula m)) (decode (m := m) d (selectTerms colourFormula (K.coreTruth d a))))

theorem subst_state {ss : Nat → Formula n} (hs : ∀ p, (ss p).isState = true)
    (a : Formula n) (ha : a.isState = true) : (a.subst ss).isState = true :=
  Formula.subst_isState ss hs a ha

theorem decode_state (a : Term) (ha : a.state=true) : (decode (m := m) d a).isState=true :=
  subst_state (image_state d m) _ (ctlFormula_state a ha)

theorem translateState_state (a : Formula n) : (K.translateState d a).isState=true := by
  have hG := decode_state (m := m) d (goodFormula m) (goodFormula_state m)
  have ht := decode_state (m := m) d (selectTerms colourFormula (K.coreTruth d a))
    (selectTerms_state _ _ (fun i => exactFormula_state _ i))
  simp [translateState,Formula.disj,Formula.isState,hG,ht]

variable (M : CGS.{0} n)

theorem state_core (a : Formula n) (ha : a.isState=true)
    (v : Path (K.game M d).State) (k : Nat) (i : Core m)
    (hi : v k = .inr i) :
    (K.game M d).holds d a v k ↔ K.coreTruth d a i := by
  refine ((K.game M d).holds_state d a ha v (constPath (.inr i)) k 0 hi).trans ?_
  exact Game.core_holds_congr (K.game M d) (Game.coreGame n m K.codec.coreVal) d (fun p j => Iff.rfl) a (constPath i) 0

theorem holds_marker (w : M.Path) (k : Nat) :
    M.Holds (decode (m := m) d (goodFormula m)) w k ↔ (K.cut M d).test (w.val k)=true :=
  (K.holds_good M d w k).trans (K.test_true M d (w.val k)).symm

theorem select_output (P : Core m → Prop) (w : M.Path) (k : Nat) :
    M.Holds (decode (m := m) d (selectTerms K.codec.outputFormula P)) w k ↔
      ∃ i, P i ∧ (K.cut M d).project w.val k = .inr i := by
  rw [K.holds_decode M d,selectTerms_truth]
  apply exists_congr
  intro i
  exact and_congr_right (fun _ => ((K.holds_decode M d (K.codec.outputFormula i) w k).symm.trans
    (K.output_truth M d i w k)))

theorem project_false (w : M.Path) (k : Nat) (hg : (K.cut M d).test (w.val k)=false) :
    (K.cut M d).project w.val k = .inl ⟨w.val k,hg⟩ := by
  simp [Cut.project,hg]

theorem project_true (w : M.Path) (k : Nat) (hg : (K.cut M d).test (w.val k)=true) :
    (K.cut M d).project w.val k = .inr (K.output M d w.val k) := by
  simp only [Cut.project,hg,Bool.true_eq_false,dite_false]
  rfl

theorem forces_congr {c : Coalition n} (s : M.State) (a b : M.Path → Prop)
    (h : ∀ w, w.val 0=s → (a w ↔ b w)) :
    (∃ σ : M.Strategy c, ∀ w, M.Outcome s c σ w → a w) ↔
      ∃ σ : M.Strategy c, ∀ w, M.Outcome s c σ w → b w := by
  apply exists_congr
  intro σ
  exact ⟨fun ha w hw => (h w hw.1).1 (ha w hw),fun hb w hw => (h w hw.1).2 (hb w hw)⟩

theorem translated_can_outer (a b : Formula n) (c : Coalition n) (s : M.State)
    (hs : (K.cut M d).test s=false)
    (ih : ∀ v : M.Path, M.Holds a v 0 ↔
      (K.game M d).holds d b ((K.cut M d).project v.val) 0) :
    (∃ σ : M.Strategy c, ∀ v, M.Outcome s c σ v → M.Holds a v 0) ↔
      (K.game M d).Wins d c (fun v => (K.game M d).holds d b v 0) (.inl ⟨s,hs⟩) :=
  (forces_congr M s _ _ (fun v _ => ih v)).trans
    ((K.cut M d).outer_forces (K.game M d).value c ⟨s,hs⟩ (fun v => (K.game M d).holds d b v 0))

theorem translate_truth (a : Formula n) (w : M.Path) (k : Nat) :
    M.Holds (K.translate d a) w k ↔
      (K.game M d).holds d a ((K.cut M d).project w.val) k := by
  classical
  induction a generalizing w k with
  | bot => rfl
  | neg a ih => exact not_congr (ih w k)
  | conj a b ia ib => exact and_congr (ia w k) (ib w k)
  | nextTime a ih => exact ih w (k+1)
  | untilF a b ia ib =>
    simp only [translate,CGS.Holds,Game.holds,ia,ib]
  | atom p =>
    simp only [translate, M.holds_disj, M.holds_neg, M.holds_conj,
      K.holds_marker d M, K.select_output d M]
    cases hg : (K.cut M d).test (w.val k)
    · rw [K.project_false d M w k hg]
      simp only [CGS.Holds,Game.holds,K.project_false d M w k hg]
      simp
    · rw [K.project_true d M w k hg]
      simp only [Game.holds,K.project_true d M w k hg]
      simp
  | can c a ih =>
    simp only [translate, M.holds_disj, M.holds_neg, M.holds_conj,
      K.holds_marker d M, K.select_output d M]
    cases hg : (K.cut M d).test (w.val k)
    · rw [K.project_false d M w k hg]
      simp only [Bool.false_eq_true,not_false_eq_true,true_and,Sum.inl_ne_inr,and_false]
      simp only [Game.holds,K.project_false d M w k hg]
      simp only [exists_false,or_false]
      exact K.translated_can_outer d M _ _ c _ hg (fun v => ih v 0)
    · rw [K.project_true d M w k hg]
      simp only [not_true_eq_false,false_and,false_or,Sum.inr.injEq]
      exact (by
        let j := K.output M d w.val k
        change (∃ i, K.coreTruth d (.can c a) i ∧ j=i) ↔ _
        rw [K.state_core d M (.can c a) rfl _ k j (K.project_true d M w k hg)]
        exact ⟨fun ⟨i,hi,he⟩ => he.symm ▸ hi,fun hj => ⟨j,hj,rfl⟩⟩)

theorem translateState_truth (a : Formula n) (ha : a.isState=true)
    (htype : ∀ i j, K.codec.kinds i=K.codec.kinds j → (K.coreTruth d a i ↔ K.coreTruth d a j))
    (w : M.Path) (k : Nat) :
    M.Holds (K.translateState d a) w k ↔
      (K.game M d).holds d a ((K.cut M d).project w.val) k := by
  classical
  simp only [translateState,M.holds_disj,M.holds_neg,M.holds_conj,K.holds_marker d M]
  cases hg : (K.cut M d).test (w.val k)
  · simp only [Bool.false_eq_true,not_false_eq_true,true_and,false_and,or_false]
    change M.Holds (Formula.allPaths (K.translate d a)) w k ↔ _
    rw [M.holds_allPaths]
    have he (v : M.Path) (hv : v.val 0=w.val k) :
        (K.cut M d).test (v.val 0)=false := hv.symm ▸ hg
    have hr (v : M.Path) (hv : v.val 0=w.val k) :
        (K.cut M d).project v.val 0=(K.cut M d).project w.val k := by
      rw [K.project_false d M v 0 (he v hv), K.project_false d M w k hg]
      exact congrArg Sum.inl (Subtype.ext hv)
    constructor
    · intro hv
      let v := M.fromState (w.val k)
      exact ((K.game M d).holds_state d a ha _ _ 0 k (hr v rfl)).1
        ((K.translate_truth d M a v 0).1 (hv v rfl))
    · intro h v hv
      exact (K.translate_truth d M a v 0).2
        (((K.game M d).holds_state d a ha _ _ 0 k (hr v hv)).2 h)
  · simp only [not_true_eq_false,false_and,false_or,true_and]
    rw [K.holds_decode M d, selectTerms_truth]
    let j := (K.enc M d).colour (w.val k)
    have hlabels := good_labels M.Successor (K.values M d) (K.serial M) _ ((K.test_true M d _).1 hg)
    have hcol : ∀ i : Core m, ExactLabel (K.values M d) 1 i (w.val k) ↔ i=j := by
      intro i
      constructor
      · intro hi
        exact (labelOf_eq _ _ _ _ _ hi).symm
      · rintro rfl
        exact labelOf_spec _ _ _ _ hlabels.1
    simp only [colourFormula,exactFormula_truth,tail,Nat.add_zero,hcol]
    rw [K.state_core d M a ha _ k (K.output M d w.val k) (K.project_true d M w k hg)]
    have hq : (∃ i, K.coreTruth d a i ∧ i=j) ↔ K.coreTruth d a j :=
      ⟨fun ⟨i,hi,he⟩ => he ▸ hi,fun hi => ⟨j,hi,rfl⟩⟩
    exact hq.trans (htype _ _
      ((K.enc M d).output_type _ _ K.codec.same w.val k).symm)

end Interpretation
end ATLstarMultiAgent


namespace ATLstarNonfinite
open ATLstarNonfinite.ATL

def Template.tests {n : Nat} : Template n → List (Template n)
  | .stateVar i => [.stateVar i]
  | .pathVar _ | .bot => []
  | .neg a | .next a => a.tests
  | .conj a b | .untilF a b => a.tests ++ b.tests
  | .can c a => .can c a :: a.tests

def ATLRule.tests {n : Nat} (r : ATLRule n) : List (Template n) :=
  (r.conclusion :: r.premises).flatMap Template.tests

end ATLstarNonfinite

namespace ATLstarMultiAgent
open ATLstarNonfinite.ATL ATLstarNonfinite ATLstarNonfinite.CTL ATLstarNonfinite.CTLAdmissible

namespace Interpretation
variable {n m : Nat} (K : Interpretation m) (d : Fin n)

def respects (ss ps : Nat → Formula n) (ts : List (Template n)) : Prop :=
  ∀ a ∈ ts, ∀ i j, K.codec.kinds i=K.codec.kinds j →
    (K.coreTruth d (a.inst ss ps) i ↔ K.coreTruth d (a.inst ss ps) j)

theorem respects_subset (ss ps : Nat → Formula n) {ts us : List (Template n)}
    (h : K.respects d ss ps ts) (hu : ∀ a ∈ us, a ∈ ts) :
    K.respects d ss ps us := fun a ha => h a (hu a ha)

theorem chooses_same (c : Coalition n) (D : Core m → Prop) (p : Path (Core m) → Prop)
    (i : Core m) (hi : D i)
    (hs : ∀ j, D j → (Game.chooseWord d c (· = j) p ↔ Game.chooseWord d c (· = i) p)) :
    Game.chooseWord d c D p ↔ Game.chooseWord d c (· = i) p := by
  by_cases h : c.getLsbD d.val=true
  · simp only [Game.chooseWord,h,ite_true] at hs ⊢
    constructor
    · rintro ⟨y,hy,hD,hp⟩
      exact (hs (y 0) hD).1 ⟨y,hy,rfl,hp⟩
    · rintro ⟨y,hy,hD,hp⟩
      exact ⟨y,hy,hD.symm ▸ hi,hp⟩
  · simp only [Game.chooseWord,ite_eq_right h] at hs ⊢
    constructor
    · exact fun hq y hy he => hq y hy (he.symm ▸ hi)
    · exact fun hq y hy he => (hs (y 0) he).2 hq y hy rfl

variable (M : CGS.{0} n)

theorem template_transfer (ss ps : Nat → Formula n) (hs : ∀ i, (ss i).isState=true)
    (a : Template n) (ht : K.respects d ss ps a.tests) (w : M.Path) (k : Nat) :
    M.Holds (a.inst (fun i => K.translateState d (ss i)) (fun i => K.translate d (ps i))) w k ↔
      (K.game M d).holds d (a.inst ss ps) ((K.cut M d).project w.val) k := by
  induction a generalizing w k with
  | stateVar i =>
    exact K.translateState_truth d M (ss i) (hs i) (ht (.stateVar i) (by simp [Template.tests])) w k
  | pathVar i => exact K.translate_truth d M (ps i) w k
  | bot => rfl
  | neg a ih => exact not_congr (ih ht w k)
  | conj a b ia ib =>
    exact and_congr (ia (K.respects_subset d ss ps ht (fun t h => List.mem_append_left _ h)) w k)
      (ib (K.respects_subset d ss ps ht (fun t h => List.mem_append_right _ h)) w k)
  | next a ih => exact ih ht w (k+1)
  | untilF a b ia ib =>
    have ha := ia (K.respects_subset d ss ps ht (fun t h => List.mem_append_left _ h))
    have hb := ib (K.respects_subset d ss ps ht (fun t h => List.mem_append_right _ h))
    simp only [Template.inst,CGS.Holds,Game.holds,ha,hb]
  | can c a ih =>
    let lhs := a.inst (fun i => K.translateState d (ss i)) (fun i => K.translate d (ps i))
    let rhs := a.inst ss ps
    let P := fun v => (K.game M d).holds d rhs v 0
    have hh := ih (K.respects_subset d ss ps ht (fun t h => List.mem_cons_of_mem _ h))
    change (∃ σ : M.Strategy c, ∀ v, M.Outcome (w.val k) c σ v → M.Holds lhs v 0) ↔
      (K.game M d).Wins d c P ((K.cut M d).project w.val k)
    cases hg : (K.cut M d).test (w.val k)
    · rw [K.project_false d M w k hg]
      exact K.translated_can_outer d M lhs rhs c _ hg (fun v => hh v 0)
    · rw [K.project_true d M w k hg]
      let i := K.output M d w.val k
      let D := (K.entry M d (w.val k)).val
      have he : D i := ((K.enc M d).output_type _ _ K.codec.same w.val k).symm
      refine (forces_congr M (w.val k) _ _ (fun v _ => hh v 0)).trans ?_
      refine (((K.cut M d).core_forces c (w.val k) hg P).trans ?_)
      apply chooses_same d c D (fun y => P (Sum.inr ∘ y)) i he
      intro j hj
      have hkind : K.codec.kinds j=K.codec.kinds i := hj.symm.trans he
      have hs' := ht (.can c a) (by simp [Template.tests]) j i hkind
      have hstate (j : Core m) :
          Game.chooseWord d c (· = j) (fun y => P (Sum.inr ∘ y)) ↔
            K.coreTruth d (.can c rhs) j :=
        K.state_core d M (.can c rhs) rfl (constPath (.inr j)) 0 j rfl
      exact (hstate j).trans (hs'.trans (hstate i).symm)

end Interpretation

noncomputable def colourType {n m : Nat} (H : Game n m) (d : Fin n)
    (ss ps : Nat → Formula n) (ts : List (Template n)) (i : Core m) : List Bool := by
  classical
  exact ts.map (fun a => decide (H.holds d (a.inst ss ps) (constPath (.inr i)) 0))

theorem equal_colourTypes {n m : Nat} (H : Game n m) (d : Fin n)
    (ss ps : Nat → Formula n) (ts : List (Template n)) (hm : 2^ts.length < m) :
    ∃ i j, i ≠ j ∧ colourType H d ss ps ts i = colourType H d ss ps ts j := by
  classical
  apply Classical.byContradiction
  intro h
  let τ := colourType H d ss ps ts
  have inj : Function.Injective τ := fun i j he => by
    apply Classical.byContradiction
    intro hn
    exact h ⟨i,j,hn,he⟩
  have hn : ((List.finRange m).map τ).Nodup :=
    nodup_map_of_inj τ (fun _ _ eq => inj eq) (List.finRange m) (List.nodup_finRange m)
  have hs : ∀ v ∈ (List.finRange m).map τ, v ∈ allBits ts.length := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    have he : (τ i).length = ts.length := by simp [τ,colourType]
    rw [← he]
    exact mem_allBits (τ i)
  have hle := length_le_of_nodup_subset _ _ hn hs
  simp only [List.length_map,List.length_finRange,allBits_length] at hle
  omega

theorem codec_for_rule {n m : Nat} (H : Game n m) (d : Fin n) (r : ATLRule n)
    (ss ps : Nat → Formula n) (hm : 2^r.tests.length < m) :
    ∃ K : Interpretation m, (∀ p i, K.codec.coreVal p i ↔ H.value p (.inr i)) ∧
      K.respects d ss ps r.tests := by
  classical
  let τ := colourType H d ss ps r.tests
  obtain ⟨i,j,hne,he⟩ := equal_colourTypes H d ss ps r.tests hm
  let K : Interpretation m := ⟨{
    large := by have h : 0 < 2^r.tests.length := Nat.pow_pos (by decide); omega
    kinds := τ
    collapse := merge i j
    same := by
      intro l
      by_cases hl : l=i
      · subst l
        simpa [merge,τ] using he.symm
      · simp [merge,hl]
    omitted := ⟨i,merge_omits hne⟩
    coreVal := fun p i => H.value p (.inr i)
  }⟩
  refine ⟨K,fun p i => Iff.rfl,fun a ha i j h => ?_⟩
  have hh := (List.map_inj_left.mp h) a ha
  have hl : H.holds d (a.inst ss ps) (constPath (.inr i)) 0 ↔
      H.holds d (a.inst ss ps) (constPath (.inr j)) 0 := by
    by_cases hi : H.holds d (a.inst ss ps) (constPath (.inr i)) 0 <;>
      by_cases hj : H.holds d (a.inst ss ps) (constPath (.inr j)) 0 <;> simp_all
  have hCore (u : Core m) : H.holds d (a.inst ss ps) (constPath (.inr u)) 0 ↔
      K.coreTruth d (a.inst ss ps) u :=
    Game.core_holds_congr H (Game.coreGame n m K.codec.coreVal) d (fun p l => Iff.rfl) _ (constPath u) 0
  exact (hCore i).symm.trans (hl.trans (hCore j))

#print axioms Interpretation.template_transfer
#print axioms codec_for_rule

end ATLstarMultiAgent


namespace ATLstarMultiAgent
open ATLstarNonfinite.ATL ATLstarNonfinite ATLstarNonfinite.CTL ATLstarNonfinite.CTLAdmissible

/-- The remaining model-realization interface: every relevant auxiliary
counterexample must be reproduced by the same ordinary-language decoder
that translates the premises in all standard games. -/
def FaithfulRealization {n : Nat} (d : Fin n) : Prop :=
  ∀ (m : Nat) (K : Interpretation m) (H : Game n m),
    (∀ p i, K.codec.coreVal p i ↔ H.value p (.inr i)) →
    ∀ w : Path H.State, H.graph.paths w →
      ∃ (M : CGS.{0} n) (v : M.Path), ∀ a : Formula n,
        H.holds d a w 0 ↔ (K.game M d).holds d a ((K.cut M d).project v.val) 0

theorem valid_of_at_zero {n : Nat} (a : Formula n)
    (h : ∀ (M : CGS.{0} n) (w : M.Path), M.Holds a w 0) : ATLstarNonfinite.ATL.Valid.{0} a := by
  intro M w k
  have hv := (M.holds_suffix a w k 0).1 (h M (M.suffix w k))
  simpa only [Nat.add_zero] using hv

theorem preserves_of_realization {n m : Nat} (d : Fin n) (hreal : FaithfulRealization d)
    (r : ATLRule n) (hadm : ATLAdmissible r) (hm : 2^r.tests.length < m)
    (ss ps : Nat → Formula n) (hs : ∀ i, (ss i).isState=true)
    (hpre : ∀ a ∈ r.premises, GameValid d m (a.inst ss ps)) :
    GameValid d m (r.conclusion.inst ss ps) := by
  intro H w hw
  obtain ⟨K,hval,hres⟩ := codec_for_rule H d r ss ps hm
  have htests (a : Template n) (ha : a ∈ r.conclusion :: r.premises) :
      K.respects d ss ps a.tests :=
    K.respects_subset d ss ps hres (fun b hb => List.mem_flatMap.mpr ⟨a,ha,hb⟩)
  let newSS := fun i => K.translateState d (ss i)
  let newPS := fun i => K.translate d (ps i)
  have prestd (a : Template n) (ha : a ∈ r.premises) : ATLstarNonfinite.ATL.Valid.{0} (a.inst newSS newPS) := by
    apply valid_of_at_zero
    intro M v
    apply (K.template_transfer d M ss ps hs a (htests a (List.mem_cons_of_mem _ ha)) v 0).2
    exact hpre a ha (K.game M d) _ ((K.cut M d).project_paths _ v (by have := K.codec.large; omega))
  have hcon := hadm newSS newPS (fun i => K.translateState_state d (ss i)) prestd
  obtain ⟨M,v,hv⟩ := hreal m K H hval w hw
  exact (hv (r.conclusion.inst ss ps)).2
    ((K.template_transfer d M ss ps hs r.conclusion (htests _ (by simp)) v 0).1 (hcon M v 0))

def templateBound {n : Nat} : List (ATLRule n) → Nat
  | [] => 0
  | r :: rs => max r.tests.length (templateBound rs)

theorem tests_le_bound {n : Nat} (rs : List (ATLRule n)) (r : ATLRule n) (hr : r ∈ rs) :
    r.tests.length ≤ templateBound rs := by
  induction rs with
  | nil => simp at hr
  | cons q qs ih =>
    rcases List.mem_cons.mp hr with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem separator_state (n m : Nat) : (separator n m).isState=true := by
  apply ctlFormula_state
  have hp := sep_pure m
  simpa only [sep,Term.imp,Term.disj,Term.all,Term.pure,Term.state] using hp


theorem nonfinite_of_realization_state {n : Nat} (d : Fin n) (hreal : FaithfulRealization d)
    (rs : List (ATLRule n)) (hadm : ∀ r ∈ rs, ATLAdmissible r) :
    ∃ a : Formula n, a.isState = true ∧ ATLstarNonfinite.ATL.Valid.{0} a ∧ ¬ ATLDerivable rs a := by
  let colourCount := 2 ^ templateBound rs + 1
  have enoughColours : 2 ≤ colourCount := by
    exact Nat.succ_le_succ (Nat.pow_pos (by decide))
  have exceedsRuleBound (rule : ATLRule n) (member : rule ∈ rs) :
      2 ^ rule.tests.length < colourCount :=
    Nat.lt_succ_of_le (pow_mono _ _ (tests_le_bound rs rule member))
  have preserve {a : Formula n} (ha : ATLDerivable rs a) : GameValid d colourCount a := by
    induction ha with
    | infer rule member ss ps hs _ ih =>
      exact preserves_of_realization d hreal rule (hadm rule member)
        (exceedsRuleBound rule member) ss ps hs ih
    | us a ss hs _ ih => exact gameValid_us d a ss hs ih
  exact ⟨separator n colourCount, separator_state n colourCount,
    separator_valid (Nat.succ_pos _),
    fun h => separator_not_gameValid d enoughColours (preserve h)⟩

theorem nonfinite_of_realization {n : Nat} (d : Fin n) (hreal : FaithfulRealization d)
    (rs : List (ATLRule n)) (hadm : ∀ r ∈ rs, ATLAdmissible r) :
    ∃ a : Formula n, ATLstarNonfinite.ATL.Valid.{0} a ∧ ¬ ATLDerivable rs a := by
  obtain ⟨a, _, valid, underivable⟩ := nonfinite_of_realization_state d hreal rs hadm
  exact ⟨a, valid, underivable⟩

theorem no_finite_of_realization {n : Nat} (d : Fin n) (hreal : FaithfulRealization d)
    (rs : List (ATLRule n)) :
    ¬ (∀ a : Formula n, ATLDerivable rs a ↔ ATLstarNonfinite.ATL.Valid.{0} a) := by
  intro h
  obtain ⟨a, valid, underivable⟩ :=
    nonfinite_of_realization d hreal rs (admissible_of_sound_complete h)
  exact underivable ((h a).mpr valid)

#print axioms preserves_of_realization
#print axioms no_finite_of_realization

end ATLstarMultiAgent

