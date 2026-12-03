import ATLstarNonfiniteSupport.CTLAdmissible
import ATLstarNonfiniteSupport.ATLStrategy

/-! Transfer of the non-finite axiomatizability theorem to the actual
ATL* language and concurrent-game semantics of the companion project.
The main obstruction is already present for one agent. -/
namespace ATLstarNonfinite
open ATLstarNonfinite.ATL
open ATLstarNonfinite.CTL
abbrev T := ATLstarNonfinite.CTL.Term

def project : Formula 1 → T
  | .atom p => .stateVar p
  | .bot => .bot
  | .neg a => .neg (project a)
  | .conj a b => .conj (project a) (project b)
  | .nextTime a => .next (project a)
  | .untilF a b => .untilF (project a) (project b)
  | .can c a => if c.getLsbD 0 then .ex (project a) else Term.all (project a)

def embed : T → Formula 1
  | .stateVar p => .atom p
  | .pathVar _ | .bot => .bot
  | .neg a => .neg (embed a)
  | .conj a b => .conj (embed a) (embed b)
  | .next a => .nextTime (embed a)
  | .untilF a b => .untilF (embed a) (embed b)
  | .ex a => .can 1 (embed a)

theorem project_pure (a : Formula 1) : (project a).pure = true := by
  induction a <;> simp_all [project, Term.pure, Term.all]
  split <;> simp_all [Term.pure]

theorem project_state (a : Formula 1) (h : a.isState=true) : (project a).state=true := by
  induction a with
  | atom | bot => rfl
  | neg a ih => exact ih h
  | conj a b ia ib =>
    simp only [Formula.isState,Bool.and_eq_true] at h
    simp [project,Term.state,ia h.1,ib h.2]
  | nextTime | untilF => simp [Formula.isState] at h
  | can c a =>
    simp only [project]
    split <;> simp [Term.all,Term.state,Term.pure,project_pure]

theorem embed_state (a : T) (h : a.state=true) : (embed a).isState=true := by
  induction a with
  | stateVar | bot => rfl
  | pathVar | next | untilF => simp [Term.state] at h
  | neg a ih => exact ih h
  | conj a b ia ib =>
    simp only [Term.state,Bool.and_eq_true] at h
    simp [embed,Formula.isState,ia h.1,ib h.2]
  | ex => rfl

theorem project_embed (a : T) (h : a.pure=true) : project (embed a)=a := by
  induction a with
  | stateVar | bot => rfl
  | pathVar => simp [Term.pure] at h
  | neg a ih => simp [embed,project,ih h]
  | next a ih => simp [embed,project,ih h]
  | ex a ih => simp [embed,project,ih h]
  | conj a b ia ib =>
    simp only [Term.pure,Bool.and_eq_true] at h
    simp [embed,project,ia h.1,ib h.2]
  | untilF a b ia ib =>
    simp only [Term.pure,Bool.and_eq_true] at h
    simp [embed,project,ia h.1,ib h.2]

theorem tail_zero {S : Type} (w : Path S) : tail w 0=w := by funext i; simp [tail]

namespace OneAgent

variable (M : CGS.{0} 1)

theorem member (c : Coalition 1) (h : c.getLsbD 0=true) (i : Fin 1) :
    c.getLsbD i.val=true := by
  have hi : i.val=0 := by omega
  simpa [hi] using h

theorem nonmember (c : Coalition 1) (h : ¬ c.getLsbD 0=true) (i : Fin 1) :
    ¬ c.getLsbD i.val=true := by
  have hi : i.val=0 := by omega
  simpa [hi] using h

theorem outcome_all (c : Coalition 1) (h : ¬ c.getLsbD 0=true)
    (s : M.State) (σ : M.Strategy c) (v : M.Path) :
    M.Outcome s c σ v ↔ v.val 0=s := by
  refine ⟨And.left,fun h0 => ⟨h0,fun k => ?_⟩⟩
  obtain ⟨j,hj⟩ := v.property k
  exact ⟨j,fun i hi => False.elim (nonmember c h i hi),hj⟩

theorem holds_universal (c : Coalition 1) (h : ¬ c.getLsbD 0=true)
    (a : Formula 1) (w : M.Path) (k : Nat) :
    M.Holds (.can c a) w k ↔ ∀ v : M.Path, v.val 0=w.val k → M.Holds a v 0 := by
  constructor
  · rintro ⟨σ,hσ⟩ v hv
    exact hσ v ((outcome_all M c h _ σ v).2 hv)
  · intro hall
    exact ⟨fun _ s i _ => M.defaultJoint s i,fun v hv => hall v hv.1⟩

/-- With every agent (here the single agent) in the coalition, a history
    dependent strategy can force a given legal infinite state path. -/
theorem force_path (c : Coalition 1) (h : c.getLsbD 0=true) (v : M.Path) :
    ∃ σ : M.Strategy c, ∀ w, M.Outcome (v.val 0) c σ w → w=v := by
  classical
  let j (k : Nat) : M.Joint (v.val k) := Classical.choose (v.property k)
  have hj (k : Nat) : M.outcome (v.val k) (j k)=v.val (k+1) :=
    Classical.choose_spec (v.property k)
  let σ : M.Strategy c := fun past s i _ =>
    if he : s=v.val past.length then he.symm ▸ j past.length i
      else M.defaultJoint s i
  refine ⟨σ,fun w hw => Subtype.ext (funext fun k => ?_)⟩
  induction k with
  | zero => exact hw.1
  | succ k ih =>
    obtain ⟨act,ha,he⟩ := hw.2 k
    have step (s : M.State) (hs : s=v.val k) (act : M.Joint s)
        (ha : ∀ i hi, act i=σ ((List.range k).map w.val) s i hi) :
        M.outcome s act=v.val (k+1) := by
      subst s
      have heq : act=j k := by
        funext i
        have hl : ((List.range k).map w.val).length=k := by simp
        have atPath (past : List M.State) (l : Nat) (hl' : past.length=l) (i : Fin 1)
            (hi : c.getLsbD i.val=true) : σ past (v.val l) i hi=j l i := by
          subst l
          simp [σ]
        exact (ha i (member c h i)).trans (atPath _ k hl i (member c h i))
      rw [heq]
      exact hj k
    exact he.symm.trans (step _ ih act ha)

theorem holds_existential (c : Coalition 1) (h : c.getLsbD 0=true)
    (a : Formula 1) (w : M.Path) (k : Nat) :
    M.Holds (.can c a) w k ↔ ∃ v : M.Path, v.val 0=w.val k ∧ M.Holds a v 0 := by
  constructor
  · rintro ⟨σ,hσ⟩
    let policy (past : List M.State) (s : M.State) := M.completeMove (σ past s)
    let v := M.play policy (w.val k)
    have hv : M.Outcome (w.val k) c σ v :=
      M.play_outcome σ policy (fun past s => M.completeMove_agrees (σ past s)) _
    exact ⟨v,hv.1,hσ v hv⟩
  · rintro ⟨v,h0,hv⟩
    obtain ⟨σ,hσ⟩ := force_path M c h v
    refine ⟨σ,fun u hu => ?_⟩
    have hu' : M.Outcome (v.val 0) c σ u := h0.symm ▸ hu
    exact (hσ u hu').symm ▸ hv

end OneAgent

theorem project_truth (M : CGS.{0} 1) (a : Formula 1) :
    ∀ (w : M.Path) k, M.Holds a w k ↔
      Term.truth (legal M.Successor) M.value (fun _ _ => False) (project a) (tail w.val k) := by
  classical
  induction a with
  | atom | bot => intros; rfl
  | neg a ih => intro w k; exact not_congr (ih w k)
  | conj a b ia ib => intro w k; exact and_congr (ia w k) (ib w k)
  | nextTime a ih =>
    intro w k
    simpa only [CGS.Holds,project,Term.truth,tail_tail] using ih w (k+1)
  | untilF a b ia ib =>
    intro w k
    simp only [CGS.Holds,project,Term.truth,tail_tail]
    constructor
    · rintro ⟨t,hkt,hb,ha⟩
      refine ⟨t-k,?_,fun j hj => ?_⟩
      · rw [show k+(t-k)=t by omega]; exact (ib w t).1 hb
      · exact (ia w (k+j)).1 (ha (k+j) (by omega) (by omega))
    · rintro ⟨i,hi,hall⟩
      refine ⟨k+i,by omega,(ib w (k+i)).2 hi,fun j hj hji => ?_⟩
      have he : k+(j-k)=j := by omega
      exact (ia w j).2 (by simpa only [he] using hall (j-k) (by omega))
  | can c a ih =>
    intro w k
    by_cases h : c.getLsbD 0=true
    · rw [OneAgent.holds_existential M c h]
      simp only [project,h,ite_true,Term.truth]
      constructor
      · rintro ⟨v,h0,hv⟩
        refine ⟨v.val,v.property,?_,?_⟩
        · simpa [tail] using h0
        · simpa only [tail_zero] using (ih v 0).1 hv
      · rintro ⟨v,hv,h0,ha⟩
        let u : M.Path := ⟨v,hv⟩
        exact ⟨u,by simpa [tail,u] using h0,(ih u 0).2 (by simpa only [tail_zero,u] using ha)⟩
    · rw [OneAgent.holds_universal M c h]
      simp only [project,h,Bool.false_eq_true,ite_false]
      rw [Term.truth_all]
      constructor
      · intro hall v hv h0
        let u : M.Path := ⟨v,hv⟩
        simpa only [tail_zero,u] using (ih u 0).1 (hall u (by simpa [tail,u] using h0))
      · intro hall v h0
        apply (ih v 0).2
        simpa only [tail_zero] using hall v.val v.property (by simpa [tail] using h0)

/-- One agent chooses the next state directly in an arbitrary serial
    Kripke transition structure. -/
def kripkeCGS (S : Type) (R : S → S → Prop) (serial : ∀ s, ∃ t, R s t)
    (inh : Nonempty S) (V : Nat → S → Prop) : CGS.{0} 1 where
  State := S
  inhabitedState := inh
  Action := fun s _ => {t : S // R s t}
  inhabitedAction := fun s _ => (serial s).elim (fun t ht => ⟨⟨t,ht⟩⟩)
  outcome := fun _ j => (j 0).val
  value := V

theorem kripke_successor (S : Type) (R : S → S → Prop) (serial : ∀ s, ∃ t, R s t)
    (inh : Nonempty S) (V : Nat → S → Prop) :
    (kripkeCGS S R serial inh V).Successor = R := by
  funext s t
  apply propext
  constructor
  · rintro ⟨j,he⟩
    exact he ▸ (j 0).property
  · intro h
    exact ⟨fun _ => ⟨t,h⟩,rfl⟩

theorem project_valid (a : Formula 1) : ATLstarNonfinite.ATL.Valid.{0} a ↔ StandardValid (project a) := by
  constructor
  · intro h S R serial V w hw
    let M := kripkeCGS S R serial ⟨w 0⟩ V
    have he : M.Successor=R := kripke_successor S R serial _ V
    let v : M.Path := ⟨w,by change legal M.Successor w; rw [he]; exact hw⟩
    have ht := (project_truth M a v 0).1 (h M v 0)
    change Term.truth (legal M.Successor) V (fun _ _ => False) (project a) (tail w 0) at ht
    rw [he] at ht
    change Term.truth (legal R) V (fun _ _ => False) (project a) (tail w 0) at ht
    rw [tail_zero w] at ht
    exact ht
  · intro h M w k
    have hserial : ∀ s, ∃ t, M.Successor s t :=
      fun s => ⟨M.outcome s (M.defaultJoint s),M.defaultJoint s,rfl⟩
    apply (project_truth M a w k).2
    exact h M.State M.Successor hserial M.value _ (M.suffix w k).property

theorem embed_valid (a : T) (h : a.pure=true) :
    ATLstarNonfinite.ATL.Valid.{0} (embed a) ↔ StandardValid a := by
  rw [project_valid,project_embed a h]

#print axioms project_valid
#print axioms embed_valid


/-- A fixed finite ATL* template. Actual state and path formulas are
    inserted only at the corresponding metavariables; coalition symbols
    refer to the given finite agent set. -/
inductive Template (n : Nat) where
  | stateVar (i : Nat)
  | pathVar (i : Nat)
  | bot
  | neg (a : Template n)
  | conj (a b : Template n)
  | next (a : Template n)
  | untilF (a b : Template n)
  | can (c : Coalition n) (a : Template n)

def Template.inst {n : Nat} (ss ps : Nat → Formula n) : Template n → Formula n
  | .stateVar p => ss p
  | .pathVar p => ps p
  | .bot => .bot
  | .neg a => .neg (inst ss ps a)
  | .conj a b => .conj (inst ss ps a) (inst ss ps b)
  | .next a => .nextTime (inst ss ps a)
  | .untilF a b => .untilF (inst ss ps a) (inst ss ps b)
  | .can c a => .can c (inst ss ps a)

def Template.toCTL : Template 1 → T
  | .stateVar p => .stateVar p
  | .pathVar p => .pathVar p
  | .bot => .bot
  | .neg a => .neg (toCTL a)
  | .conj a b => .conj (toCTL a) (toCTL b)
  | .next a => .next (toCTL a)
  | .untilF a b => .untilF (toCTL a) (toCTL b)
  | .can c a => if c.getLsbD 0 then .ex (toCTL a) else Term.all (toCTL a)

theorem Template.project_inst (a : Template 1) (ss ps : Nat → Formula 1) :
    project (a.inst ss ps) =
      a.toCTL.subst (fun i => project (ss i)) (fun i => project (ps i)) := by
  induction a <;> simp_all [inst,toCTL,project,Term.subst,Term.all]
  split <;> simp_all [Term.subst]

theorem project_us (a : Formula 1) (ss : Nat → Formula 1) :
    project (a.subst ss) = (project a).subst (fun i => project (ss i)) (fun _ => .bot) := by
  induction a <;> simp_all [Formula.subst,project,Term.subst,Term.all]
  split <;> simp_all [Term.subst]

structure ATLRule (n : Nat) where
  premises : List (Template n)
  conclusion : Template n

def ATLRule.toCTL (r : ATLRule 1) : ATLstarNonfinite.CTL.Rule :=
  ⟨r.premises.map Template.toCTL,r.conclusion.toCTL⟩

/-- The class of finite systems under discussion: fixed rule templates
    (including empty-premise axiom templates), and theorem-level US. -/
inductive ATLDerivable {n : Nat} (rs : List (ATLRule n)) : Formula n → Prop where
  | infer (r : ATLRule n) (hr : r ∈ rs) (ss ps : Nat → Formula n)
      (hs : ∀ i, (ss i).isState=true)
      (hpre : ∀ a ∈ r.premises, ATLDerivable rs (a.inst ss ps)) :
      ATLDerivable rs (r.conclusion.inst ss ps)
  | us (a : Formula n) (ss : Nat → Formula n) (hs : ∀ i, (ss i).isState=true)
      (h : ATLDerivable rs a) : ATLDerivable rs (a.subst ss)

def ATLAdmissible {n : Nat} (r : ATLRule n) : Prop :=
  ∀ (ss ps : Nat → Formula n), (∀ i, (ss i).isState=true) →
    (∀ a ∈ r.premises, ATLstarNonfinite.ATL.Valid.{0} (a.inst ss ps)) →
    ATLstarNonfinite.ATL.Valid.{0} (r.conclusion.inst ss ps)

/-- Exact agreement between derivability and validity makes each listed rule admissible. -/
theorem admissible_of_sound_complete {n : Nat} {rs : List (ATLRule n)}
    (h : ∀ a : Formula n, ATLDerivable rs a ↔ ATLstarNonfinite.ATL.Valid.{0} a) :
    ∀ r ∈ rs, ATLAdmissible r := by
  intro rule member states paths statesOk premiseValid
  apply (h _).mp
  exact .infer rule member states paths statesOk
    (fun premise inRule => (h _).mpr (premiseValid premise inRule))

/-- For one agent the semantic equivalence holds on the entire language,
    so theorem-level admissibility transfers, not just modelwise soundness. -/
theorem projected_admissible (r : ATLRule 1) (h : ATLAdmissible r) :
    ATLstarNonfinite.CTLAdmissible.Admissible r.toCTL := by
  intro ss ps hs hp hpre
  let ssA := fun i => embed (ss i)
  let psA := fun i => embed (ps i)
  have hss : (fun i => project (ssA i))=ss :=
    funext fun i => project_embed (ss i) (Term.state_pure _ (hs i))
  have hps : (fun i => project (psA i))=ps :=
    funext fun i => project_embed (ps i) (hp i)
  have he (a : Template 1) :
      project (a.inst ssA psA)=a.toCTL.subst ss ps := by
    rw [Template.project_inst,hss,hps]
  have hvalid := h ssA psA (fun i => embed_state (ss i) (hs i)) (by
    intro a ha
    apply (project_valid _).2
    rw [he]
    exact hpre a.toCTL (List.mem_map.mpr ⟨a,ha,rfl⟩))
  have hc := (project_valid _).1 hvalid
  rw [he] at hc
  exact hc

theorem project_derivable (rs : List (ATLRule 1)) (a : Formula 1)
    (h : ATLDerivable rs a) :
    ATLstarNonfinite.CTL.Derivable (rs.map ATLRule.toCTL) (project a) := by
  induction h with
  | infer r hr ss ps hs hpre ih =>
    rw [Template.project_inst]
    apply ATLstarNonfinite.CTL.Derivable.infer r.toCTL (List.mem_map.mpr ⟨r,hr,rfl⟩)
      (fun i => project (ss i)) (fun i => project (ps i))
      (fun i => project_state (ss i) (hs i)) (fun i => project_pure (ps i))
    intro b hb
    rcases List.mem_map.mp hb with ⟨a,ha,rfl⟩
    rw [← Template.project_inst]
    exact ih a ha
  | us a ss hs h ih =>
    rw [project_us]
    exact ATLstarNonfinite.CTL.Derivable.us (project a) (project_pure a)
      (fun i => project (ss i)) (fun i => project_state (ss i) (hs i)) ih

/-- Non-finite axiomatizability of ATL* with a single agent, allowing
    every theorem-admissible fixed rule template and unrestricted US. -/
theorem nonfinite_ATLstar_one (rs : List (ATLRule 1))
    (hadm : ∀ r ∈ rs, ATLAdmissible r) :
    ∃ a : Formula 1, ATLstarNonfinite.ATL.Valid.{0} a ∧ ¬ ATLDerivable rs a := by
  obtain ⟨a,hpure,hvalid,hnot⟩ := ATLstarNonfinite.CTLAdmissible.nonfinite_admissible
    (rs.map ATLRule.toCTL) (by
      intro r hr
      rcases List.mem_map.mp hr with ⟨q,hq,rfl⟩
      exact projected_admissible q (hadm q hq))
  refine ⟨embed a,(embed_valid a hpure).2 hvalid,fun hd => ?_⟩
  have ht := project_derivable rs (embed a) hd
  rw [project_embed a hpure] at ht
  exact hnot ht

theorem no_finite_ATLstar_one (rs : List (ATLRule 1)) :
    ¬ (∀ a : Formula 1, ATLDerivable rs a ↔ ATLstarNonfinite.ATL.Valid.{0} a) := by
  intro h
  obtain ⟨a, valid, underivable⟩ :=
    nonfinite_ATLstar_one rs (admissible_of_sound_complete h)
  exact underivable ((h a).mpr valid)

/-- A uniform axiomatization must handle all positive finite agent
    counts, including one. -/
theorem no_uniform_finite_ATLstar (rs : ∀ n, List (ATLRule n)) :
    ¬ (∀ n, 0<n → ∀ a : Formula n, ATLDerivable (rs n) a ↔ ATLstarNonfinite.ATL.Valid.{0} a) := by
  intro h
  exact no_finite_ATLstar_one (rs 1) (h 1 (by decide))

#print axioms projected_admissible
#print axioms project_derivable
#print axioms nonfinite_ATLstar_one
#print axioms no_finite_ATLstar_one
#print axioms no_uniform_finite_ATLstar

end ATLstarNonfinite


