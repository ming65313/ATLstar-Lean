import Std

namespace CTLstarCompression

abbrev Path (S : Type) := Nat → S

def tail {S : Type} (w : Path S) (i : Nat) : Path S := fun j => w (i+j)

theorem tail_tail {S : Type} (w : Path S) (i j : Nat) :
    tail (tail w i) j = tail w (i+j) := by
  funext k
  simp [tail, Nat.add_assoc]

inductive Term where
  | stateVar (i : Nat)
  | pathVar (i : Nat)
  | bot
  | neg (a : Term)
  | conj (a b : Term)
  | next (a : Term)
  | untilF (a b : Term)
  | ex (a : Term)
  deriving DecidableEq, Repr

namespace Term

def truth {S : Type} (B : Path S → Prop) (vs : Nat → S → Prop)
    (vp : Nat → Path S → Prop) : Term → Path S → Prop
  | .stateVar j, w => vs j (w 0)
  | .pathVar j, w => vp j w
  | .bot, _ => False
  | .neg a, w => ¬ truth B vs vp a w
  | .conj a b, w => truth B vs vp a w ∧ truth B vs vp b w
  | .next a, w => truth B vs vp a (tail w 1)
  | .untilF a b, w =>
      ∃ i, truth B vs vp b (tail w i) ∧ ∀ j, j < i → truth B vs vp a (tail w j)
  | .ex a, w =>
      ∃ v, B v ∧ v 0 = w 0 ∧ truth B vs vp a v

/-- Only state variable occurrences and existential path quantifications need
    to be included when forming the type of a state. -/
def stateTests : Term → List Term
  | .stateVar j => [.stateVar j]
  | .pathVar _ | .bot => []
  | .neg a | .next a => stateTests a
  | .conj a b | .untilF a b => stateTests a ++ stateTests b
  | .ex a => .ex a :: stateTests a

end Term

variable {S : Type}
variable (B : Path S → Prop)
variable (vs : Nat → S → Prop) (vp : Nat → Path S → Prop)

def constPath (s : S) : Path S := fun _ => s

def typEq (tests : List Term) (s t : S) : Prop :=
  ∀ a ∈ tests, Term.truth B vs vp a (constPath s) ↔ Term.truth B vs vp a (constPath t)

noncomputable def selectPath (f : S → S) (w : Path S) : Path S := by
  classical
  exact if B w then w else f ∘ w

theorem selectPath_good (f : S → S) (mapGood : ∀ w : Path S, B (f ∘ w)) (w : Path S) :
    B (selectPath B f w) := by
  classical
  by_cases h : B w
  · simp [selectPath, h]
  · simpa [selectPath, h] using mapGood w

theorem selectPath_fix (f : S → S) {w : Path S} (h : B w) :
    selectPath B f w = w := by
  classical
  simp [selectPath, h]

theorem selectPath_tail (f : S → S)
    (shiftInv : ∀ (w : Path S) i, B (tail w i) ↔ B w) (w : Path S) (i : Nat) :
    selectPath B f (tail w i) = tail (selectPath B f w) i := by
  classical
  by_cases h : B w
  · have h' := (shiftInv w i).2 h
    simp [selectPath, h, h']
  · have h' : ¬ B (tail w i) := fun hh => h ((shiftInv w i).1 hh)
    simp only [selectPath, ite_eq_right h, ite_eq_right h']; rfl

theorem selectPath_type (f : S → S) (tests : List Term)
    (sameType : ∀ s, typEq B vs vp tests s (f s)) (w : Path S) :
    typEq B vs vp tests (w 0) (selectPath B f w 0) := by
  classical
  by_cases h : B w
  · simp [selectPath, h, typEq]
  · simpa [selectPath, h] using sameType (w 0)

theorem typEq_restrict (ts us : List Term) (h : ∀ a ∈ us, a ∈ ts)
    {s t : S} (ht : typEq B vs vp ts s t) : typEq B vs vp us s t :=
  fun a ha => ht a (h a ha)

/-- Core compression theorem: for every fixed template, path variables can be
    given their original value on B and the value on the compressed path
    off B. Only state-level tests of the outer template must be preserved. -/
theorem preservation (f : S → S)
    (mapGood : ∀ w : Path S, B (f ∘ w))
    (shiftInv : ∀ (w : Path S) i, B (tail w i) ↔ B w)
    (a : Term) (sameType : ∀ s, typEq B vs vp a.stateTests s (f s)) :
    ∀ w, Term.truth (fun _ => True) vs (fun j v => vp j (selectPath B f v)) a w
      ↔ Term.truth B vs vp a (selectPath B f w) := by
  classical
  induction a with
  | stateVar j =>
    intro w
    exact (selectPath_type B vs vp f _ sameType w) (.stateVar j) (by simp [Term.stateTests])
  | pathVar j =>
    intro w
    rfl
  | bot =>
    intro w
    rfl
  | neg a ih =>
    intro w
    simp only [Term.truth, not_congr (ih sameType w)]
  | conj a b iha ihb =>
    intro w
    have ha : ∀ s, typEq B vs vp a.stateTests s (f s) :=
      fun s => typEq_restrict B vs vp _ _ (by intro c hc; simp only [Term.stateTests, List.mem_append]; exact Or.inl hc) (sameType s)
    have hb : ∀ s, typEq B vs vp b.stateTests s (f s) :=
      fun s => typEq_restrict B vs vp _ _ (by intro c hc; simp only [Term.stateTests, List.mem_append]; exact Or.inr hc) (sameType s)
    simp only [Term.truth, iha ha w, ihb hb w]
  | next a ih =>
    intro w
    simp only [Term.truth, ih sameType, selectPath_tail B f shiftInv]
  | untilF a b iha ihb =>
    intro w
    have ha : ∀ s, typEq B vs vp a.stateTests s (f s) :=
      fun s => typEq_restrict B vs vp _ _ (by intro c hc; simp only [Term.stateTests, List.mem_append]; exact Or.inl hc) (sameType s)
    have hb : ∀ s, typEq B vs vp b.stateTests s (f s) :=
      fun s => typEq_restrict B vs vp _ _ (by intro c hc; simp only [Term.stateTests, List.mem_append]; exact Or.inr hc) (sameType s)
    simp only [Term.truth, iha ha, ihb hb, selectPath_tail B f shiftInv]
  | ex a ih =>
    intro w
    have ha : ∀ s, typEq B vs vp a.stateTests s (f s) :=
      fun s => typEq_restrict B vs vp _ _ (by intro c hc; simp only [Term.stateTests, List.mem_cons]; exact Or.inr hc) (sameType s)
    have hrt := selectPath_type B vs vp f _ sameType w (.ex a) (by simp [Term.stateTests])
    change (∃ v, True ∧ v 0 = w 0 ∧
      Term.truth (fun _ => True) vs (fun j z => vp j (selectPath B f z)) a v) ↔
      Term.truth B vs vp (.ex a) (selectPath B f w)
    have heq : Term.truth B vs vp (.ex a) (selectPath B f w) ↔
        Term.truth B vs vp (.ex a) (constPath (w 0)) := hrt.symm
    rw [heq]
    constructor
    · rintro ⟨v, _, hv, h⟩
      have ht := selectPath_type B vs vp f _ sameType v (.ex a) (by simp [Term.stateTests])
      have aux : Term.truth B vs vp (.ex a) (constPath (selectPath B f v 0)) :=
        ⟨selectPath B f v, selectPath_good B f mapGood v, rfl, (ih ha v).1 h⟩
      simpa [hv] using ht.mpr aux
    · rintro ⟨v, hv, h0, h⟩
      refine ⟨v, trivial, h0, (ih ha v).2 ?_⟩
      simpa [selectPath_fix B f hv] using h

#print axioms preservation


/-! From semantic path variables back to ordinary CTL* formulas. -/

namespace Term

def disj (a b : Term) : Term := .neg (.conj (.neg a) (.neg b))
def top : Term := .neg .bot
def imp (a b : Term) : Term := disj (.neg a) b
def all (a : Term) : Term := .neg (.ex (.neg a))
def eventually (a : Term) : Term := .untilF top a
def always (a : Term) : Term := .neg (eventually (.neg a))

def orList : List Term → Term
  | [] => .bot
  | a :: as => disj a (orList as)

def andList : List Term → Term
  | [] => top
  | a :: as => .conj a (andList as)

def subst (ss ps : Nat → Term) : Term → Term
  | .stateVar i => ss i
  | .pathVar i => ps i
  | .bot => .bot
  | .neg a => .neg (subst ss ps a)
  | .conj a b => .conj (subst ss ps a) (subst ss ps b)
  | .next a => .next (subst ss ps a)
  | .untilF a b => .untilF (subst ss ps a) (subst ss ps b)
  | .ex a => .ex (subst ss ps a)

def pure : Term → Bool
  | .pathVar _ => false
  | .stateVar _ | .bot => true
  | .neg a | .next a | .ex a => pure a
  | .conj a b | .untilF a b => pure a && pure b

def state : Term → Bool
  | .stateVar _ | .bot => true
  | .neg a => state a
  | .conj a b => state a && state b
  | .ex a => pure a
  | _ => false

theorem state_invariant {S : Type} (B : Path S → Prop) (vs : Nat → S → Prop)
    (vp : Nat → Path S → Prop) (a : Term) (h : a.state = true) (w v : Path S)
    (h0 : w 0 = v 0) : truth B vs vp a w ↔ truth B vs vp a v := by
  induction a with
  | stateVar p => simp [truth, h0]
  | pathVar p => simp [state] at h
  | bot => rfl
  | neg a ih => simpa only [truth] using not_congr (ih h)
  | conj a b iha ihb =>
    simp only [state, Bool.and_eq_true] at h
    simp only [truth, iha h.1, ihb h.2]
  | next a => simp [state] at h
  | untilF a b => simp [state] at h
  | ex a => simp [truth, h0]

theorem truth_subst {S : Type} (B : Path S → Prop) (V : Nat → S → Prop)
    (ss ps : Nat → Term) (hs : ∀ i, (ss i).state = true) (a : Term) (w : Path S) :
    truth B V (fun _ _ => False) (a.subst ss ps) w ↔
      truth B (fun i s => truth B V (fun _ _ => False) (ss i) (constPath s))
        (fun i v => truth B V (fun _ _ => False) (ps i) v) a w := by
  induction a generalizing w with
  | stateVar i => exact state_invariant B V _ (ss i) (hs i) w (constPath (w 0)) rfl
  | pathVar i => rfl
  | bot => rfl
  | neg a ih => exact not_congr (ih w)
  | conj a b iha ihb => simp only [subst, truth, iha, ihb]
  | next a ih => exact ih (tail w 1)
  | untilF a b iha ihb => simp only [subst, truth, iha, ihb]
  | ex a ih => simp only [subst, truth, ih]

theorem truth_disj {S : Type} (B : Path S → Prop) (vs : Nat → S → Prop)
    (vp : Nat → Path S → Prop) (a b : Term) (w : Path S) :
    truth B vs vp (disj a b) w ↔ truth B vs vp a w ∨ truth B vs vp b w := by
  classical
  simp only [disj, truth]
  by_cases h : truth B vs vp a w <;> simp [h]

theorem truth_orList {S : Type} (B : Path S → Prop) (vs : Nat → S → Prop)
    (vp : Nat → Path S → Prop) (l : List Term) (w : Path S) :
    truth B vs vp (orList l) w ↔ ∃ a ∈ l, truth B vs vp a w := by
  induction l with
  | nil => simp [orList, truth]
  | cons a l ih =>
    rw [orList, truth_disj, ih]
    constructor
    · rintro (h | ⟨b, hb, hv⟩)
      · exact ⟨a, by simp, h⟩
      · exact ⟨b, by simp [hb], hv⟩
    · rintro ⟨b, hb, hv⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl hv
      · exact Or.inr ⟨b, hb, hv⟩

theorem truth_eventually {S : Type} (B : Path S → Prop) (vs : Nat → S → Prop)
    (vp : Nat → Path S → Prop) (a : Term) (w : Path S) :
    truth B vs vp (eventually a) w ↔ ∃ i, truth B vs vp a (tail w i) := by
  simp [eventually, top, truth]

theorem truth_always {S : Type} (B : Path S → Prop) (vs : Nat → S → Prop)
    (vp : Nat → Path S → Prop) (a : Term) (w : Path S) :
    truth B vs vp (always a) w ↔ ∀ i, truth B vs vp a (tail w i) := by
  classical
  simp [always, truth, truth_eventually]

theorem pure_disj (a b : Term) : (disj a b).pure = (a.pure && b.pure) := rfl
theorem state_disj (a b : Term) : (disj a b).state = (a.state && b.state) := rfl

theorem state_orList (l : List Term) (h : ∀ a ∈ l, a.state = true) :
    (orList l).state = true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [orList, state_disj, Bool.and_eq_true]
    exact ⟨h a (by simp), ih (fun x hx => h x (by simp [hx]))⟩

theorem state_pure (a : Term) (h : a.state = true) : a.pure = true := by
  induction a with
  | stateVar p | bot => rfl
  | pathVar p | next a | untilF a b => simp [state] at h
  | neg a ih => exact ih h
  | conj a b iha ihb =>
    simp only [state, Bool.and_eq_true] at h
    simp [pure, iha h.1, ihb h.2]
  | ex a => exact h

theorem pure_orList (l : List Term) (h : ∀ a ∈ l, a.pure = true) :
    (orList l).pure = true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [orList, pure_disj, Bool.and_eq_true]
    exact ⟨h a (by simp), ih (fun x hx => h x (by simp [hx]))⟩

end Term

open Term

/-- Every state has its own ordinary propositional letter. -/
def label {m : Nat} (j : Nat) (s : Fin m) : Prop := j = s.val

noncomputable def labelSet {m : Nat} (P : Fin m → Prop) : Term := by
  classical
  exact orList ((List.finRange m).map fun s => if P s then .stateVar s.val else .bot)

theorem labelSet_state {m : Nat} (P : Fin m → Prop) : (labelSet P).state = true := by
  classical
  apply state_orList
  intro a ha
  simp only [List.mem_map] at ha
  rcases ha with ⟨s, _, rfl⟩
  split <;> rfl

theorem labelSet_truth {m : Nat} (P : Fin m → Prop) (B : Path (Fin m) → Prop)
    (w : Path (Fin m)) :
    truth B label (fun _ _ => False) (labelSet P) w ↔ P (w 0) := by
  classical
  rw [labelSet, truth_orList]
  constructor
  · rintro ⟨a, ha, hv⟩
    rcases List.mem_map.mp ha with ⟨s, _, rfl⟩
    by_cases h : P s
    · have he : s.val = (w 0).val := by simpa [h, truth, label] using hv
      exact Fin.eq_of_val_eq he ▸ h
    · simp [h, truth] at hv
  · intro h
    refine ⟨.stateVar (w 0).val, List.mem_map.mpr ⟨w 0, by simp, by simp [h]⟩, ?_⟩
    simp [truth, label]

/-- Replace each maximal state test by its truth set in the bundled model.
    The result is a pure linear-time formula over the state-name alphabet. -/
noncomputable def flatten {m : Nat} (B : Path (Fin m) → Prop)
    (V : Nat → Fin m → Prop) (f : Fin m → Fin m) : Term → Term
  | .stateVar i => labelSet (fun s => V i (f s))
  | .pathVar _ | .bot => .bot
  | .neg a => .neg (flatten B V f a)
  | .conj a b => .conj (flatten B V f a) (flatten B V f b)
  | .next a => .next (flatten B V f a)
  | .untilF a b => .untilF (flatten B V f a) (flatten B V f b)
  | .ex a => labelSet (fun s => truth B V (fun _ _ => False) (.ex a) (constPath (f s)))

theorem flatten_pure {m : Nat} (B : Path (Fin m) → Prop)
    (V : Nat → Fin m → Prop) (f : Fin m → Fin m) (a : Term) :
    (flatten B V f a).pure = true := by
  induction a <;> simp [flatten, Term.pure, *, state_pure _ (labelSet_state _)]

theorem flatten_truth {m : Nat} (B : Path (Fin m) → Prop)
    (V : Nat → Fin m → Prop) (f : Fin m → Fin m) (a : Term) (w : Path (Fin m)) :
    truth (fun _ => True) label (fun _ _ => False) (flatten B V f a) w ↔
      truth B V (fun _ _ => False) a (f ∘ w) := by
  induction a generalizing w with
  | stateVar i => exact labelSet_truth _ _ _
  | pathVar i | bot => rfl
  | neg a ih => exact not_congr (ih w)
  | conj a b iha ihb => simp only [flatten, truth, iha, ihb]
  | next a ih =>
    exact ih (tail w 1)
  | untilF a b iha ihb =>
    simp only [flatten, truth, iha, ihb]
    rfl
  | ex a => exact labelSet_truth _ _ _

/-- Path bundle on a complete m-state transition structure: at least one
    state is eventually absent. This removes exactly the paths that visit
    all states infinitely often. -/
def bundle {m : Nat} (w : Path (Fin m)) : Prop :=
  ∃ s, ∃ N : Nat, ∀ i, N ≤ i → w i ≠ s

theorem bundle_shift {m : Nat} (w : Path (Fin m)) (j : Nat) :
    bundle (tail w j) ↔ bundle w := by
  constructor
  · rintro ⟨s, N, h⟩
    refine ⟨s, j+N, fun i hi => ?_⟩
    have eq : j+(i-j)=i := by omega
    have hN : N ≤ i-j := by omega
    simpa only [tail, eq] using h (i-j) hN
  · rintro ⟨s, N, h⟩
    exact ⟨s, N, fun i hi => h (j+i) (by omega)⟩

theorem omitted_bundle {m : Nat} (f : Fin m → Fin m) (s : Fin m)
    (h : ∀ t, f t ≠ s) (w : Path (Fin m)) : bundle (f ∘ w) :=
  ⟨s, 0, fun i _ => h (w i)⟩

def bundleFormula (m : Nat) : Term :=
  orList ((List.finRange m).map fun s => eventually (always (.neg (.stateVar s.val))))

theorem bundleFormula_pure (m : Nat) : (bundleFormula m).pure = true := by
  apply pure_orList
  intro a ha
  rcases List.mem_map.mp ha with ⟨s, _, rfl⟩
  rfl

theorem bundleFormula_truth {m : Nat} (w : Path (Fin m)) :
    truth (fun _ => True) label (fun _ _ => False) (bundleFormula m) w ↔ bundle w := by
  classical
  simp only [bundleFormula, truth_orList, List.mem_map]
  constructor
  · rintro ⟨a, ⟨s, _, rfl⟩, h⟩
    rw [truth_eventually] at h
    rcases h with ⟨N, h⟩
    rw [truth_always] at h
    refine ⟨s, N, fun i hi hEq => ?_⟩
    have eq : N+(i-N)=i := by omega
    have h' := h (i-N)
    simp only [truth, label, tail, Nat.add_zero, eq] at h'
    exact h' (congrArg Fin.val hEq).symm
  · rintro ⟨s, N, h⟩
    refine ⟨_, ⟨s, by simp, rfl⟩, (truth_eventually _ _ _ _ _).2 ⟨N, ?_⟩⟩
    apply (truth_always _ _ _ _ _).2
    intro i
    simp only [truth, label, tail, Nat.add_zero]
    intro he
    exact h (N+i) (by omega) (Fin.eq_of_val_eq he.symm)

noncomputable def extendPathFormula {m : Nat} (V : Nat → Fin m → Prop)
    (f : Fin m → Fin m) (a : Term) : Term :=
  disj (.conj (bundleFormula m) (flatten bundle V id a))
    (.conj (.neg (bundleFormula m)) (flatten bundle V f a))

theorem extendPathFormula_pure {m : Nat} (V : Nat → Fin m → Prop)
    (f : Fin m → Fin m) (a : Term) : (extendPathFormula V f a).pure = true := by
  simp [extendPathFormula, pure_disj, Term.pure, bundleFormula_pure, flatten_pure]

theorem extendPathFormula_truth {m : Nat} (V : Nat → Fin m → Prop)
    (f : Fin m → Fin m) (a : Term) (w : Path (Fin m)) :
    truth (fun _ => True) label (fun _ _ => False) (extendPathFormula V f a) w ↔
      truth bundle V (fun _ _ => False) a (selectPath bundle f w) := by
  classical
  simp only [extendPathFormula, truth_disj, truth, bundleFormula_truth, flatten_truth]
  by_cases h : bundle w
  · simp [selectPath, h, Function.comp_def]
  · simp [selectPath, h]

#print axioms flatten_truth
#print axioms extendPathFormula_truth


/-! Finite pattern lower bound, including genuinely arbitrary path parameters. -/

def allBits : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (allBits n).map (fun l => false :: l) ++
      (allBits n).map (fun l => true :: l)

theorem allBits_length (n : Nat) : (allBits n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [allBits, ih, Nat.pow_succ]; omega

theorem mem_allBits (l : List Bool) : l ∈ allBits l.length := by
  induction l with
  | nil => simp [allBits]
  | cons b l ih =>
    cases b <;> simp [allBits, List.mem_map, ih]

theorem length_le_of_nodup_subset {α : Type} [BEq α] [LawfulBEq α]
    (l r : List α) (hn : l.Nodup) (hs : ∀ a ∈ l, a ∈ r) :
    l.length ≤ r.length := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    have ha : a ∈ r := hs a (by simp)
    have hnd := List.nodup_cons.mp hn
    have hlen := ih (r.erase a) hnd.2 (by
      intro b hb
      have hne : b ≠ a := by
        intro e
        exact hnd.1 (e ▸ hb)
      exact (List.mem_erase_of_ne hne).2 (hs b (by simp [hb])))
    rw [List.length_erase_of_mem ha] at hlen
    have hpos := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

theorem nodup_map_of_inj {α β : Type} (f : α → β)
    (inj : ∀ a b, f a = f b → a = b) (l : List α) (hn : l.Nodup) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hnd := List.nodup_cons.mp hn
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2⟩
    intro h
    rcases List.mem_map.mp h with ⟨b, hb, he⟩
    exact hnd.1 (inj b a he ▸ hb)

noncomputable def typeCode {S : Type} (B : Path S → Prop)
    (vs : Nat → S → Prop) (vp : Nat → Path S → Prop) (tests : List Term) (s : S) : List Bool := by
  classical
  exact tests.map fun a => decide (truth B vs vp a (constPath s))

theorem typeCode_eq {S : Type} (B : Path S → Prop)
    (vs : Nat → S → Prop) (vp : Nat → Path S → Prop) (tests : List Term) (s t : S)
    (h : typeCode B vs vp tests s = typeCode B vs vp tests t) :
    typEq B vs vp tests s t := by
  classical
  intro a ha
  unfold typeCode at h
  have hb := List.map_inj_left.mp h a ha
  by_cases h1 : truth B vs vp a (constPath s) <;>
    by_cases h2 : truth B vs vp a (constPath t) <;> simp [h1, h2] at hb ⊢

theorem pigeonhole_type {m : Nat} (B : Path (Fin m) → Prop)
    (vs : Nat → Fin m → Prop) (vp : Nat → Path (Fin m) → Prop)
    (tests : List Term) (hm : 2^tests.length < m) :
    ∃ s t, s ≠ t ∧ typEq B vs vp tests s t := by
  classical
  apply Classical.byContradiction
  intro hn
  let code := typeCode B vs vp tests
  have inj : ∀ s t, code s = code t → s = t := by
    intro s t h
    apply Classical.byContradiction
    intro hne
    exact hn ⟨s, t, hne, typeCode_eq B vs vp tests s t h⟩
  have hnd := nodup_map_of_inj code inj (List.finRange m) (List.nodup_finRange m)
  have hsub : ∀ a ∈ (List.finRange m).map code, a ∈ allBits tests.length := by
    intro a ha
    rcases List.mem_map.mp ha with ⟨s, _, rfl⟩
    have he : (code s).length = tests.length := by simp [code, typeCode]
    rw [← he]
    exact mem_allBits (code s)
  have hlen := length_le_of_nodup_subset _ _ hnd hsub
  simp only [List.length_map, List.length_finRange, allBits_length] at hlen
  omega

noncomputable def merge {m : Nat} (s t : Fin m) (u : Fin m) : Fin m :=
  if u = s then t else u

theorem merge_omits {m : Nat} {s t : Fin m} (hne : s ≠ t) :
    ∀ u, merge s t u ≠ s := by
  intro u
  by_cases h : u = s
  · simpa [merge,h] using Ne.symm hne
  · simp [merge,h]

theorem merge_same {m : Nat} (B : Path (Fin m) → Prop)
    (vs : Nat → Fin m → Prop) (vp : Nat → Path (Fin m) → Prop)
    (tests : List Term) {s t : Fin m} (h : typEq B vs vp tests s t) :
    ∀ u, typEq B vs vp tests u (merge s t u) := by
  intro u
  by_cases he : u = s
  · subst u
    simpa [merge] using h
  · simp [merge,he,typEq]

def instanceVS {m : Nat} (V : Nat → Fin m → Prop) (ss : Nat → Term) :
    Nat → Fin m → Prop := fun i s => truth bundle V (fun _ _ => False) (ss i) (constPath s)

def instanceVP {m : Nat} (V : Nat → Fin m → Prop) (ps : Nat → Term) :
    Nat → Path (Fin m) → Prop := fun i w => truth bundle V (fun _ _ => False) (ps i) w

noncomputable def liftedSS {m : Nat} (V : Nat → Fin m → Prop) (ss : Nat → Term) :
    Nat → Term := fun i => labelSet (instanceVS V ss i)

noncomputable def liftedPS {m : Nat} (V : Nat → Fin m → Prop) (f : Fin m → Fin m)
    (ps : Nat → Term) : Nat → Term := fun i => extendPathFormula V f (ps i)

theorem liftedSS_state {m : Nat} (V : Nat → Fin m → Prop) (ss : Nat → Term) :
    ∀ i, (liftedSS V ss i).state = true := fun _ => labelSet_state _

theorem liftedPS_pure {m : Nat} (V : Nat → Fin m → Prop) (f : Fin m → Fin m)
    (ps : Nat → Term) : ∀ i, (liftedPS V f ps i).pure = true :=
  fun i => extendPathFormula_pure V f (ps i)

/-- All the substitutions constructed in the semantic argument are ordinary
    CTL* formulas: path parameters become guarded LTL formulas, and state
    parameters become Boolean combinations of state-name atoms. -/
theorem instance_transfer {m : Nat} (V : Nat → Fin m → Prop) (ss ps : Nat → Term)
    (hs : ∀ i, (ss i).state = true) (f : Fin m → Fin m)
    (hgood : ∀ w, bundle (f ∘ w)) (a : Term)
    (htype : ∀ s, typEq bundle (instanceVS V ss) (instanceVP V ps) a.stateTests s (f s))
    (w : Path (Fin m)) :
    truth (fun _ => True) label (fun _ _ => False)
      (a.subst (liftedSS V ss) (liftedPS V f ps)) w ↔
    truth bundle V (fun _ _ => False) (a.subst ss ps) (selectPath bundle f w) := by
  classical
  rw [truth_subst _ _ _ _ (liftedSS_state V ss), truth_subst _ _ _ _ hs]
  have hv : (fun i s => truth (fun _ => True) label (fun _ _ => False)
      (liftedSS V ss i) (constPath s)) = instanceVS V ss := by
    funext i s
    apply propext
    exact labelSet_truth _ _ _
  have hp : (fun i v => truth (fun _ => True) label (fun _ _ => False)
      (liftedPS V f ps i) v) = (fun i v => instanceVP V ps i (selectPath bundle f v)) := by
    funext i v
    apply propext
    exact extendPathFormula_truth V f (ps i) v
  rw [hv,hp]
  exact preservation bundle (instanceVS V ss) (instanceVP V ps)
    f hgood bundle_shift a htype w

structure Rule where
  premises : List Term
  conclusion : Term

def Rule.tests (r : Rule) : List Term :=
  (r.conclusion :: r.premises).flatMap stateTests

/-- Model-wise truth preservation on all complete finite transition models.
    This is weaker than demanding soundness on every standard CTL* model,
    but stronger than mere theorem-admissibility. It includes all valid
    fixed axiom schemata (empty premises) and the ordinary Hilbert rules. -/
def Rule.fullSound (r : Rule) : Prop :=
  ∀ (m : Nat) (V : Nat → Fin m → Prop) (ss ps : Nat → Term),
    (∀ i, (ss i).state = true) → (∀ i, (ps i).pure = true) →
    (∀ a ∈ r.premises, ∀ w, truth (fun _ => True) V (fun _ _ => False) (a.subst ss ps) w) →
    ∀ w, truth (fun _ => True) V (fun _ _ => False) (r.conclusion.subst ss ps) w

def validInBundle (m : Nat) (a : Term) : Prop :=
  ∀ (V : Nat → Fin m → Prop) (w : Path (Fin m)), bundle w →
    truth bundle V (fun _ _ => False) a w

/-- Every sound fixed rule with fewer state-level type tests than the number
    of available states (in bits) preserves validity in the incomplete bundle.
    Path parameters are completely unrestricted ordinary CTL* path formulas. -/
theorem rule_bundleSound (r : Rule) (sound : r.fullSound) (m : Nat)
    (hm : 2^r.tests.length < m) (ss ps : Nat → Term)
    (hs : ∀ i, (ss i).state = true) (_hp : ∀ i, (ps i).pure = true)
    (hpre : ∀ a ∈ r.premises, validInBundle m (a.subst ss ps)) :
    validInBundle m (r.conclusion.subst ss ps) := by
  classical
  intro V w hw
  obtain ⟨s,t,hne,he⟩ := pigeonhole_type bundle (instanceVS V ss) (instanceVP V ps) r.tests hm
  let f := merge s t
  have hgood : ∀ v, bundle (f ∘ v) := omitted_bundle f s (merge_omits hne)
  have ht : ∀ u, typEq bundle (instanceVS V ss) (instanceVP V ps) r.tests u (f u) :=
    merge_same bundle (instanceVS V ss) (instanceVP V ps) r.tests he
  have htrans : ∀ a ∈ r.conclusion :: r.premises, ∀ v,
      truth (fun _ => True) label (fun _ _ => False)
        (a.subst (liftedSS V ss) (liftedPS V f ps)) v ↔
      truth bundle V (fun _ _ => False) (a.subst ss ps) (selectPath bundle f v) := by
    intro a ha v
    apply instance_transfer V ss ps hs f hgood a
    intro u
    apply typEq_restrict bundle (instanceVS V ss) (instanceVP V ps) r.tests a.stateTests _ (ht u)
    intro b hb
    exact List.mem_flatMap.mpr ⟨a,ha,hb⟩
  have hfull := sound m label (liftedSS V ss) (liftedPS V f ps) (liftedSS_state V ss)
    (liftedPS_pure V f ps) (by
      intro a ha v
      apply (htrans a (by simp [ha]) v).2
      exact hpre a ha V _ (selectPath_good bundle f hgood v)) w
  have hresult := (htrans r.conclusion (by simp) w).1 hfull
  simpa [selectPath_fix bundle f hw] using hresult

#print axioms rule_bundleSound


namespace Term

theorem pure_truth {S : Type} (B : Path S → Prop) (V : Nat → S → Prop)
    (vp vq : Nat → Path S → Prop) (a : Term) (ha : a.pure = true) (w : Path S) :
    truth B V vp a w ↔ truth B V vq a w := by
  induction a generalizing w with
  | stateVar i | bot => rfl
  | pathVar i => simp [pure] at ha
  | neg a ih => exact not_congr (ih ha w)
  | conj a b iha ihb =>
    simp only [pure, Bool.and_eq_true] at ha
    simp only [truth, iha ha.1, ihb ha.2]
  | next a ih => exact ih ha (tail w 1)
  | untilF a b iha ihb =>
    simp only [pure, Bool.and_eq_true] at ha
    simp only [truth, iha ha.1, ihb ha.2]
  | ex a ih => simp only [truth, ih ha]

theorem truth_all {S : Type} (B : Path S → Prop) (V : Nat → S → Prop)
    (vp : Nat → Path S → Prop) (a : Term) (w : Path S) :
    truth B V vp (all a) w ↔ ∀ v, B v → v 0 = w 0 → truth B V vp a v := by
  classical
  simp only [all, truth]
  constructor
  · intro h v hv h0
    apply Classical.byContradiction
    intro hn
    exact h ⟨v,hv,h0,hn⟩
  · rintro h ⟨v,hv,h0,hn⟩
    exact hn (h v hv h0)

theorem truth_imp {S : Type} (B : Path S → Prop) (V : Nat → S → Prop)
    (vp : Nat → Path S → Prop) (a b : Term) (w : Path S) :
    truth B V vp (imp a b) w ↔ (truth B V vp a w → truth B V vp b w) := by
  classical
  rw [imp, truth_disj]
  simp only [truth]
  by_cases h : truth B V vp a w <;> simp [h]

theorem truth_andList {S : Type} (B : Path S → Prop) (V : Nat → S → Prop)
    (vp : Nat → Path S → Prop) (l : List Term) (w : Path S) :
    truth B V vp (andList l) w ↔ ∀ a ∈ l, truth B V vp a w := by
  induction l with
  | nil => simp [andList, top, truth]
  | cons a l ih =>
    simp only [andList, truth, ih]
    constructor
    · rintro ⟨ha,hl⟩ b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact hl b hb
    · intro h
      exact ⟨h a (by simp), fun b hb => h b (by simp [hb])⟩

end Term

theorem bundle_us (m : Nat) (a : Term) (ha : a.pure = true)
    (h : validInBundle m a) (ss : Nat → Term) (hs : ∀ i, (ss i).state = true) :
    validInBundle m (a.subst ss (fun _ => .bot)) := by
  intro V w hw
  apply (truth_subst bundle V ss _ hs a w).2
  apply (pure_truth bundle _ _ _ a ha w).1
  exact h (instanceVS V ss) w hw

/-- A finite collection of fixed typed rule templates, plus the usual
    theorem-level state substitution rule. A rule with no premises is an
    axiom schema. All proof trees have finite rule instances. -/
inductive Derivable (rs : List Rule) : Term → Prop where
  | infer (r : Rule) (hr : r ∈ rs) (ss ps : Nat → Term)
      (hs : ∀ i, (ss i).state = true) (hp : ∀ i, (ps i).pure = true)
      (hpre : ∀ a ∈ r.premises, Derivable rs (a.subst ss ps)) :
      Derivable rs (r.conclusion.subst ss ps)
  | us (a : Term) (ha : a.pure = true) (ss : Nat → Term)
      (hs : ∀ i, (ss i).state = true) (h : Derivable rs a) :
      Derivable rs (a.subst ss (fun _ => .bot))

theorem derivable_bundle (rs : List Rule) (m : Nat)
    (hsound : ∀ r ∈ rs, r.fullSound) (hm : ∀ r ∈ rs, 2^r.tests.length < m)
    (a : Term) (h : Derivable rs a) : validInBundle m a := by
  induction h with
  | infer r hr ss ps hs hp hpre ih =>
    exact rule_bundleSound r (hsound r hr) m (hm r hr) ss ps hs hp ih
  | us a ha ss hs h ih => exact bundle_us m a ha ih ss hs

/-- The separating formula: if all reachable states allow a next step to
    each of the m labels, there is a path visiting each label infinitely. -/
def stepAll (m : Nat) : Term :=
  andList ((List.finRange m).map fun s => .ex (.next (.stateVar s.val)))

def recurAll (m : Nat) : Term :=
  andList ((List.finRange m).map fun s => eventually (.stateVar s.val))

def sep (m : Nat) : Term :=
  imp (all (always (stepAll m))) (.ex (always (recurAll m)))

def jump {m : Nat} (s t : Fin m) : Path (Fin m) := fun i => if i=0 then s else t

theorem jump_bundle {m : Nat} (hm : 2 ≤ m) (s t : Fin m) :
    bundle (jump s t) := by
  let z : Fin m := ⟨0, by omega⟩
  let o : Fin m := ⟨1, by omega⟩
  have hzo : z ≠ o := by intro he; have hv := congrArg Fin.val he; simp [z,o] at hv
  by_cases h : t = z
  · exact ⟨o, 1, fun i hi => by simp [jump, show i ≠ 0 by omega,h,hzo]⟩
  · exact ⟨z, 1, fun i hi => by simp [jump, show i ≠ 0 by omega,h]⟩

theorem stepAll_bundle {m : Nat} (hm : 2 ≤ m) (w : Path (Fin m)) :
    truth bundle label (fun _ _ => False) (stepAll m) w := by
  apply (truth_andList _ _ _ _ _).2
  intro a ha
  rcases List.mem_map.mp ha with ⟨s,_,rfl⟩
  exact ⟨jump (w 0) s, jump_bundle hm _ _, by simp [jump], by simp [truth,tail,jump,label]⟩

theorem sep_false {m : Nat} (hm : 2 ≤ m) (w : Path (Fin m)) :
    ¬ truth bundle label (fun _ _ => False) (sep m) w := by
  intro h
  have hante : truth bundle label (fun _ _ => False) (all (always (stepAll m))) w :=
    (truth_all _ _ _ _ _).2 (fun v _ _ => (truth_always _ _ _ _ _).2
      (fun j => stepAll_bundle hm (tail v j)))
  obtain ⟨v,hv,_,hrec⟩ := (truth_imp _ _ _ _ _ _).1 h hante
  obtain ⟨s,N,hN⟩ := hv
  have hall := (truth_always _ _ _ _ _).1 hrec N
  have hs := (truth_andList _ _ _ _ _).1 hall (eventually (.stateVar s.val))
    (List.mem_map.mpr ⟨s, by simp, rfl⟩)
  obtain ⟨i,hi⟩ := (truth_eventually _ _ _ _ _).1 hs
  have he : s.val = (v (N+i)).val := by simpa [truth,label,tail] using hi
  exact hN (N+i) (by omega) (Fin.eq_of_val_eq he.symm)

theorem sep_not_bundle {m : Nat} (hm : 2 ≤ m) : ¬ validInBundle m (sep m) := by
  intro h
  let z : Fin m := ⟨0, by omega⟩
  exact sep_false hm (jump z z) (h label _ (jump_bundle hm z z))

def bound : List Rule → Nat
  | [] => 0
  | r :: rs => max r.tests.length (bound rs)

theorem le_bound (rs : List Rule) (r : Rule) (hr : r ∈ rs) :
    r.tests.length ≤ bound rs := by
  induction rs with
  | nil => simp at hr
  | cons q rs ih =>
    rcases List.mem_cons.mp hr with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem pow_mono (a b : Nat) (h : a ≤ b) : 2^a ≤ 2^b := by
  exact Nat.pow_le_pow_right (by decide) h

/-- Finite rule systems satisfying the indicated soundness assumption miss
    a particular explicit recurrence formula. No complexity restriction is
    placed on any of their substituted state or path formulas. -/
theorem finite_system_misses (rs : List Rule)
    (hsound : ∀ r ∈ rs, r.fullSound) :
    ¬ Derivable rs (sep (2^(bound rs)+1)) := by
  intro hd
  let m := 2^(bound rs)+1
  have hm : 2 ≤ m := by
    have hp : 0 < 2^(bound rs) := Nat.pow_pos (by decide)
    omega
  have hv := derivable_bundle rs m hsound (by
    intro r hr
    have h := pow_mono _ _ (le_bound rs r hr)
    dsimp [m]
    omega) _ hd
  exact sep_not_bundle hm hv

#print axioms finite_system_misses


/-! Standard Kripke semantics and validity of the separating formula. -/

def legal {S : Type} (R : S → S → Prop) (w : Path S) : Prop :=
  ∀ i, R (w i) (w (i+1))

def splice {S : Type} (u : Path S) (n : Nat) (v : Path S) : Path S :=
  fun i => if i < n then u i else v (i-n)

theorem splice_legal {S : Type} (R : S → S → Prop) (u v : Path S) (n : Nat)
    (hu : legal R u) (hv : legal R v) (he : u n = v 0) :
    legal R (splice u n v) := by
  intro j
  by_cases h : j+1 < n
  · have h0 : j < n := by omega
    simpa [splice,h,h0] using hu j
  · by_cases h0 : j < n
    · have eq : j+1 = n := by omega
      have hz : j+1-n = 0 := by omega
      simp only [splice, ite_eq_left h0, ite_eq_right h, hz]
      rw [← he, ← eq]
      exact hu j
    · have eq : j+1-n = j-n+1 := by omega
      simpa [splice,h,h0,eq] using hv (j-n)

theorem splice_start {S : Type} (u v : Path S) (n : Nat) (he : u n = v 0) :
    splice u n v 0 = u 0 := by
  cases n with
  | zero => simpa [splice] using he.symm
  | succ n => simp [splice]

theorem splice_next {S : Type} (u v : Path S) (n : Nat) :
    splice u n v (n+1) = v 1 := by
  simp [splice, show ¬ n+1 < n by omega, show n+1-n=1 by omega]

def Reach {S : Type} (R : S → S → Prop) (s t : S) : Prop :=
  ∃ u : Path S, legal R u ∧ u 0 = s ∧ ∃ n, u n = t

def StandardValid (a : Term) : Prop :=
  ∀ (S : Type) (R : S → S → Prop), (∀ s, ∃ t, R s t) →
    ∀ (V : Nat → S → Prop) (w : Path S), legal R w →
      truth (legal R) V (fun _ _ => False) a w

theorem sep_valid (m : Nat) (hm : 0 < m) : StandardValid (sep m) := by
  classical
  intro S R _serial V w hw
  apply (truth_imp _ _ _ _ _ _).2
  intro hante
  let root := w 0
  have hs0 : Reach R root root := ⟨w,hw,rfl,0,rfl⟩
  let start : { s : S // Reach R root s } := ⟨root,hs0⟩
  have chooseStep (s : { s : S // Reach R root s }) (i : Fin m) :
      ∃ t : { s : S // Reach R root s }, R s.val t.val ∧ V i.val t.val := by
    rcases s.property with ⟨u,hu,hu0,n,hus⟩
    have hall := (truth_all _ _ _ _ _).1 hante u hu hu0
    have hstep := (truth_always _ _ _ _ _).1 hall n
    have hex := (truth_andList _ _ _ _ _).1 hstep (.ex (.next (.stateVar i.val)))
      (List.mem_map.mpr ⟨i,by simp,rfl⟩)
    rcases hex with ⟨v,hv,hv0,hvi⟩
    have he : u n = v 0 := by
      simpa [tail] using hv0.symm
    have hreach : Reach R root (v 1) :=
      ⟨splice u n v, splice_legal R u v n hu hv he,
        (splice_start u v n he).trans hu0, n+1, splice_next u v n⟩
    refine ⟨⟨v 1,hreach⟩,?_,?_⟩
    · have h := hv 0
      simpa [← he, hus] using h
    · simpa [truth,tail] using hvi
  let next (s : {s : S // Reach R root s}) (i : Fin m) := Classical.choose (chooseStep s i)
  let seq : Nat → {s : S // Reach R root s} :=
    Nat.rec start (fun n s => next s ⟨n % m, Nat.mod_lt _ hm⟩)
  let v : Path S := fun n => (seq n).val
  have hv : legal R v := by
    intro n
    exact (Classical.choose_spec (chooseStep (seq n) ⟨n % m,Nat.mod_lt _ hm⟩)).1
  have hv0 : v 0 = w 0 := rfl
  refine ⟨v,hv,hv0,?_⟩
  apply (truth_always _ _ _ _ _).2
  intro n
  apply (truth_andList _ _ _ _ _).2
  intro a ha
  rcases List.mem_map.mp ha with ⟨i,_,rfl⟩
  apply (truth_eventually _ _ _ _ _).2
  let k := n*m + i.val
  have hn : n ≤ k+1 := by
    have h := Nat.le_mul_of_pos_right n hm
    dsimp [k]; omega
  refine ⟨k+1-n,?_⟩
  have hlabel : V ((k%m)) (v (k+1)) :=
    (Classical.choose_spec (chooseStep (seq k) ⟨k%m,Nat.mod_lt _ hm⟩)).2
  have hmod : k%m = i.val := by
    dsimp [k]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  rw [hmod] at hlabel
  have eq : n+(k+1-n)=k+1 := by omega
  simpa [truth,tail,eq] using hlabel

theorem pure_andList (l : List Term) (h : ∀ a ∈ l, a.pure = true) :
    (andList l).pure = true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [andList, Term.pure, Bool.and_eq_true]
    exact ⟨h a (by simp), ih (fun b hb => h b (by simp [hb]))⟩

theorem sep_pure (m : Nat) : (sep m).pure = true := by
  have hstep : (stepAll m).pure = true := pure_andList _ (by
    intro a ha
    rcases List.mem_map.mp ha with ⟨s,_,rfl⟩
    rfl)
  have hrec : (recurAll m).pure = true := pure_andList _ (by
    intro a ha
    rcases List.mem_map.mp ha with ⟨s,_,rfl⟩
    rfl)
  simp [sep,imp,pure_disj,Term.pure,all,always,eventually,top,hstep,hrec]

/-- Non-finite orthodox axiomatizability in the original CTL* language.
    Soundness of every rule is only required on complete finite transition
    structures, under a fixed valuation. In particular, finite valid axiom
    schemata together with modus ponens, temporal/path necessitation, and
    uniform state substitution are covered. -/
theorem nonfinite_orthodox (rs : List Rule) (hsound : ∀ r ∈ rs, r.fullSound) :
    ∃ a : Term, a.pure = true ∧ StandardValid a ∧ ¬ Derivable rs a := by
  let m := 2^(bound rs)+1
  have hm : 0 < m := Nat.succ_pos _
  exact ⟨sep m, sep_pure m, sep_valid m hm, finite_system_misses rs hsound⟩

#print axioms sep_valid
#print axioms nonfinite_orthodox


/-! Explicit specialization to the traditional orthodox Hilbert calculus. -/

def ValidSchema (a : Term) : Prop :=
  ∀ (ss ps : Nat → Term), (∀ i, (ss i).state = true) →
    (∀ i, (ps i).pure = true) → StandardValid (a.subst ss ps)

def axiomRule (a : Term) : Rule := ⟨[],a⟩

theorem axiomRule_sound (a : Term) (h : ValidSchema a) :
    (axiomRule a).fullSound := by
  intro m V ss ps hs hp _hpre w
  let R : Fin m → Fin m → Prop := fun _ _ => True
  have hserial : ∀ s, ∃ t, R s t := fun s => ⟨s,trivial⟩
  have hlegal : legal R w := fun _ => trivial
  have he : legal R = (fun _ => True) := by
    funext v
    apply propext
    exact ⟨fun _ => trivial, fun _ _ => trivial⟩
  have hv := h ss ps hs hp (Fin m) R hserial V w hlegal
  rw [he] at hv
  exact hv

def mpRule : Rule :=
  ⟨[.pathVar 0, imp (.pathVar 0) (.pathVar 1)], .pathVar 1⟩

def necARule : Rule := ⟨[.pathVar 0], all (.pathVar 0)⟩
def necGRule : Rule := ⟨[.pathVar 0], always (.pathVar 0)⟩
def necXRule : Rule := ⟨[.pathVar 0], .next (.pathVar 0)⟩

theorem mpRule_sound : mpRule.fullSound := by
  intro m V ss ps hs hp hpre w
  have h0 := hpre (.pathVar 0) (by simp [mpRule]) w
  have h1 := hpre (imp (.pathVar 0) (.pathVar 1)) (by simp [mpRule]) w
  exact (truth_imp _ _ _ (ps 0) (ps 1) w).1 h1 h0

theorem necARule_sound : necARule.fullSound := by
  intro m V ss ps hs hp hpre w
  exact (truth_all _ _ _ (ps 0) w).2
    (fun v _ _ => hpre (.pathVar 0) (by simp [necARule]) v)

theorem necGRule_sound : necGRule.fullSound := by
  intro m V ss ps hs hp hpre w
  exact (truth_always _ _ _ (ps 0) w).2
    (fun i => hpre (.pathVar 0) (by simp [necGRule]) (tail w i))

theorem necXRule_sound : necXRule.fullSound := by
  intro m V ss ps hs hp hpre w
  exact hpre (.pathVar 0) (by simp [necXRule]) (tail w 1)

def orthodoxRules : List Rule := [mpRule, necARule, necGRule, necXRule]

theorem orthodoxRules_sound (r : Rule) (hr : r ∈ orthodoxRules) : r.fullSound := by
  simp only [orthodoxRules,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact mpRule_sound
  · exact necARule_sound
  · exact necGRule_sound
  · exact necXRule_sound

/-- The ordinary finite orthodox Hilbert axiomatization problem. In addition
    to all instances of finitely many fixed two-sorted axiom templates, the
    calculus is given MP, A/G/X necessitation, and theorem-level state US.
    Even this augmented calculus is incomplete. -/
theorem no_finite_axiom_basis (axs : List Term)
    (h : ∀ a ∈ axs, ValidSchema a) :
    ∃ a : Term, a.pure = true ∧ StandardValid a ∧
      ¬ Derivable (axs.map axiomRule ++ orthodoxRules) a := by
  apply nonfinite_orthodox
  intro r hr
  rcases List.mem_append.mp hr with ha | ho
  · rcases List.mem_map.mp ha with ⟨a,hm,rfl⟩
    exact axiomRule_sound a (h a hm)
  · exact orthodoxRules_sound r ho

#print axioms no_finite_axiom_basis

end CTLstarCompression
