import Std

/-! CTL* syntax, path compression, and an explicit separating formula. -/

namespace ATLstarNonfinite.CTL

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

structure Rule where
  premises : List Term
  conclusion : Term

def Rule.tests (r : Rule) : List Term :=
  (r.conclusion :: r.premises).flatMap stateTests

def validInBundle (m : Nat) (a : Term) : Prop :=
  ∀ (V : Nat → Fin m → Prop) (w : Path (Fin m)), bundle w →
    truth bundle V (fun _ _ => False) a w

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

end ATLstarNonfinite.CTL
