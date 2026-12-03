import CTLstarCompression

namespace CTLstarAdmissible
open CTLstarCompression CTLstarCompression.Term

abbrev Core (m : Nat) := Fin m

/-- A complete m-colour core with no edges going out. The outer region and
    entrances into the core are arbitrary. A path is retained iff some
    core colour occurs only finitely often. -/
structure Hybrid (m : Nat) where
  Outer : Type
  outerR : Outer → Outer → Prop
  enterR : Outer → Core m → Prop
  serial : ∀ s, (∃ t, outerR s t) ∨ ∃ i, enterR s i
  val : Nat → Sum Outer (Core m) → Prop

namespace Hybrid

variable {m : Nat} (H : Hybrid m)
abbrev State := Sum H.Outer (Core m)

def rel : H.State → H.State → Prop
  | .inl s, .inl t => H.outerR s t
  | .inl s, .inr i => H.enterR s i
  | .inr _, .inl _ => False
  | .inr _, .inr _ => True

def misses (w : Path H.State) : Prop :=
  ∃ j : Core m, ∃ N : Nat, ∀ i, N ≤ i → w i ≠ .inr j

def paths (w : Path H.State) : Prop := legal H.rel w ∧ H.misses w

theorem legal_tail {S : Type} (R : S → S → Prop) (w : Path S) (h : legal R w) (n : Nat) :
    legal R (tail w n) := by
  intro i
  simpa [tail, Nat.add_assoc] using h (n+i)

theorem omit_shift (w : Path H.State) (n : Nat) : H.misses (tail w n) ↔ H.misses w := by
  constructor
  · rintro ⟨j,N,h⟩
    refine ⟨j,n+N,fun i hi => ?_⟩
    have eq : n+(i-n)=i := by omega
    simpa only [tail,eq] using h (i-n) (by omega)
  · rintro ⟨j,N,h⟩
    exact ⟨j,N,fun i hi => h (n+i) (by omega)⟩

theorem paths_tail (w : Path H.State) (h : H.paths w) (n : Nat) : H.paths (tail w n) :=
  ⟨legal_tail H.rel w h.1 n,(H.omit_shift w n).2 h.2⟩

theorem core_closed (w : Path H.State) (h : legal H.rel w) {n : Nat}
    (hn : ∃ i : Core m, w n = .inr i) : ∀ k, n ≤ k → ∃ i : Core m, w k = .inr i := by
  have step (k : Nat) (hk : ∃ i : Core m, w k = .inr i) :
      ∃ i : Core m, w (k+1) = .inr i := by
    obtain ⟨i,hi⟩ := hk
    have he := h k
    rw [hi] at he
    cases ht : w (k+1) with
    | inl s => simp [ht,rel] at he
    | inr t => exact ⟨t,rfl⟩
  intro k hk
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simpa using hn
  | succ d ih => simpa [Nat.add_assoc] using step (n+d) (ih (by omega))

def coreVal (p : Nat) (i : Core m) : Prop := H.val p (.inr i)

def corePath (w : Path (Core m)) : Path H.State := fun n => .inr (w n)

theorem corePath_paths (w : Path (Core m)) (h : bundle w) : H.paths (H.corePath w) := by
  refine ⟨fun _ => trivial,?_⟩
  obtain ⟨i,N,hn⟩ := h
  exact ⟨i,N,fun j hj he => hn j hj (Sum.inr.inj he)⟩

theorem corePath_lift (v : Path H.State) (hv : H.paths v) (i : Core m)
    (h0 : v 0 = .inr i) : ∃ w : Path (Core m), bundle w ∧ w 0 = i ∧ H.corePath w = v := by
  classical
  have hcore := H.core_closed v hv.1 (n:=0) ⟨i,h0⟩
  let w : Path (Core m) := fun n => Classical.choose (hcore n (Nat.zero_le n))
  have he : H.corePath w = v := by
    funext n
    exact (Classical.choose_spec (hcore n (Nat.zero_le n))).symm
  have h0' : w 0 = i := by
    have hh : (Sum.inr (w 0) : H.State) = .inr i := (congrFun he 0).trans h0; exact Sum.inr.inj hh
  obtain ⟨j,N,hn⟩ := hv.2
  refine ⟨w,⟨j,N,fun n hn' eq => ?_⟩,h0',he⟩
  apply hn n hn'
  rw [← he]
  simp [corePath,eq]

end Hybrid

/-- A general path projection preserving CTL* truth. All paths from a
    projected state must lift from the given source state. -/
theorem projection_truth {S T : Type} (B : Path S → Prop) (C : Path T → Prop)
    (V : Nat → S → Prop) (W : Nat → T → Prop) (f : S → T)
    (hshift : ∀ w, B w → ∀ i, B (tail w i))
    (hmap : ∀ w, B w → C (f ∘ w))
    (hlift : ∀ s v, C v → v 0 = f s → ∃ w, B w ∧ w 0 = s ∧ f ∘ w = v)
    (hval : ∀ p s, V p s ↔ W p (f s)) (a : Term) :
    ∀ w, B w → (truth B V (fun _ _ => False) a w ↔
      truth C W (fun _ _ => False) a (f ∘ w)) := by
  induction a with
  | stateVar p => intro w _; exact hval p (w 0)
  | pathVar p | bot => intro w _; rfl
  | neg a ih => intro w hw; exact not_congr (ih w hw)
  | conj a b iha ihb => intro w hw; simp only [truth,iha w hw,ihb w hw]
  | next a ih => intro w hw; exact ih (tail w 1) (hshift w hw 1)
  | untilF a b iha ihb =>
    intro w hw
    simp only [truth]
    constructor
    · rintro ⟨i,hi,hall⟩
      exact ⟨i,(ihb _ (hshift w hw i)).1 hi,fun j hj => (iha _ (hshift w hw j)).1 (hall j hj)⟩
    · rintro ⟨i,hi,hall⟩
      exact ⟨i,(ihb _ (hshift w hw i)).2 hi,fun j hj => (iha _ (hshift w hw j)).2 (hall j hj)⟩
  | ex a ih =>
    intro w hw
    constructor
    · rintro ⟨v,hv,h0,ha⟩
      exact ⟨f ∘ v,hmap v hv,congrArg f h0,(ih v hv).1 ha⟩
    · rintro ⟨v,hv,h0,ha⟩
      obtain ⟨u,hu,hu0,he⟩ := hlift (w 0) v hv h0
      exact ⟨u,hu,hu0,(ih u hu).2 (he ▸ ha)⟩

theorem Hybrid.core_truth {m : Nat} (H : Hybrid m) (a : Term)
    (w : Path (Core m)) (hw : bundle w) :
    truth bundle H.coreVal (fun _ _ => False) a w ↔
      truth H.paths H.val (fun _ _ => False) a (H.corePath w) := by
  refine projection_truth bundle H.paths H.coreVal H.val Sum.inr
    (fun v hv i => (bundle_shift v i).2 hv) (fun v hv => H.corePath_paths v hv) ?_ ?_ a w hw
  · intro i v hv h0
    exact H.corePath_lift v hv i h0
  · intro p i; rfl


def HybridValid (m : Nat) (a : Term) : Prop :=
  ∀ (H : Hybrid m) (w : Path H.State), H.paths w →
    truth H.paths H.val (fun _ _ => False) a w

#print axioms Hybrid.core_truth


namespace Hybrid

variable {m : Nat} (H : Hybrid m)

def FullEntry : Prop := ∀ o i j, H.enterR o i → H.enterR o j

/-- Split every entrance into an entrance to a one-step gateway copy.
    The original core is unchanged. All new direct core entrances are full. -/
def split : Hybrid m where
  Outer := Sum H.Outer (Core m)
  outerR
    | .inl o, .inl t => H.outerR o t
    | .inl o, .inr j => H.enterR o j
    | .inr _, _ => False
  enterR o _ := match o with
    | .inl _ => False
    | .inr _ => True
  serial o := by
    cases o with
    | inl o =>
      rcases H.serial o with ⟨t,ht⟩ | ⟨i,hi⟩
      · exact Or.inl ⟨.inl t,ht⟩
      · exact Or.inl ⟨.inr i,hi⟩
    | inr i => exact Or.inr ⟨i,trivial⟩
  val p s := match s with
    | .inl (.inl o) => H.val p (.inl o)
    | .inl (.inr i) | .inr i => H.val p (.inr i)

def eraseGate : H.split.State → H.State
  | .inl (.inl o) => .inl o
  | .inl (.inr i) | .inr i => .inr i

theorem split_fullEntry : H.split.FullEntry := by
  intro o i j h
  cases o <;> exact h

theorem erase_rel (s t : H.split.State) (h : H.split.rel s t) :
    H.rel (H.eraseGate s) (H.eraseGate t) := by
  rcases s with (a|i)
  · rcases a with (o|i)
    · rcases t with (b|j)
      · cases b <;> exact h
      · exact False.elim h
    · rcases t with (b|j)
      · exact False.elim h
      · trivial
  · rcases t with (b|j)
    · exact False.elim h
    · trivial

def ordinary (s : H.split.State) : Prop :=
  ∃ o : H.Outer, s = .inl (.inl o)

theorem gate_then_core (w : Path H.split.State) (h : legal H.split.rel w) (n : Nat)
    (hn : ∃ i : Core m, w n = .inl (.inr i)) :
    ∀ k, n+1 ≤ k → ∃ i : Core m, w k = .inr i := by
  obtain ⟨i,hi⟩ := hn
  have he := h n
  rw [hi] at he
  have hnext : ∃ j : Core m, w (n+1) = .inr j := by
    cases ht : w (n+1) with
    | inl b => simp [ht,rel,split] at he
    | inr j => exact ⟨j,rfl⟩
  exact H.split.core_closed w h hnext

theorem erase_paths (w : Path H.split.State) (hw : H.split.paths w) :
    H.paths (H.eraseGate ∘ w) := by
  classical
  refine ⟨fun i => H.erase_rel _ _ (hw.1 i),?_⟩
  obtain ⟨j,N,hN⟩ := hw.2
  by_cases hgate : ∃ n, ∃ i : Core m, w n = .inl (.inr i)
  · obtain ⟨n,hn⟩ := hgate
    refine ⟨j,max N (n+1),fun k hk he => ?_⟩
    obtain ⟨i,hi⟩ := H.gate_then_core w hw.1 n hn k (by omega)
    have hij : i = j := by
      change H.eraseGate (w k) = Sum.inr j at he
      rw [hi] at he
      exact Sum.inr.inj he
    exact hN k (by omega) (hi.trans (congrArg Sum.inr hij))
  · refine ⟨j,N,fun k hk he => ?_⟩
    change H.eraseGate (w k) = Sum.inr j at he
    cases hs : w k with
    | inl b =>
      cases b with
      | inl o => simp [hs,eraseGate] at he
      | inr i => exact hgate ⟨k,i,hs⟩
    | inr i =>
      rw [hs] at he
      exact hN k hk (hs.trans (congrArg Sum.inr (Sum.inr.inj he)))

/-- Path lifting through the gateway split. At the first visit to the core,
    use its gateway copy; all later visits use the real core. -/
def liftGate (s : H.split.State) (v : Path H.State) (n : Nat) : H.split.State :=
  match n with
  | 0 => s
  | k+1 =>
    match v (k+1) with
    | .inl o => .inl (.inl o)
    | .inr j => match v k with
      | .inl _ => .inl (.inr j)
      | .inr _ => .inr j

theorem liftGate_erase (s : H.split.State) (v : Path H.State) (h0 : v 0 = H.eraseGate s) :
    H.eraseGate ∘ H.liftGate s v = v := by
  funext n
  cases n with
  | zero => exact h0.symm
  | succ k =>
    rcases hv : v (k+1) with (o|j)
    · simp [liftGate,hv,eraseGate]
    · cases hp : v k <;> simp [liftGate,hv,hp,eraseGate]

theorem liftGate_rel (s : H.split.State) (v : Path H.State)
    (hv : legal H.rel v) (h0 : v 0 = H.eraseGate s) :
    legal H.split.rel (H.liftGate s v) := by
  intro n
  cases n with
  | zero =>
    have he := hv 0
    rw [h0] at he
    rcases s with (a|i)
    · rcases a with (o|i)
      · rcases hh : v 1 with (t|j)
        · simpa [liftGate,h0,hh,eraseGate,rel,split] using he
        · simpa [liftGate,h0,hh,eraseGate,rel,split] using he
      · rcases hh : v 1 with (t|j)
        · simp [hh,eraseGate,rel] at he
        · simp [liftGate,h0,hh,eraseGate,rel,split]
    · rcases hh : v 1 with (t|j)
      · simp [hh,eraseGate,rel] at he
      · simp [liftGate,h0,hh,eraseGate,rel,split]
  | succ n =>
    have he := hv (n+1)
    rcases hc : v (n+1) with (o|i)
    · rcases hn : v (n+1+1) with (t|j)
      · simpa [liftGate,hc,hn,rel,split] using he
      · simpa [liftGate,hc,hn,rel,split] using he
    · rcases hn : v (n+1+1) with (t|j)
      · simp [hc,hn,rel] at he
      · cases hp : v n <;> simp [liftGate,hc,hn,hp,rel,split]

theorem split_lift (s : H.split.State) (v : Path H.State)
    (hv : H.paths v) (h0 : v 0 = H.eraseGate s) :
    ∃ w : Path H.split.State, H.split.paths w ∧ w 0 = s ∧ H.eraseGate ∘ w = v := by
  let w := H.liftGate s v
  have he := H.liftGate_erase s v h0
  have hlegal := H.liftGate_rel s v hv.1 h0
  obtain ⟨i,N,hN⟩ := hv.2
  refine ⟨w,⟨hlegal,⟨i,N,fun k hk h => ?_⟩⟩,rfl,he⟩
  have hh := congrFun he k
  change H.eraseGate (w k) = v k at hh
  rw [h] at hh
  exact hN k hk hh.symm

theorem split_truth (a : Term) (w : Path H.split.State) (hw : H.split.paths w) :
    truth H.split.paths H.split.val (fun _ _ => False) a w ↔
    truth H.paths H.val (fun _ _ => False) a (H.eraseGate ∘ w) := by
  refine projection_truth H.split.paths H.paths H.split.val H.val H.eraseGate
    (fun v hv i => H.split.paths_tail v hv i) (H.erase_paths)
    (H.split_lift) ?_ a w hw
  intro p s
  rcases s with (a|i)
  · cases a <;> rfl
  · rfl

theorem split_counterexample (a : Term) (v : Path H.State) (hv : H.paths v)
    (hf : ¬ truth H.paths H.val (fun _ _ => False) a v) :
    ∃ w : Path H.split.State, H.split.paths w ∧
      ¬ truth H.split.paths H.split.val (fun _ _ => False) a w := by
  let s : H.split.State := match v 0 with
    | .inl o => .inl (.inl o)
    | .inr i => .inr i
  have h0 : v 0 = H.eraseGate s := by cases h : v 0 <;> simp [s,h,eraseGate]
  obtain ⟨w,hw,_,he⟩ := H.split_lift s v hv h0
  exact ⟨w,hw,fun h => hf (he ▸ (H.split_truth a w hw).1 h)⟩

end Hybrid

#print axioms Hybrid.split_counterexample


/-! The intermediate encoding uses a colour and a one-step lookahead code.
    Unlike the earlier complete-core argument, it lifts paths even from
    an arbitrary external predecessor that has only one successor. -/

structure Encoding (S : Type) (m : Nat) (R : S → S → Prop) where
  serial : ∀ s, ∃ t, R s t
  good : S → Prop
  colour : S → Core m
  code : S → Core m
  closed : ∀ s t, good s → R s t → good t
  branch : ∀ s, good s → ∀ i j : Core m, ∃ t, R s t ∧ colour t = i ∧ code t = j

namespace Encoding

variable {S : Type} {m : Nat} {R : S → S → Prop} (D : Encoding S m R)
variable (κ : Core m → List Bool)

def model (W : Nat → S → Prop) (C : Nat → Core m → Prop) : Hybrid m where
  Outer := {s : S // ¬ D.good s}
  outerR s t := R s.val t.val
  enterR s j := ∃ t, R s.val t ∧ D.good t ∧ κ (D.colour t) = κ j
  serial s := by
    classical
    obtain ⟨t,ht⟩ := D.serial s.val
    by_cases hg : D.good t
    · exact Or.inr ⟨D.colour t,t,ht,hg,rfl⟩
    · exact Or.inl ⟨⟨t,hg⟩,ht⟩
  val p s := match s with
    | .inl t => W p t.val
    | .inr j => C p j

abbrev State := Sum {s : S // ¬ D.good s} (Core m)

def Related (s : S) : D.State → Prop
  | .inl t => s = t.val
  | .inr j => D.good s ∧ κ (D.colour s) = κ j

def draft (w : Path S) (i : Nat) : Core m :=
  if κ (D.code (w (i+1))) = κ (D.colour (w i))
  then D.code (w (i+1)) else D.colour (w i)

theorem draft_type (w : Path S) (i : Nat) :
    κ (D.draft κ w i) = κ (D.colour (w i)) := by
  unfold draft
  split <;> simp_all

theorem draft_tail (w : Path S) (i j : Nat) :
    D.draft κ (tail w i) j = D.draft κ w (i+j) := by
  simp [draft,tail,Nat.add_assoc]; rfl

def missesDraft (w : Path S) : Prop :=
  ∃ j : Core m, ∃ N : Nat, ∀ i, N ≤ i → ¬ D.good (w i) ∨ D.draft κ w i ≠ j

theorem missesDraft_shift (w : Path S) (n : Nat) :
    D.missesDraft κ (tail w n) ↔ D.missesDraft κ w := by
  constructor
  · rintro ⟨j,N,h⟩
    refine ⟨j,n+N,fun i hi => ?_⟩
    have eq : n+(i-n)=i := by omega
    have he := h (i-n) (by omega)
    rw [draft_tail,eq] at he
    simpa [tail,eq] using he
  · rintro ⟨j,N,h⟩
    refine ⟨j,N,fun i hi => ?_⟩
    rw [draft_tail]
    exact h (n+i) (by omega)

noncomputable def outputColour (f : Core m → Core m) (w : Path S) (i : Nat) : Core m := by
  classical
  exact if D.missesDraft κ w then D.draft κ w i else f (D.draft κ w i)

noncomputable def project (f : Core m → Core m) (w : Path S) : Path D.State := by
  classical
  exact fun i => if h : D.good (w i) then .inr (D.outputColour κ f w i) else .inl ⟨w i,h⟩

theorem output_type (f : Core m → Core m) (hf : ∀ i, κ (f i) = κ i)
    (w : Path S) (i : Nat) :
    κ (D.outputColour κ f w i) = κ (D.colour (w i)) := by
  classical
  unfold outputColour
  split <;> simp_all [draft_type]

theorem project_related (f : Core m → Core m) (hf : ∀ i, κ (f i) = κ i)
    (w : Path S) (i : Nat) :
    D.Related κ (w i) (D.project κ f w i) := by
  classical
  by_cases hg : D.good (w i)
  · simp [project,hg,Related,D.output_type κ f hf w i]
  · simp [project,hg,Related]

theorem project_good (f : Core m → Core m) (w : Path S) (i : Nat) (h : D.good (w i)) :
    D.project κ f w i = .inr (D.outputColour κ f w i) := by
  classical
  simp [project,h]

theorem project_bad (f : Core m → Core m) (w : Path S) (i : Nat) (h : ¬ D.good (w i)) :
    D.project κ f w i = .inl ⟨w i,h⟩ := by
  classical
  simp [project,h]

theorem output_tail (f : Core m → Core m) (w : Path S) (n i : Nat) :
    D.outputColour κ f (tail w n) i = D.outputColour κ f w (n+i) := by
  classical
  unfold outputColour
  rw [D.missesDraft_shift κ w n,D.draft_tail κ w n i]

theorem project_tail (f : Core m → Core m) (w : Path S) (n : Nat) :
    D.project κ f (tail w n) = tail (D.project κ f w) n := by
  classical
  funext i
  have ho := D.output_tail κ f w n i
  by_cases hg : D.good (w (n+i))
  · simp [project,tail,hg,ho]
  · simp [project,tail,hg]

theorem project_paths (W : Nat → S → Prop) (C : Nat → Core m → Prop)
    (f : Core m → Core m) (hf : ∀ i, κ (f i) = κ i)
    (homit : ∃ j, ∀ i, f i ≠ j) (w : Path S) (hw : legal R w) :
    (D.model κ W C).paths (D.project κ f w) := by
  classical
  constructor
  · intro i
    by_cases h : D.good (w i)
    · have h' := D.closed _ _ h (hw i)
      rw [D.project_good κ f w i h,D.project_good κ f w (i+1) h']
      trivial
    · by_cases h' : D.good (w (i+1))
      · rw [D.project_bad κ f w i h,D.project_good κ f w (i+1) h']
        exact ⟨w (i+1),hw i,h',(D.output_type κ f hf w (i+1)).symm⟩
      · rw [D.project_bad κ f w i h,D.project_bad κ f w (i+1) h']
        exact hw i
  · by_cases hD : D.missesDraft κ w
    · have hDcopy := hD
      obtain ⟨j,N,hN⟩ := hDcopy
      refine ⟨j,N,fun i hi he => ?_⟩
      by_cases hg : D.good (w i)
      · rw [D.project_good κ f w i hg] at he
        have hd : D.draft κ w i = j := by
          have h := Sum.inr.inj he
          simpa [outputColour,hD] using h
        exact (hN i hi).elim (fun hn => hn hg) (fun hne => hne hd)
      · rw [D.project_bad κ f w i hg] at he
        cases he
    · obtain ⟨j,hj⟩ := homit
      refine ⟨j,0,fun i _ he => ?_⟩
      by_cases hg : D.good (w i)
      · rw [D.project_good κ f w i hg] at he
        have hd : f (D.draft κ w i) = j := by
          have h := Sum.inr.inj he
          simpa [outputColour,hD] using h
        exact hj _ hd
      · rw [D.project_bad κ f w i hg] at he
        cases he

theorem lift_step (W : Nat → S → Prop) (C : Nat → Core m → Prop)
    (s : S) (a b : D.State) (ha : D.Related κ s a)
    (hab : (D.model κ W C).rel a b) :
    ∃ t, R s t ∧ D.Related κ t b ∧
      (∀ i : Core m, a = .inr i → D.code t = i) := by
  rcases a with (x|i)
  · have he : s = x.val := ha
    subst s
    rcases b with (y|j)
    · exact ⟨y.val,hab,rfl,fun k hk => nomatch hk⟩
    · obtain ⟨t,ht,hg,hκ⟩ := hab
      exact ⟨t,ht,⟨hg,hκ⟩,fun k hk => nomatch hk⟩
  · rcases b with (y|j)
    · exact False.elim hab
    · obtain ⟨t,ht,hc,hd⟩ := D.branch s ha.1 j i
      exact ⟨t,ht,⟨D.closed s t ha.1 ht,by rw [hc]⟩,fun k hk => hd.trans (Sum.inr.inj hk)⟩

/-- Every allowed target path lifts from any source state of its initial
    outer state or core type. The next-state code carries the desired
    current output colour, including across arbitrary ingress edges. -/
theorem project_lift (W : Nat → S → Prop) (C : Nat → Core m → Prop)
    (f : Core m → Core m) (s : S) (v : Path D.State)
    (hv : (D.model κ W C).paths v) (hr : D.Related κ s (v 0)) :
    ∃ w : Path S, legal R w ∧ w 0 = s ∧ D.project κ f w = v := by
  classical
  let next (n : Nat) (u : {x : S // D.Related κ x (v n)}) :=
    Classical.choose (D.lift_step κ W C u.val (v n) (v (n+1)) u.property (hv.1 n))
  have stepSpec (n : Nat) (u : {x : S // D.Related κ x (v n)}) :
      R u.val (next n u) ∧ D.Related κ (next n u) (v (n+1)) ∧
      (∀ i : Core m, v n = .inr i → D.code (next n u) = i) :=
    Classical.choose_spec (D.lift_step κ W C u.val (v n) (v (n+1)) u.property (hv.1 n))
  let seq : (n : Nat) → {x : S // D.Related κ x (v n)} :=
    Nat.rec ⟨s,hr⟩ (fun n u => ⟨next n u,(stepSpec n u).2.1⟩)
  let w : Path S := fun n => (seq n).val
  have hlegal : legal R w := fun n => (stepSpec n (seq n)).1
  have hrel : ∀ n, D.Related κ (w n) (v n) := fun n => (seq n).property
  have hcode : ∀ n j, v n = .inr j → D.code (w (n+1)) = j :=
    fun n j h => (stepSpec n (seq n)).2.2 j h
  have hdraft (n : Nat) (j : Core m) (h : v n = .inr j) : D.draft κ w n = j := by
    have hr' := hrel n
    rw [h] at hr'
    have ht : κ (D.colour (w n)) = κ j := hr'.2
    simp [draft,hcode n j h,ht]
  have hmiss : D.missesDraft κ w := by
    obtain ⟨j,N,hN⟩ := hv.2
    refine ⟨j,N,fun n hn => ?_⟩
    have h := hrel n
    cases he : v n with
    | inl o =>
      rw [he] at h
      exact Or.inl (fun hg => o.property ((show w n = o.val from h) ▸ hg))
    | inr k =>
      exact Or.inr (fun hd => hN n hn (he.trans (congrArg Sum.inr ((hdraft n k he).symm.trans hd))))
  refine ⟨w,hlegal,rfl,?_⟩
  funext n
  have h := hrel n
  cases he : v n with
  | inl o =>
    rw [he] at h
    have hg : ¬ D.good (w n) := fun hh => o.property ((show w n = o.val from h) ▸ hh)
    rw [D.project_bad κ f w n hg]
    exact congrArg Sum.inl (Subtype.ext (show w n = o.val from h))
  | inr j =>
    rw [he] at h
    have hg : D.good (w n) := h.1
    rw [D.project_good κ f w n hg]
    simp [outputColour,hmiss,hdraft n j he]

end Encoding

#print axioms Encoding.project_lift
#print axioms Encoding.project_paths
#print axioms Encoding.project_tail


/-! Definability of the encoding in the original CTL* syntax, uniformly
    over all standard (serial) transition models. -/

noncomputable def selectTerms {m : Nat} (a : Core m → Term) (P : Core m → Prop) : Term := by
  classical
  exact orList ((List.finRange m).map fun i => if P i then a i else .bot)

theorem selectTerms_truth {S : Type} {m : Nat} (B : Path S → Prop) (V : Nat → S → Prop)
    (a : Core m → Term) (P : Core m → Prop) (w : Path S) :
    truth B V (fun _ _ => False) (selectTerms a P) w ↔
      ∃ i, P i ∧ truth B V (fun _ _ => False) (a i) w := by
  classical
  rw [selectTerms,truth_orList]
  constructor
  · rintro ⟨t,ht,hv⟩
    rcases List.mem_map.mp ht with ⟨i,_,rfl⟩
    by_cases h : P i
    · exact ⟨i,h,by simpa [h] using hv⟩
    · simp [h,truth] at hv
  · rintro ⟨i,h,hv⟩
    exact ⟨a i,List.mem_map.mpr ⟨i,by simp,by simp [h]⟩,hv⟩

theorem selectTerms_pure {m : Nat} (a : Core m → Term) (P : Core m → Prop)
    (h : ∀ i, (a i).pure = true) : (selectTerms a P).pure = true := by
  classical
  apply pure_orList
  intro b hb
  rcases List.mem_map.mp hb with ⟨i,_,rfl⟩
  by_cases hh : P i <;> simp [hh,h,Term.pure]

theorem selectTerms_state {m : Nat} (a : Core m → Term) (P : Core m → Prop)
    (h : ∀ i, (a i).state = true) : (selectTerms a P).state = true := by
  classical
  apply state_orList
  intro b hb
  rcases List.mem_map.mp hb with ⟨i,_,rfl⟩
  by_cases hh : P i <;> simp [hh,h,state]

def ExactLabel {S : Type} {m : Nat} (V : Nat → S → Prop)
    (base : Nat) (i : Core m) (s : S) : Prop :=
  ∀ j : Core m, V (base+j.val) s ↔ j=i

def exactFormula {m : Nat} (base : Nat) (i : Core m) : Term :=
  andList ((List.finRange m).map fun j =>
    if j=i then .stateVar (base+j.val) else .neg (.stateVar (base+j.val)))

theorem exactFormula_truth {S : Type} {m : Nat} (B : Path S → Prop)
    (V : Nat → S → Prop) (base : Nat) (i : Core m) (w : Path S) :
    truth B V (fun _ _ => False) (exactFormula base i) w ↔ ExactLabel V base i (w 0) := by
  classical
  rw [exactFormula,truth_andList]
  constructor
  · intro h j
    have hh := h _ (List.mem_map.mpr ⟨j,by simp,rfl⟩)
    by_cases he : j=i
    · simpa [he,truth] using hh
    · simpa [he,truth] using hh
  · intro h a ha
    rcases List.mem_map.mp ha with ⟨j,_,rfl⟩
    by_cases he : j=i
    · simpa [he,truth] using (h j).2 he
    · simp only [he]
      exact fun hh => he ((h j).1 hh)

theorem exactFormula_state {m : Nat} (base : Nat) (i : Core m) :
    (exactFormula base i).state=true := by
  unfold exactFormula
  generalize List.finRange m = l
  induction l with
  | nil => rfl
  | cons j l ih =>
    change (Term.andList ((j::l).map _)).state = true
    simp only [List.map_cons,andList,state,Bool.and_eq_true]
    exact ⟨by split <;> rfl,ih⟩

theorem uniqueLabel {S : Type} {m : Nat} (V : Nat → S → Prop)
    (base : Nat) (s : S) (i j : Core m)
    (hi : ExactLabel V base i s) (hj : ExactLabel V base j s) : i=j :=
  (hj i).1 ((hi i).2 rfl)

def colourFormula {m : Nat} (i : Core m) := exactFormula 1 i
def codeFormula {m : Nat} (j : Core m) := exactFormula (m+1) j

def branchFormula (m : Nat) : Term :=
  andList ((List.finRange m).flatMap fun i =>
    (List.finRange m).map fun j => .ex (.next (.conj (colourFormula i) (codeFormula j))))

noncomputable def localFormula (m : Nat) : Term :=
  .conj (.stateVar 0)
    (.conj (selectTerms (fun i : Core m => colourFormula i) (fun _ => True))
      (.conj (selectTerms (fun j : Core m => codeFormula j) (fun _ => True)) (branchFormula m)))

noncomputable def goodFormula (m : Nat) : Term := all (always (localFormula m))

theorem state_andList (l : List Term) (h : ∀ a ∈ l, a.state = true) :
    (andList l).state=true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [andList,state,Bool.and_eq_true]
    exact ⟨h a (by simp),ih (fun b hb => h b (by simp [hb]))⟩

theorem localFormula_state (m : Nat) : (localFormula m).state=true := by
  have hb : (branchFormula m).state=true := by
    apply state_andList
    intro a ha
    rcases List.mem_flatMap.mp ha with ⟨i,_,hh⟩
    rcases List.mem_map.mp hh with ⟨j,_,rfl⟩
    change ((colourFormula i).pure && (codeFormula j).pure)=true
    simp only [Bool.and_eq_true]
    exact ⟨state_pure _ (exactFormula_state _ _),state_pure _ (exactFormula_state _ _)⟩
  simp only [localFormula,state,Bool.and_eq_true]
  exact ⟨trivial,selectTerms_state _ _ (fun i => exactFormula_state _ i),
    selectTerms_state _ _ (fun j => exactFormula_state _ j),hb⟩

theorem goodFormula_state (m : Nat) : (goodFormula m).state=true := by
  simp [goodFormula,all,always,eventually,top,state,Term.pure,state_pure _ (localFormula_state m)]

noncomputable def Good {S : Type} (m : Nat) (R : S → S → Prop) (V : Nat → S → Prop)
    (s : S) : Prop :=
  truth (legal R) V (fun _ _ => False) (goodFormula m) (constPath s)

theorem good_truth {S : Type} (m : Nat) (R : S → S → Prop) (V : Nat → S → Prop)
    (w : Path S) :
    truth (legal R) V (fun _ _ => False) (goodFormula m) w ↔ Good m R V (w 0) :=
  state_invariant _ _ _ _ (goodFormula_state m) w (constPath (w 0)) rfl

theorem path_exists {S : Type} (R : S → S → Prop) (serial : ∀ s, ∃ t, R s t) (s : S) :
    ∃ w : Path S, legal R w ∧ w 0=s := by
  classical
  let step := fun x => Classical.choose (serial x)
  let w : Path S := Nat.rec s (fun _ x => step x)
  exact ⟨w,fun n => Classical.choose_spec (serial (w n)),rfl⟩

theorem good_local {S : Type} (m : Nat) (R : S → S → Prop) (V : Nat → S → Prop)
    (serial : ∀ s, ∃ t, R s t) (s : S) (hg : Good m R V s) :
    truth (legal R) V (fun _ _ => False) (localFormula m) (constPath s) := by
  obtain ⟨w,hw,h0⟩ := path_exists R serial s
  have h := (truth_all _ _ _ _ _).1 hg w hw h0
  have h' := (truth_always _ _ _ _ _).1 h 0
  exact (state_invariant _ _ _ _ (localFormula_state m) (tail w 0) (constPath s)
    (by simp [tail,h0,constPath])).1 h'

theorem good_closed {S : Type} (m : Nat) (R : S → S → Prop) (V : Nat → S → Prop)
    (s t : S) (hg : Good m R V s) (hR : R s t) : Good m R V t := by
  apply (truth_all _ _ _ _ _).2
  intro v hv hv0
  let w : Path S := fun i => match i with
    | 0 => s
    | j+1 => v j
  have hw : legal R w := by
    intro i; cases i with
    | zero => simpa [w,hv0,constPath] using hR
    | succ i => exact hv i
  have h := (truth_all _ _ _ _ _).1 hg w hw rfl
  apply (truth_always _ _ _ _ _).2
  intro i
  have he : tail w (i+1) = tail v i := by
    funext j
    have heq : i+1+j = i+j+1 := by omega
    simp only [tail,heq,w]
  rw [← he]
  exact (truth_always _ _ _ _ _).1 h (i+1)

theorem good_labels {S : Type} {m : Nat} (R : S → S → Prop) (V : Nat → S → Prop)
    (serial : ∀ s, ∃ t, R s t) (s : S) (hg : Good m R V s) :
    (∃ i : Core m, ExactLabel V 1 i s) ∧ (∃ j : Core m, ExactLabel V (m+1) j s) := by
  have h := good_local m R V serial s hg
  have hc := (show _ ∧ _ ∧ _ ∧ _ from h).2.1
  have hd := (show _ ∧ _ ∧ _ ∧ _ from h).2.2.1
  constructor
  · obtain ⟨i,_,hi⟩ := (selectTerms_truth _ _ _ _ _).1 hc
    exact ⟨i,(exactFormula_truth _ _ _ _ _).1 hi⟩
  · obtain ⟨j,_,hj⟩ := (selectTerms_truth _ _ _ _ _).1 hd
    exact ⟨j,(exactFormula_truth _ _ _ _ _).1 hj⟩

noncomputable def labelOf {S : Type} {m : Nat} (hm : 0<m)
    (V : Nat → S → Prop) (base : Nat) (s : S) : Core m := by
  classical
  exact if h : ∃ i : Core m, ExactLabel V base i s then Classical.choose h else ⟨0,hm⟩

theorem labelOf_spec {S : Type} {m : Nat} (hm : 0<m) (V : Nat → S → Prop)
    (base : Nat) (s : S) (h : ∃ i : Core m, ExactLabel V base i s) :
    ExactLabel V base (labelOf hm V base s) s := by
  classical
  simpa [labelOf,h] using Classical.choose_spec h

theorem labelOf_eq {S : Type} {m : Nat} (hm : 0<m) (V : Nat → S → Prop)
    (base : Nat) (s : S) (i : Core m) (h : ExactLabel V base i s) :
    labelOf hm V base s=i :=
  uniqueLabel V base s _ _ (labelOf_spec hm V base s ⟨i,h⟩) h

noncomputable def makeEncoding {S : Type} {m : Nat} (hm : 0<m)
    (R : S → S → Prop) (V : Nat → S → Prop) (serial : ∀ s, ∃ t, R s t) : Encoding S m R where
  serial := serial
  good := Good m R V
  colour := labelOf hm V 1
  code := labelOf hm V (m+1)
  closed := good_closed m R V
  branch s hg i j := by
    have h := good_local m R V serial s hg
    have hb := (show _ ∧ _ ∧ _ ∧ _ from h).2.2.2
    have hmem : Term.ex (.next (.conj (colourFormula i) (codeFormula j))) ∈
        (List.finRange m).flatMap (fun i => (List.finRange m).map
          (fun j => Term.ex (.next (.conj (colourFormula i) (codeFormula j))))) :=
      List.mem_flatMap.mpr ⟨i,by simp,List.mem_map.mpr ⟨j,by simp,rfl⟩⟩
    obtain ⟨v,hv,hv0,hvc⟩ := (truth_andList _ _ _ _ _).1 hb _ hmem
    have hR : R s (v 1) := by simpa [hv0,constPath] using hv 0
    have hc : ExactLabel V 1 i (v 1) := (exactFormula_truth _ _ _ _ _).1 hvc.1
    have hd : ExactLabel V (m+1) j (v 1) := (exactFormula_truth _ _ _ _ _).1 hvc.2
    exact ⟨v 1,hR,labelOf_eq hm V 1 (v 1) i hc,labelOf_eq hm V (m+1) (v 1) j hd⟩

#print axioms makeEncoding


/-! A uniform ordinary-language interpretation, shared by ALL standard
    models and not just the particular countermodel. -/

structure Codec (m : Nat) where
  large : 2 ≤ m
  kinds : Core m → List Bool
  collapse : Core m → Core m
  same : ∀ i, kinds (collapse i) = kinds i
  omitted : ∃ j, ∀ i, collapse i ≠ j
  coreVal : Nat → Core m → Prop

namespace Codec

variable {m : Nat} (K : Codec m)

noncomputable def draftFormula (κ : Core m → List Bool) (j : Core m) : Term :=
  .conj (goodFormula m)
    (disj (.conj (selectTerms colourFormula (fun i => κ i = κ j)) (.next (codeFormula j)))
      (.conj (colourFormula j) (.next (selectTerms codeFormula (fun i => κ i ≠ κ j)))))

noncomputable def missFormula (κ : Core m → List Bool) : Term :=
  orList ((List.finRange m).map fun j => eventually (always (.neg (draftFormula κ j))))

noncomputable def outputFormula (j : Core m) : Term :=
  disj (.conj (missFormula K.kinds) (draftFormula K.kinds j))
    (.conj (.neg (missFormula K.kinds))
      (selectTerms (draftFormula K.kinds) (fun i => K.collapse i = j)))

theorem draftFormula_pure (κ : Core m → List Bool) (j : Core m) :
    (draftFormula κ j).pure=true := by
  have hcol : ∀ i : Core m, (colourFormula i).pure=true := fun i => state_pure _ (exactFormula_state _ i)
  have hcode : ∀ i : Core m, (codeFormula i).pure=true := fun i => state_pure _ (exactFormula_state _ i)
  simp [draftFormula,Term.pure,pure_disj,state_pure _ (goodFormula_state m),hcol,hcode,
    selectTerms_pure _ _ hcol,selectTerms_pure _ _ hcode]

theorem missFormula_pure (κ : Core m → List Bool) : (missFormula κ).pure=true := by
  apply pure_orList
  intro a ha
  rcases List.mem_map.mp ha with ⟨j,_,rfl⟩
  simp [eventually,always,top,Term.pure,draftFormula_pure]

theorem outputFormula_pure (j : Core m) : (K.outputFormula j).pure=true := by
  simp [outputFormula,pure_disj,Term.pure,missFormula_pure,draftFormula_pure,selectTerms_pure _ _ (draftFormula_pure K.kinds)]

variable {S : Type} (R : S → S → Prop) (V : Nat → S → Prop) (serial : ∀ s, ∃ t, R s t)

noncomputable def enc : Encoding S m R := makeEncoding (by have := K.large; omega) R V serial

noncomputable def hyb : Hybrid m :=
  (K.enc R V serial).model K.kinds (fun p s => V (p+2*m+1) s) K.coreVal

noncomputable def proj (w : Path S) : Path (K.hyb R V serial).State :=
  (K.enc R V serial).project K.kinds K.collapse w

theorem colour_truth (w : Path S) (hg : Good m R V (w 0)) (i : Core m) :
    truth (legal R) V (fun _ _ => False) (colourFormula i) w ↔
      (K.enc R V serial).colour (w 0)=i := by
  rw [colourFormula,exactFormula_truth]
  constructor
  · exact labelOf_eq _ _ _ _ _
  · intro h
    change labelOf _ V 1 (w 0)=i at h
    rw [← h]
    exact labelOf_spec _ _ _ _ (good_labels R V serial (w 0) hg).1

theorem code_truth (w : Path S) (hg : Good m R V (w 0)) (i : Core m) :
    truth (legal R) V (fun _ _ => False) (codeFormula i) w ↔
      (K.enc R V serial).code (w 0)=i := by
  rw [codeFormula,exactFormula_truth]
  constructor
  · exact labelOf_eq _ _ _ _ _
  · intro h
    change labelOf _ V (m+1) (w 0)=i at h
    rw [← h]
    exact labelOf_spec _ _ _ _ (good_labels R V serial (w 0) hg).2

theorem draftFormula_truth (j : Core m) (w : Path S) (hw : legal R w) :
    truth (legal R) V (fun _ _ => False) (draftFormula K.kinds j) w ↔
      Good m R V (w 0) ∧ (K.enc R V serial).draft K.kinds w 0=j := by
  classical
  simp only [draftFormula,truth,truth_disj,good_truth]
  by_cases hg : Good m R V (w 0)
  · have hg' := good_closed m R V (w 0) (w 1) hg (hw 0)
    have hcol : ∀ i : Core m, truth (legal R) V (fun _ _ => False) (colourFormula i) w ↔
        (K.enc R V serial).colour (w 0)=i := K.colour_truth R V serial w hg
    have hcode : ∀ i : Core m, truth (legal R) V (fun _ _ => False) (codeFormula i) (tail w 1) ↔
        (K.enc R V serial).code (w 1)=i := K.code_truth R V serial (tail w 1) (by simpa [tail] using hg')
    simp only [hg,true_and,selectTerms_truth,hcol,hcode]
    let c := (K.enc R V serial).colour (w 0)
    let d := (K.enc R V serial).code (w 1)
    change ((∃ i, K.kinds i = K.kinds j ∧ c=i) ∧ d=j ∨
      c=j ∧ (∃ i, K.kinds i ≠ K.kinds j ∧ d=i)) ↔
      (if K.kinds d=K.kinds c then d else c)=j
    have hc : (∃ i, K.kinds i = K.kinds j ∧ c=i) ↔ K.kinds c=K.kinds j := by
      constructor
      · rintro ⟨i,hi,rfl⟩; exact hi
      · intro h; exact ⟨c,h,rfl⟩
    have hd : (∃ i, K.kinds i ≠ K.kinds j ∧ d=i) ↔ K.kinds d≠K.kinds j := by
      constructor
      · rintro ⟨i,hi,rfl⟩; exact hi
      · intro h; exact ⟨d,h,rfl⟩
    rw [hc,hd]
    by_cases h : K.kinds d=K.kinds c
    · rw [ite_eq_left h]
      constructor
      · rintro (⟨_,he⟩|⟨he,hn⟩)
        · exact he
        · exact False.elim (hn (h.trans (congrArg K.kinds he)))
      · intro he
        exact Or.inl ⟨h.symm.trans (congrArg K.kinds he),he⟩
    · rw [ite_eq_right h]
      constructor
      · rintro (⟨he,hd⟩|⟨he,_⟩)
        · exact False.elim (h ((congrArg K.kinds hd).trans he.symm))
        · exact he
      · intro he
        exact Or.inr ⟨he,fun he' => h (he'.trans (congrArg K.kinds he).symm)⟩
  · simp [hg]

theorem missFormula_truth (w : Path S) (hw : legal R w) :
    truth (legal R) V (fun _ _ => False) (missFormula K.kinds) w ↔
      (K.enc R V serial).missesDraft K.kinds w := by
  classical
  rw [missFormula,truth_orList]
  constructor
  · rintro ⟨a,ha,ht⟩
    rcases List.mem_map.mp ha with ⟨j,_,rfl⟩
    obtain ⟨N,hN⟩ := (truth_eventually _ _ _ _ _).1 ht
    have hN' := (truth_always _ _ _ _ _).1 hN
    refine ⟨j,N,fun i hi => ?_⟩
    have h := hN' (i-N)
    rw [tail_tail,show N+(i-N)=i by omega] at h
    change ¬ truth (legal R) V (fun _ _ => False) (draftFormula K.kinds j) (tail w i) at h
    rw [K.draftFormula_truth R V serial j _ (Hybrid.legal_tail R _ hw i)] at h
    rw [Encoding.draft_tail] at h
    simp only [tail,Nat.add_zero] at h
    exact Classical.not_and_iff_not_or_not.mp h
  · rintro ⟨j,N,hN⟩
    refine ⟨_,List.mem_map.mpr ⟨j,by simp,rfl⟩,(truth_eventually _ _ _ _ _).2 ⟨N,?_⟩⟩
    apply (truth_always _ _ _ _ _).2
    intro i
    rw [tail_tail]
    change ¬ truth (legal R) V (fun _ _ => False) (draftFormula K.kinds j) (tail w (N+i))
    rw [K.draftFormula_truth R V serial j _ (Hybrid.legal_tail R _ hw (N+i)),Encoding.draft_tail]
    simp only [tail,Nat.add_zero]
    rintro ⟨hg,hd⟩
    exact (hN (N+i) (by omega)).elim (fun he => he hg) (fun he => he hd)

theorem outputFormula_truth (w : Path S) (hw : legal R w) (j : Core m) :
    truth (legal R) V (fun _ _ => False) (K.outputFormula j) w ↔
    K.proj R V serial w 0 = .inr j := by
  classical
  simp only [outputFormula,truth_disj,truth,selectTerms_truth,K.missFormula_truth R V serial w hw,
    K.draftFormula_truth R V serial _ w hw]
  let D := K.enc R V serial
  by_cases hg : Good m R V (w 0)
  · have he := D.project_good K.kinds K.collapse w 0 hg
    change K.proj R V serial w 0 = _ at he
    rw [he]
    simp only [hg,true_and]
    change ((D.missesDraft K.kinds w ∧ D.draft K.kinds w 0=j) ∨
      (¬D.missesDraft K.kinds w ∧ ∃ i, K.collapse i=j ∧ D.draft K.kinds w 0=i)) ↔
      (Sum.inr (D.outputColour K.kinds K.collapse w 0) : D.State) = Sum.inr j
    have hs : (Sum.inr (D.outputColour K.kinds K.collapse w 0) : D.State) = Sum.inr j ↔
        D.outputColour K.kinds K.collapse w 0=j := ⟨Sum.inr.inj,congrArg Sum.inr⟩
    rw [hs]
    by_cases hD : D.missesDraft K.kinds w
    · simp [D,hD,Encoding.outputColour]
    · simp [D,hD,Encoding.outputColour]
  · have he := D.project_bad K.kinds K.collapse w 0 hg
    change K.proj R V serial w 0 = _ at he
    rw [he]
    simp [hg]

theorem proj_paths (w : Path S) (hw : legal R w) :
    (K.hyb R V serial).paths (K.proj R V serial w) :=
  (K.enc R V serial).project_paths K.kinds _ _ K.collapse K.same K.omitted w hw

theorem proj_tail (w : Path S) (i : Nat) :
    K.proj R V serial (tail w i) = tail (K.proj R V serial w) i :=
  (K.enc R V serial).project_tail K.kinds K.collapse w i

theorem proj_related (w : Path S) :
    (K.enc R V serial).Related K.kinds (w 0) (K.proj R V serial w 0) :=
  (K.enc R V serial).project_related K.kinds K.collapse K.same w 0

theorem proj_lift (s : S) (v : Path (K.hyb R V serial).State)
    (hv : (K.hyb R V serial).paths v) (hr : (K.enc R V serial).Related K.kinds s (v 0)) :
    ∃ w : Path S, legal R w ∧ w 0=s ∧ K.proj R V serial w=v :=
  (K.enc R V serial).project_lift K.kinds _ _ K.collapse s v hv hr

end Codec

#print axioms Codec.outputFormula_truth


theorem const_bundle {m : Nat} (hm : 2 ≤ m) (i : Core m) : bundle (constPath i) := by
  have he : jump i i = constPath i := by funext n; simp [jump,constPath]
  rw [← he]
  exact jump_bundle hm i i

theorem Hybrid.core_state_eq {m : Nat} (H : Hybrid m) (hm : 2 ≤ m) (a : Term)
    (ha : a.state=true) (w : Path H.State) (j : Core m) (h0 : w 0 = .inr j) :
    truth H.paths H.val (fun _ _ => False) a w ↔
      truth bundle H.coreVal (fun _ _ => False) a (constPath j) := by
  exact (state_invariant _ _ _ _ ha w (H.corePath (constPath j)) h0).trans
    (H.core_truth a (constPath j) (const_bundle hm j)).symm

theorem Hybrid.core_ex_eq {m : Nat} (H : Hybrid m) (hm : 2 ≤ m) (a : Term)
    (w : Path H.State) (j : Core m) (h0 : w 0 = .inr j) :
    truth H.paths H.val (fun _ _ => False) (.ex a) w ↔
      truth bundle H.coreVal (fun _ _ => False) (.ex a) (constPath j) := by
  have he : truth H.paths H.val (fun _ _ => False) (.ex a) w ↔
      truth H.paths H.val (fun _ _ => False) (.ex a) (H.corePath (constPath j)) := by
    simp [truth,h0,Hybrid.corePath,constPath]
  exact he.trans (H.core_truth (.ex a) (constPath j) (const_bundle hm j)).symm

namespace Codec
variable {m : Nat} (K : Codec m)

def coreTruth (a : Term) (i : Core m) : Prop :=
  truth bundle K.coreVal (fun _ _ => False) a (constPath i)

noncomputable def translate (K : Codec m) : Term → Term
  | .stateVar p => disj (.conj (.neg (goodFormula m)) (.stateVar (p+2*m+1)))
      (selectTerms K.outputFormula (K.coreVal p))
  | .pathVar _ | .bot => .bot
  | .neg a => .neg (translate K a)
  | .conj a b => .conj (translate K a) (translate K b)
  | .next a => .next (translate K a)
  | .untilF a b => .untilF (translate K a) (translate K b)
  | .ex a => disj (.conj (.neg (goodFormula m)) (.ex (translate K a)))
      (selectTerms K.outputFormula (K.coreTruth (.ex a)))

noncomputable def translateState (a : Term) : Term :=
  disj (.conj (.neg (goodFormula m)) (all (K.translate a)))
    (.conj (goodFormula m) (selectTerms colourFormula (K.coreTruth a)))

theorem translate_pure (a : Term) : (K.translate a).pure=true := by
  induction a <;> simp [translate,Term.pure,pure_disj,state_pure _ (goodFormula_state m),
    selectTerms_pure _ _ K.outputFormula_pure, *]

theorem translateState_state (a : Term) : (K.translateState a).state=true := by
  have hs : (all (K.translate a)).state=true := by simp [all,state,Term.pure,K.translate_pure]
  have hsel : (selectTerms colourFormula (K.coreTruth a)).state=true := selectTerms_state _ _ (fun i => exactFormula_state _ i)
  simp [translateState,state_disj,state,goodFormula_state,hs,hsel]

variable {S : Type} (R : S → S → Prop) (V : Nat → S → Prop) (serial : ∀ s, ∃ t, R s t)

theorem selectedOutput_truth (P : Core m → Prop) (w : Path S) (hw : legal R w) :
    truth (legal R) V (fun _ _ => False) (selectTerms K.outputFormula P) w ↔
      ∃ j, P j ∧ K.proj R V serial w 0 = .inr j := by
  simp only [selectTerms_truth,K.outputFormula_truth R V serial w hw]

/-- Projections of paths from an unchanged outer state start at the same
    outer state. For a good state all the projected initial colours have
    the original colour type. -/
theorem proj_outer_root (w v : Path S) (h0 : v 0 = w 0)
    (hg : ¬ Good m R V (w 0)) :
    K.proj R V serial v 0 = K.proj R V serial w 0 := by
  let D := K.enc R V serial
  have hg' : ¬ Good m R V (v 0) := by simpa [h0] using hg
  have he := D.project_bad K.kinds K.collapse w 0 hg
  have he' := D.project_bad K.kinds K.collapse v 0 hg'
  change K.proj R V serial w 0 = _ at he
  change K.proj R V serial v 0 = _ at he'
  rw [he',he]
  exact congrArg Sum.inl (Subtype.ext h0)

theorem translate_truth (a : Term) (w : Path S) (hw : legal R w) :
    truth (legal R) V (fun _ _ => False) (K.translate a) w ↔
    truth (K.hyb R V serial).paths (K.hyb R V serial).val (fun _ _ => False)
      a (K.proj R V serial w) := by
  classical
  induction a generalizing w with
  | stateVar p =>
    simp only [translate,truth_disj,truth,good_truth,K.selectedOutput_truth R V serial _ w hw]
    have hr := K.proj_related R V serial w
    cases he : K.proj R V serial w 0 with
    | inl x =>
      rw [he] at hr
      have h0 : w 0 = x.val := hr
      have hg : ¬ Good m R V (w 0) := fun hh => x.property (h0 ▸ hh)
      have hx : ¬ Good m R V x.val := x.property
      simp [h0,hx,hyb,Encoding.model]
    | inr j =>
      rw [he] at hr
      have hg : Good m R V (w 0) := hr.1
      simp [hg,hyb,Encoding.model]
  | pathVar p | bot => rfl
  | neg a ih => exact not_congr (ih w hw)
  | conj a b iha ihb => simp only [translate,truth,iha w hw,ihb w hw]
  | next a ih =>
    simp only [translate,truth]
    rw [← K.proj_tail R V serial w 1]
    exact ih _ (Hybrid.legal_tail R w hw 1)
  | untilF a b iha ihb =>
    simp only [translate,truth]
    constructor
    · rintro ⟨i,hi,hall⟩
      refine ⟨i,?_,fun j hj => ?_⟩
      · rw [← K.proj_tail R V serial w i]
        exact (ihb _ (Hybrid.legal_tail R w hw i)).1 hi
      · rw [← K.proj_tail R V serial w j]
        exact (iha _ (Hybrid.legal_tail R w hw j)).1 (hall j hj)
    · rintro ⟨i,hi,hall⟩
      refine ⟨i,?_,fun j hj => ?_⟩
      · apply (ihb _ (Hybrid.legal_tail R w hw i)).2
        rw [K.proj_tail R V serial w i]; exact hi
      · apply (iha _ (Hybrid.legal_tail R w hw j)).2
        rw [K.proj_tail R V serial w j]; exact hall j hj
  | ex a ih =>
    simp only [translate,truth_disj,K.selectedOutput_truth R V serial _ w hw]
    change ( (¬ Good m R V (w 0) ∧ truth (legal R) V (fun _ _ => False) (.ex (K.translate a)) w) ∨
      ∃ j, K.coreTruth (.ex a) j ∧ K.proj R V serial w 0 = .inr j) ↔ _
    have hr := K.proj_related R V serial w
    cases he : K.proj R V serial w 0 with
    | inl x =>
      rw [he] at hr
      have h0 : w 0=x.val := hr
      have hg : ¬ Good m R V (w 0) := fun hh => x.property (h0 ▸ hh)
      have hleft : (¬ Good m R V (w 0) ∧ truth (legal R) V (fun _ _ => False) (.ex (K.translate a)) w) ∨
          (∃ j, K.coreTruth (.ex a) j ∧ Sum.inl x = Sum.inr j) ↔
          truth (legal R) V (fun _ _ => False) (.ex (K.translate a)) w := by simp [hg]
      rw [hleft]
      constructor
      · rintro ⟨v,hv,hv0,ha⟩
        exact ⟨K.proj R V serial v,K.proj_paths R V serial v hv,
          K.proj_outer_root R V serial w v hv0 hg,(ih v hv).1 ha⟩
      · rintro ⟨v,hv,hv0,ha⟩
        have hrel := K.proj_related R V serial w
        rw [← hv0] at hrel
        obtain ⟨u,hu,hu0,heq⟩ := K.proj_lift R V serial (w 0) v hv hrel
        exact ⟨u,hu,hu0,(ih u hu).2 (heq ▸ ha)⟩
    | inr j =>
      rw [he] at hr
      have hg : Good m R V (w 0) := hr.1
      have hl : ((¬ Good m R V (w 0) ∧ truth (legal R) V (fun _ _ => False) (.ex (K.translate a)) w) ∨
          (∃ i, K.coreTruth (.ex a) i ∧ (Sum.inr j : (K.hyb R V serial).State) = Sum.inr i)) ↔
          K.coreTruth (.ex a) j := by simp [hg]
      rw [hl]
      exact ((K.hyb R V serial).core_ex_eq K.large a (K.proj R V serial w) j he).symm

theorem translateState_truth (a : Term) (ha : a.state=true)
    (htype : ∀ i j, K.kinds i=K.kinds j → (K.coreTruth a i ↔ K.coreTruth a j))
    (w : Path S) (hw : legal R w) :
    truth (legal R) V (fun _ _ => False) (K.translateState a) w ↔
      truth (K.hyb R V serial).paths (K.hyb R V serial).val (fun _ _ => False)
        a (K.proj R V serial w) := by
  classical
  simp only [translateState,truth_disj,truth,good_truth,selectTerms_truth]
  have hr := K.proj_related R V serial w
  cases he : K.proj R V serial w 0 with
  | inl x =>
    rw [he] at hr
    have h0 : w 0=x.val := hr
    have hg : ¬ Good m R V (w 0) := fun hh => x.property (h0 ▸ hh)
    simp only [hg,not_false_eq_true,true_and,false_and,or_false]
    change truth (legal R) V (fun _ _ => False) (all (K.translate a)) w ↔ _
    constructor
    · intro h
      exact (K.translate_truth R V serial a w hw).1 ((truth_all _ _ _ _ _).1 h w hw rfl)
    · intro h
      apply (truth_all _ _ _ _ _).2
      intro v hv hv0
      apply (K.translate_truth R V serial a v hv).2
      exact (state_invariant _ _ _ a ha _ _ (K.proj_outer_root R V serial w v hv0 hg)).2 h
  | inr j =>
    rw [he] at hr
    have hg : Good m R V (w 0) := hr.1
    simp only [hg,not_true_eq_false,false_and,false_or,true_and,K.colour_truth R V serial w hg]
    have hh : (∃ i, K.coreTruth a i ∧ (K.enc R V serial).colour (w 0)=i) ↔
        K.coreTruth a ((K.enc R V serial).colour (w 0)) := by
      constructor
      · rintro ⟨i,hi,heq⟩; exact heq.symm ▸ hi
      · intro h; exact ⟨_,h,rfl⟩
    rw [hh]
    exact (htype _ _ hr.2).trans ((K.hyb R V serial).core_state_eq K.large a ha
      (K.proj R V serial w) j he).symm

end Codec

#print axioms Codec.translate_truth
#print axioms Codec.translateState_truth


namespace Codec

variable {m : Nat} (K : Codec m)

noncomputable def liftSS (ss : Nat → Term) : Nat → Term := fun i => K.translateState (ss i)
noncomputable def liftPS (ps : Nat → Term) : Nat → Term := fun i => K.translate (ps i)

def Respects (ss ps : Nat → Term) (tests : List Term) : Prop :=
  ∀ t ∈ tests, ∀ i j : Core m, K.kinds i=K.kinds j →
    (K.coreTruth (t.subst ss ps) i ↔ K.coreTruth (t.subst ss ps) j)

theorem Respects.subset (ss ps : Nat → Term) (ts us : List Term)
    (h : K.Respects ss ps ts) (hs : ∀ a ∈ us, a ∈ ts) :
    K.Respects ss ps us := fun t ht i j he => h t (hs t ht) i j he

variable {S : Type} (R : S → S → Prop) (V : Nat → S → Prop) (serial : ∀ s, ∃ t, R s t)

/-- The decisive uniform template transfer lemma. The substitutions on
    the left are computed only from the finite core, and not from the
    current standard model. The arbitrary outer region is handled by
    the uniform interpretation. -/
theorem template_transfer (ss ps : Nat → Term) (hs : ∀ i, (ss i).state=true)
    (a : Term) (h : K.Respects ss ps a.stateTests)
    (w : Path S) (hw : legal R w) :
    truth (legal R) V (fun _ _ => False) (a.subst (K.liftSS ss) (K.liftPS ps)) w ↔
      truth (K.hyb R V serial).paths (K.hyb R V serial).val (fun _ _ => False)
        (a.subst ss ps) (K.proj R V serial w) := by
  classical
  induction a generalizing w with
  | stateVar i =>
    exact K.translateState_truth R V serial (ss i) (hs i)
      (h (.stateVar i) (by simp [stateTests])) w hw
  | pathVar i => exact K.translate_truth R V serial (ps i) w hw
  | bot => rfl
  | neg a ih => exact not_congr (ih h w hw)
  | conj a b iha ihb =>
    have ha : K.Respects ss ps a.stateTests := Respects.subset _ _ _ _ _ h (by
      intro c hc; exact List.mem_append_left _ hc)
    have hb : K.Respects ss ps b.stateTests := Respects.subset _ _ _ _ _ h (by
      intro c hc; exact List.mem_append_right _ hc)
    simp only [subst,truth,iha ha w hw,ihb hb w hw]
  | next a ih =>
    simp only [subst,truth]
    rw [← K.proj_tail R V serial w 1]
    exact ih h _ (Hybrid.legal_tail R _ hw 1)
  | untilF a b iha ihb =>
    have ha : K.Respects ss ps a.stateTests := Respects.subset _ _ _ _ _ h (by
      intro c hc; exact List.mem_append_left _ hc)
    have hb : K.Respects ss ps b.stateTests := Respects.subset _ _ _ _ _ h (by
      intro c hc; exact List.mem_append_right _ hc)
    simp only [subst,truth]
    constructor
    · rintro ⟨i,hi,hall⟩
      refine ⟨i,?_,fun j hj => ?_⟩
      · rw [← K.proj_tail R V serial w i]
        exact (ihb hb _ (Hybrid.legal_tail R w hw i)).1 hi
      · rw [← K.proj_tail R V serial w j]
        exact (iha ha _ (Hybrid.legal_tail R w hw j)).1 (hall j hj)
    · rintro ⟨i,hi,hall⟩
      refine ⟨i,?_,fun j hj => ?_⟩
      · apply (ihb hb _ (Hybrid.legal_tail R w hw i)).2
        rw [K.proj_tail R V serial w i]; exact hi
      · apply (iha ha _ (Hybrid.legal_tail R w hw j)).2
        rw [K.proj_tail R V serial w j]; exact hall j hj
  | ex a ih =>
    have ha : K.Respects ss ps a.stateTests := Respects.subset _ _ _ _ _ h (by
      intro c hc; exact List.mem_cons_of_mem _ hc)
    constructor
    · rintro ⟨v,hv,h0,hvarg⟩
      have htarg := (ih ha v hv).1 hvarg
      by_cases hg : Good m R V (w 0)
      · have hgv : Good m R V (v 0) := h0.symm ▸ hg
        let D := K.enc R V serial
        let i := D.outputColour K.kinds K.collapse v 0
        let j := D.outputColour K.kinds K.collapse w 0
        have hi : K.proj R V serial v 0 = .inr i := D.project_good _ _ v 0 hgv
        have hj : K.proj R V serial w 0 = .inr j := D.project_good _ _ w 0 hg
        have hkind : K.kinds i=K.kinds j := by
          change K.kinds (D.outputColour K.kinds K.collapse v 0) =
            K.kinds (D.outputColour K.kinds K.collapse w 0)
          rw [D.output_type _ _ K.same, D.output_type _ _ K.same,h0]
        have hvex : truth (K.hyb R V serial).paths (K.hyb R V serial).val (fun _ _ => False)
            (.ex (a.subst ss ps)) (K.proj R V serial v) :=
          ⟨K.proj R V serial v,K.proj_paths R V serial v hv,rfl,htarg⟩
        have hcore : K.coreTruth (.ex (a.subst ss ps)) i :=
          ((K.hyb R V serial).core_ex_eq K.large _ _ i hi).1 hvex
        have hcore' : K.coreTruth (.ex (a.subst ss ps)) j :=
          (h (.ex a) (by simp [stateTests]) i j hkind).1 hcore
        exact ((K.hyb R V serial).core_ex_eq K.large _ _ j hj).2 hcore'
      · exact ⟨K.proj R V serial v,K.proj_paths R V serial v hv,
          K.proj_outer_root R V serial w v h0 hg,htarg⟩
    · rintro ⟨v,hv,hv0,hvarg⟩
      have hr := K.proj_related R V serial w
      rw [← hv0] at hr
      obtain ⟨u,hu,hu0,he⟩ := K.proj_lift R V serial (w 0) v hv hr
      exact ⟨u,hu,hu0,(ih ha u hu).2 (he ▸ hvarg)⟩

end Codec

#print axioms Codec.template_transfer


/-! Realizing every full-entry hybrid counterexample by a standard encoded
    model. The labels are ordinary propositions, with the original outer
    valuation stored at the disjoint offset 2*m+1. -/
namespace Hybrid
variable {m : Nat} (H : Hybrid m)

abbrev EncState := Sum H.Outer (Core m × Core m)

def encRel : H.EncState → H.EncState → Prop
  | .inl o, .inl t => H.outerR o t
  | .inl o, .inr (i,_) => H.enterR o i
  | .inr _, .inl _ => False
  | .inr _, .inr _ => True

theorem encSerial (s : H.EncState) : ∃ t, H.encRel s t := by
  rcases s with (o|⟨i,j⟩)
  · rcases H.serial o with ⟨t,ht⟩ | ⟨k,hk⟩
    · exact ⟨.inl t,ht⟩
    · exact ⟨.inr (k,k),hk⟩
  · exact ⟨.inr (i,j),trivial⟩

def encVal (p : Nat) (s : H.EncState) : Prop :=
  match s with
  | .inl o => 2*m+1 ≤ p ∧ H.val (p-(2*m+1)) (.inl o)
  | .inr (i,j) => p=0 ∨ p=1+i.val ∨ p=m+1+j.val

theorem encColour (i j : Core m) : ExactLabel H.encVal 1 i (.inr (i,j)) := by
  intro k
  simp only [encVal]
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  constructor
  · rintro (h|h|h)
    · omega
    · exact Fin.eq_of_val_eq (by omega)
    · omega
  · intro h; right; left; rw [h]

theorem encCode (i j : Core m) : ExactLabel H.encVal (m+1) j (.inr (i,j)) := by
  intro k
  simp only [encVal]
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  constructor
  · rintro (h|h|h)
    · omega
    · omega
    · exact Fin.eq_of_val_eq (by omega)
  · intro h; right; right; rw [h]

theorem encCore_closed (w : Path H.EncState) (hw : legal H.encRel w)
    (h0 : ∃ i j : Core m, w 0 = .inr (i,j)) :
    ∀ n, ∃ i j : Core m, w n = .inr (i,j) := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    obtain ⟨i,j,he⟩ := ih
    have h := hw n
    rw [he] at h
    cases ht : w (n+1) with
    | inl o => simp [encRel,ht] at h
    | inr t => exact ⟨t.1,t.2,rfl⟩

theorem encLocal (w : Path H.EncState) (i j : Core m) (h0 : w 0 = .inr (i,j)) :
    truth (legal H.encRel) H.encVal (fun _ _ => False) (localFormula m) w := by
  simp only [localFormula,truth]
  refine ⟨?_,?_,?_,?_⟩
  · simp [h0,encVal]
  · exact (selectTerms_truth _ _ _ _ _).2 ⟨i,trivial,(exactFormula_truth _ _ _ _ _).2 (h0.symm ▸ H.encColour i j)⟩
  · exact (selectTerms_truth _ _ _ _ _).2 ⟨j,trivial,(exactFormula_truth _ _ _ _ _).2 (h0.symm ▸ H.encCode i j)⟩
  · apply (truth_andList _ _ _ _ _).2
    intro a ha
    rcases List.mem_flatMap.mp ha with ⟨c,_,hh⟩
    rcases List.mem_map.mp hh with ⟨d,_,rfl⟩
    let v : Path H.EncState := fun n => if n=0 then .inr (i,j) else .inr (c,d)
    have hv : legal H.encRel v := by
      intro n; by_cases h : n=0 <;> simp [v,h,encRel]
    refine ⟨v,hv,by simp [v,h0],?_⟩
    exact ⟨(exactFormula_truth _ _ _ _ _).2 (by simpa [v,tail] using H.encColour c d),
      (exactFormula_truth _ _ _ _ _).2 (by simpa [v,tail] using H.encCode c d)⟩

theorem encGood (i j : Core m) : Good m H.encRel H.encVal (.inr (i,j)) := by
  apply (truth_all _ _ _ _ _).2
  intro w hw h0
  apply (truth_always _ _ _ _ _).2
  intro n
  obtain ⟨c,d,he⟩ := H.encCore_closed w hw ⟨i,j,h0⟩ n
  exact H.encLocal (tail w n) c d (by simpa [tail] using he)

theorem encNotGood (o : H.Outer) : ¬ Good m H.encRel H.encVal (.inl o) := by
  intro h
  have hl := good_local m H.encRel H.encVal H.encSerial (.inl o) h
  have hp := (show _ ∧ _ from hl).1
  have hh : 2*m+1 ≤ 0 := (show _ ∧ _ from hp).1
  omega

end Hybrid

namespace Codec
variable {m : Nat} (K : Codec m) (H : Hybrid m)

noncomputable abbrev realized := K.hyb H.encRel H.encVal H.encSerial

def embed : H.State → (K.realized H).State
  | .inl o => .inl ⟨.inl o,H.encNotGood o⟩
  | .inr i => .inr i

theorem embed_inj (s t : H.State) (h : K.embed H s=K.embed H t) : s=t := by
  rcases s with (o|i) <;> rcases t with (p|j)
  · have he : (⟨Sum.inl o,H.encNotGood o⟩ : (K.realized H).Outer) = ⟨Sum.inl p,H.encNotGood p⟩ := Sum.inl.inj h
    exact congrArg Sum.inl (Sum.inl.inj (congrArg Subtype.val he))
  · cases h
  · cases h
  · exact congrArg Sum.inr (Sum.inr.inj h)

theorem embed_surj (x : (K.realized H).State) : ∃ s : H.State, K.embed H s=x := by
  rcases x with (o|j)
  · cases h : o.val with
    | inl t => exact ⟨.inl t,congrArg Sum.inl (Subtype.ext h.symm)⟩
    | inr pair =>
      exact False.elim (o.property (h.symm ▸ H.encGood pair.1 pair.2))
  · exact ⟨.inr j,rfl⟩

theorem embed_rel (hfull : H.FullEntry) (s t : H.State) :
    H.rel s t ↔ (K.realized H).rel (K.embed H s) (K.embed H t) := by
  rcases s with (o|i) <;> rcases t with (p|j)
  · rfl
  · constructor
    · intro h
      refine ⟨.inr (j,j),h,H.encGood j j,?_⟩
      have hc : (K.enc H.encRel H.encVal H.encSerial).colour (.inr (j,j)) = j :=
        labelOf_eq _ _ _ _ _ (H.encColour j j)
      rw [hc]
    · rintro ⟨x,hR,hg,_ht⟩
      rcases x with (t|⟨c,d⟩)
      · exact False.elim (H.encNotGood t hg)
      · exact hfull o c j hR
  · rfl
  · rfl

theorem embed_val (hcore : ∀ p j, K.coreVal p j ↔ H.coreVal p j)
    (p : Nat) (s : H.State) : H.val p s ↔ (K.realized H).val p (K.embed H s) := by
  cases s with
  | inl o =>
    change H.val p (.inl o) ↔ 2*m+1 ≤ p+2*m+1 ∧ H.val (p+2*m+1-(2*m+1)) (.inl o)
    have he : p+2*m+1-(2*m+1)=p := by omega
    rw [he]
    exact ⟨fun h => ⟨by omega,h⟩,And.right⟩
  | inr i => exact (hcore p i).symm

theorem embed_core_iff (s : H.State) (i : Core m) :
    K.embed H s = .inr i ↔ s = .inr i := by
  cases s <;> simp [embed]

theorem embed_paths (hfull : H.FullEntry) (w : Path H.State) (hw : H.paths w) :
    (K.realized H).paths (K.embed H ∘ w) := by
  refine ⟨fun n => (K.embed_rel H hfull _ _).1 (hw.1 n),?_⟩
  obtain ⟨j,N,hN⟩ := hw.2
  exact ⟨j,N,fun n hn he => hN n hn ((K.embed_core_iff H (w n) j).1 he)⟩

theorem embed_lift (hfull : H.FullEntry) (s : H.State) (v : Path (K.realized H).State)
    (hv : (K.realized H).paths v) (h0 : v 0=K.embed H s) :
    ∃ w : Path H.State, H.paths w ∧ w 0=s ∧ K.embed H ∘ w=v := by
  classical
  let w : Path H.State := fun n => Classical.choose (K.embed_surj H (v n))
  have he : K.embed H ∘ w=v := funext fun n => Classical.choose_spec (K.embed_surj H (v n))
  have hlegal : legal H.rel w := by
    intro n
    apply (K.embed_rel H hfull _ _).2
    have h1 : K.embed H (w n)=v n := congrFun he n
    have h2 : K.embed H (w (n+1))=v (n+1) := congrFun he (n+1)
    rw [h1,h2]
    exact hv.1 n
  obtain ⟨j,N,hN⟩ := hv.2
  refine ⟨w,⟨hlegal,⟨j,N,fun n hn hn' => ?_⟩⟩,?_,he⟩
  · apply hN n hn
    rw [← congrFun he n]
    exact (K.embed_core_iff H (w n) j).2 hn'
  · exact K.embed_inj H _ _ ((congrFun he 0).trans h0)

theorem embed_truth (hfull : H.FullEntry)
    (hcore : ∀ p j, K.coreVal p j ↔ H.coreVal p j)
    (a : Term) (w : Path H.State) (hw : H.paths w) :
    truth H.paths H.val (fun _ _ => False) a w ↔
      truth (K.realized H).paths (K.realized H).val (fun _ _ => False) a (K.embed H ∘ w) :=
  projection_truth H.paths (K.realized H).paths H.val (K.realized H).val (K.embed H)
    (fun v hv n => H.paths_tail v hv n) (K.embed_paths H hfull) (K.embed_lift H hfull)
    (K.embed_val H hcore) a w hw

theorem realize_path (hfull : H.FullEntry) (v : Path H.State) (hv : H.paths v) :
    ∃ w : Path H.EncState, legal H.encRel w ∧ K.proj H.encRel H.encVal H.encSerial w = K.embed H ∘ v := by
  let s : H.EncState := match v 0 with
    | .inl o => .inl o
    | .inr i => .inr (i,i)
  have hr : (K.enc H.encRel H.encVal H.encSerial).Related K.kinds s ((K.embed H ∘ v) 0) := by
    rcases h : v 0 with (o|i)
    · simp [s,h,embed,Encoding.Related]
    · have hc : (K.enc H.encRel H.encVal H.encSerial).colour (.inr (i,i))=i :=
        labelOf_eq _ _ _ _ _ (H.encColour i i)
      simp [s,h,embed,Encoding.Related,hc]
      exact H.encGood i i
  obtain ⟨w,hw,_,he⟩ := K.proj_lift H.encRel H.encVal H.encSerial s _ (K.embed_paths H hfull v hv) hr
  exact ⟨w,hw,he⟩

theorem realize_counterexample (hfull : H.FullEntry)
    (hcore : ∀ p j, K.coreVal p j ↔ H.coreVal p j)
    (ss ps : Nat → Term) (hs : ∀ i, (ss i).state=true)
    (a : Term) (ht : K.Respects ss ps a.stateTests)
    (v : Path H.State) (hv : H.paths v)
    (hfalse : ¬ truth H.paths H.val (fun _ _ => False) (a.subst ss ps) v) :
    ¬ StandardValid (a.subst (K.liftSS ss) (K.liftPS ps)) := by
  intro h
  obtain ⟨w,hw,he⟩ := K.realize_path H hfull v hv
  have htrue := h H.EncState H.encRel H.encSerial H.encVal w hw
  have hv' := (K.template_transfer H.encRel H.encVal H.encSerial ss ps hs a ht w hw).1 htrue
  rw [he] at hv'
  exact hfalse ((K.embed_truth H hfull hcore _ v hv).2 hv')

end Codec

#print axioms Codec.realize_counterexample


/-! No model-wise soundness assumption remains. Only admissibility in the
    ordinary theorem set of CTL* is assumed for each fixed rule template. -/

def Admissible (r : Rule) : Prop :=
  ∀ (ss ps : Nat → Term), (∀ i, (ss i).state=true) →
    (∀ i, (ps i).pure=true) →
    (∀ a ∈ r.premises, StandardValid (a.subst ss ps)) →
    StandardValid (r.conclusion.subst ss ps)

theorem typeCode_of_typEq {S : Type} (B : Path S → Prop)
    (V : Nat → S → Prop) (P : Nat → Path S → Prop) (tests : List Term)
    (s t : S) (h : typEq B V P tests s t) :
    typeCode B V P tests s = typeCode B V P tests t := by
  classical
  unfold typeCode
  apply List.map_inj_left.mpr
  intro a ha
  have he := h a ha
  by_cases hs : truth B V P a (constPath s) <;>
    by_cases ht : truth B V P a (constPath t) <;> simp_all

theorem makeCodec {m : Nat} (H : Hybrid m) (r : Rule) (ss ps : Nat → Term)
    (hm : 2^r.tests.length < m) :
    ∃ K : Codec m, (∀ p j, K.coreVal p j ↔ H.coreVal p j) ∧
      K.Respects ss ps r.tests := by
  classical
  have hlarge : 2 ≤ m := by
    have hp : 0 < 2^r.tests.length := Nat.pow_pos (by decide)
    omega
  let tests := r.tests.map (fun a => a.subst ss ps)
  have hm' : 2^tests.length < m := by simpa [tests] using hm
  obtain ⟨s,t,hne,he⟩ := pigeonhole_type bundle H.coreVal (fun _ _ => False) tests hm'
  let κ := typeCode bundle H.coreVal (fun _ _ => False) tests
  have hk : κ s=κ t := typeCode_of_typEq bundle H.coreVal (fun _ _ => False) tests s t he
  let K : Codec m := {
    large := hlarge
    kinds := κ
    collapse := merge s t
    same := by
      intro i
      by_cases hi : i=s
      · simp [merge,hi,hk]
      · simp [merge,hi]
    omitted := ⟨s,merge_omits hne⟩
    coreVal := H.coreVal
  }
  refine ⟨K,fun p j => Iff.rfl,?_⟩
  intro a ha i j he'
  exact typeCode_eq bundle H.coreVal (fun _ _ => False) tests i j he'
    (a.subst ss ps) (List.mem_map.mpr ⟨a,ha,rfl⟩)

/-- Any theorem-admissible fixed rule of bounded outer template size
    preserves truth in every hybrid bundle with a sufficiently large core.
    The proof uses one ordinary-language substitution simultaneously in
    all standard models, not a merely model-dependent reassignment. -/
theorem admissible_preserves_hybrid (r : Rule) (hadm : Admissible r)
    (m : Nat) (hm : 2^r.tests.length < m)
    (ss ps : Nat → Term) (hs : ∀ i, (ss i).state=true)
    (_hp : ∀ i, (ps i).pure=true)
    (hpre : ∀ a ∈ r.premises, HybridValid m (a.subst ss ps)) :
    HybridValid m (r.conclusion.subst ss ps) := by
  classical
  intro H w hw
  apply Classical.byContradiction
  intro hf
  obtain ⟨v,hv,hfalse⟩ := H.split_counterexample _ w hw hf
  obtain ⟨K,hcore,hrespect⟩ := makeCodec H.split r ss ps hm
  have htests : ∀ a ∈ r.conclusion :: r.premises, K.Respects ss ps a.stateTests := by
    intro a ha
    apply Codec.Respects.subset K ss ps r.tests a.stateTests hrespect
    intro b hb
    exact List.mem_flatMap.mpr ⟨a,ha,hb⟩
  have hvalid : ∀ a ∈ r.premises,
      StandardValid (a.subst (K.liftSS ss) (K.liftPS ps)) := by
    intro a ha S R serial V u hu
    apply (K.template_transfer R V serial ss ps hs a (htests a (by simp [ha])) u hu).2
    exact hpre a ha (K.hyb R V serial) _ (K.proj_paths R V serial u hu)
  have hc := hadm (K.liftSS ss) (K.liftPS ps)
    (fun i => K.translateState_state (ss i)) (fun i => K.translate_pure (ps i))
    hvalid
  exact K.realize_counterexample H.split H.split_fullEntry hcore ss ps hs
      r.conclusion (htests r.conclusion (by simp)) v hv hfalse hc

theorem hybrid_us (m : Nat) (a : Term) (ha : a.pure=true)
    (h : HybridValid m a) (ss : Nat → Term) (hs : ∀ i, (ss i).state=true) :
    HybridValid m (a.subst ss (fun _ => .bot)) := by
  intro H w hw
  let W := fun i s => truth H.paths H.val (fun _ _ => False) (ss i) (constPath s)
  let H' : Hybrid m := {H with val := W}
  have hr : H'.rel = H.rel := by
    funext s t
    cases s <;> cases t <;> rfl
  have he : H'.paths=H.paths := by
    funext v
    change (legal H'.rel v ∧ H'.misses v) = (legal H.rel v ∧ H.misses v)
    rw [hr]; rfl
  have hhw : H'.paths w := by rw [he]; exact hw
  have hp := h H' w hhw
  change truth H'.paths W (fun _ _ => False) a w at hp
  rw [he] at hp
  apply (truth_subst H.paths H.val ss _ hs a w).2
  exact (pure_truth H.paths W _ _ a ha w).1 hp

theorem derivable_hybrid (rs : List Rule) (m : Nat)
    (hadm : ∀ r ∈ rs, Admissible r) (hm : ∀ r ∈ rs, 2^r.tests.length < m)
    (a : Term) (h : Derivable rs a) :
    HybridValid m a := by
  induction h with
  | infer r hr ss ps hs hp hpre ih =>
    exact admissible_preserves_hybrid r (hadm r hr) m (hm r hr) ss ps hs hp ih
  | us a ha ss hs h ih => exact hybrid_us m a ha ih ss hs

def coreOnly (m : Nat) : Hybrid m where
  Outer := Empty
  outerR s _ := nomatch s
  enterR s _ := nomatch s
  serial s := nomatch s
  val p s := match s with
    | .inl s => nomatch s
    | .inr j => label p j

theorem sep_not_hybrid {m : Nat} (hm : 2 ≤ m) : ¬ HybridValid m (sep m) := by
  intro h
  apply sep_not_bundle hm
  intro V w hw
  let H : Hybrid m := {(coreOnly m) with val := fun p s => match s with
    | .inl o => nomatch o
    | .inr i => V p i}
  exact (H.core_truth (sep m) w hw).2 (h H (H.corePath w) (H.corePath_paths w hw))

/-- Main theorem: no finite list of fixed typed CTL* rule templates whose
    instances preserve validity in the full logic (theorem-admissibility),
    even augmented with unrestricted type-correct theorem-level US,
    axiomatizes CTL*. There is an explicit separating state formula. -/
theorem nonfinite_admissible (rs : List Rule) (hadm : ∀ r ∈ rs, Admissible r) :
    ∃ a : Term, a.pure=true ∧ StandardValid a ∧ ¬ Derivable rs a := by
  let m := 2^(bound rs)+1
  have hm : 2 ≤ m := by
    have hp : 0 < 2^(bound rs) := Nat.pow_pos (by decide)
    omega
  refine ⟨sep m,sep_pure m,sep_valid m (by omega),?_⟩
  intro hd
  apply sep_not_hybrid hm
  exact derivable_hybrid rs m hadm (by
    intro r hr
    have h := pow_mono _ _ (le_bound rs r hr)
    dsimp [m]
    omega) _ hd

#print axioms admissible_preserves_hybrid
#print axioms nonfinite_admissible


/-- Every legal fixed-template instantiation is a formula of the original
    language (it contains no path metavariables). -/
theorem pure_instance (a : Term) (ss ps : Nat → Term)
    (hs : ∀ i, (ss i).state=true) (hp : ∀ i, (ps i).pure=true) :
    (a.subst ss ps).pure=true := by
  induction a with
  | stateVar i => exact state_pure _ (hs i)
  | pathVar i => exact hp i
  | bot => rfl
  | neg a ih | next a ih | ex a ih => exact ih
  | conj a b iha ihb | untilF a b iha ihb =>
    simp [subst,Term.pure,iha,ihb]

/-- The same non-finite axiomatizability claim stated without an independent
    admissibility premise. Soundness plus completeness of a hypothetical
    calculus would itself imply admissibility of each of its rules. -/
theorem no_finite_sound_complete (rs : List Rule) :
    ¬ (∀ a : Term, a.pure=true → (Derivable rs a ↔ StandardValid a)) := by
  intro h
  have hadm : ∀ r ∈ rs, Admissible r := by
    intro r hr ss ps hs hp hpre
    have hd : Derivable rs (r.conclusion.subst ss ps) :=
      Derivable.infer r hr ss ps hs hp (fun a ha =>
        (h _ (pure_instance a ss ps hs hp)).2 (hpre a ha))
    exact (h _ (pure_instance r.conclusion ss ps hs hp)).1 hd
  obtain ⟨a,hpure,hvalid,hnot⟩ := nonfinite_admissible rs hadm
  exact hnot ((h a hpure).2 hvalid)

#print axioms no_finite_sound_complete

end CTLstarAdmissible
