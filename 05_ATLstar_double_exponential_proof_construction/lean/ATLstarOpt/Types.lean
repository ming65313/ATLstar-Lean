import ATLstarOpt.DoubleBound
namespace ATLstar.Opt.Types
open Formula Automata BooleanReasoning
variable {n : Nat}
local notation "F" => Formula n
def tests (f : F) := Ordered.uniq (basis f)
abbrev State (f : F) := BitVec (rank f)
def states (f : F) : List (State f) := FineTypes.alphabet (rank f)
theorem count (f : F) : (states f).length=2^rank f := by simp [states,FineTypes.alphabet]
theorem enumerated (f : F) (q : State f) : q ∈ states f := FineTypes.alphabet_mem _

variable (f : Formula n)
def val (q : State f) (a : F) := eval (fun b => q.getLsbD ((tests f).idxOf b)=true) a

def localStep (q r : State f) : F → Prop
  | .nextTime a => (val f q (nextTime a) ↔ val f r a)
  | .untilF a b => (val f q (untilF a b) ↔ val f q b ∨ (val f q a ∧ val f r (untilF a b)))
  | _ => True

def hit (q : State f) : F → Prop
  | .untilF a b => ¬ val f q (untilF a b) ∨ val f q b
  | _ => True

def reads (q : State f) (x : F → Prop) : F → Prop
  | .atom j => val f q (atom j) ↔ x (atom j)
  | .can c a => val f q (can c a) ↔ x (can c a)
  | _ => True

def Edge (q r : State f) := ∀ a ∈ tests f, localStep f q r a
def Fair (r : Nat → State f) := ∀ a ∈ tests f, Game.Recurs (fun k => hit f (r k) a)
def Run (v : Trace n) (r : Nat → State f) :=
  (∀ k a, a ∈ tests f → reads f (r k) (v k) a) ∧
  (∀ k, Edge f (r k) (r (k+1))) ∧ Fair f r

private theorem until_on_walk {A B U : Nat → Prop}
    (unroll : ∀ k, U k ↔ B k ∨ (A k ∧ U (k+1)))
    (fair : ∀ k, U k → ∃ t, k ≤ t ∧ B t) (k : Nat) :
    U k ↔ ∃ t, k ≤ t ∧ B t ∧ ∀ j, k ≤ j → j < t → A j := by
  classical
  have forward (len : Nat) (k : Nat) (hu : U k) (hb : B (k+len)) :
      ∃ t, k ≤ t ∧ B t ∧ ∀ j, k ≤ j → j < t → A j := by
    induction len generalizing k with
    | zero => exact ⟨k, Nat.le_refl _, hb, fun _ _ _ => by omega⟩
    | succ l ih =>
      rcases (unroll k).mp hu with now | ⟨ha, next⟩
      · exact ⟨k, Nat.le_refl _, now, fun _ _ _ => by omega⟩
      · have eq : k + (l+1) = (k+1)+l := by omega
        obtain ⟨t, ht, bt, mid⟩ := ih (k+1) next (eq ▸ hb)
        refine ⟨t, by omega, bt, fun j lo hi => ?_⟩
        by_cases same : j = k
        · exact same ▸ ha
        · exact mid _ (by omega) hi
  constructor
  · intro h
    obtain ⟨t, ht, hb⟩ := fair k h
    exact forward (t-k) k h (by simpa [Nat.add_sub_of_le ht] using hb)
  · rintro ⟨t, ht, hb, mid⟩
    have back (d : Nat) (j : Nat) (endEq : j+d=t) (lo : k ≤ j) : U j := by
      induction d generalizing j with
      | zero =>
        have eq : j=t := by omega
        exact (unroll j).mpr (Or.inl (eq ▸ hb))
      | succ d ih =>
        exact (unroll j).mpr (Or.inr ⟨mid _ lo (by omega), ih (j+1) (by omega) (by omega)⟩)
    exact back (t-k) k (by omega) (Nat.le_refl _)



theorem walk_truth (v : Trace n) (r : Nat → State f) (ok : Run f v r)
    (a : F) (sub : basis a ⊆ tests f) (k) : val f (r k) a ↔ lin v a k := by
  induction a generalizing k with
  | atom | can => exact ok.1 k _ (sub (List.mem_cons_self ..))
  | bot => rfl
  | neg a ih => exact not_congr (ih sub k)
  | conj a b ia ib =>
    exact and_congr (ia (fun {_} h => sub (List.mem_append_left _ h)) k)
      (ib (fun {_} h => sub (List.mem_append_right _ h)) k)
  | nextTime a ih =>
    have edge : val f (r k) (nextTime a) ↔ val f (r (k+1)) a :=
      ok.2.1 k _ (sub (List.mem_cons_self ..))
    exact edge.trans (ih (fun {_} h => sub (List.mem_cons_of_mem _ h)) _)
  | untilF a b ia ib =>
    let u := untilF a b
    have mem : u ∈ tests f := sub (List.mem_cons_self ..)
    have ha := ia (fun {_} h => sub (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
    have hb := ib (fun {_} h => sub (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
    have step (j) : val f (r j) u ↔ val f (r j) b ∨ (val f (r j) a ∧ val f (r (j+1)) u) :=
      ok.2.1 j u mem
    have fair (j) (pending : val f (r j) u) : ∃ t, j ≤ t ∧ val f (r t) b := by
      apply Classical.byContradiction
      intro no
      have never t (le : j≤t) : ¬val f (r t) b := fun h => no ⟨t,le,h⟩
      have stays (d) : val f (r (j+d)) u := by
        induction d with
        | zero => exact pending
        | succ d ih => exact (((step _).mp ih).resolve_left (never _ (by omega))).2
      obtain ⟨t,le,h⟩ := ok.2.2 u mem j
      have still : val f (r t) u := by simpa [Nat.add_sub_of_le le] using stays (t-j)
      exact h.elim (fun e => e still) (never t le)
    simpa only [lin,ha,hb] using until_on_walk step fair k

noncomputable def actual (v : Trace n) (k : Nat) : State f := scan (tests f) v k
theorem actual_val (v : Trace n) (k) (a : F) (sub : basis a ⊆ tests f) :
    val f (actual f v k) a ↔ lin v a k := by
  induction a with
  | bot => rfl
  | neg a ih => exact not_congr (ih sub)
  | conj a b ia ib =>
    exact and_congr (ia (fun {_} h => sub (List.mem_append_left _ h)))
      (ib (fun {_} h => sub (List.mem_append_right _ h)))
  | atom | can | nextTime | untilF =>
    have key (g : F) (mem : g ∈ tests f) :
        (actual f v k).getLsbD ((tests f).idxOf g)=true ↔ lin v g k := by
      have lt := List.idxOf_lt_length_of_mem mem
      have h : (actual f v k).getLsbD ((tests f).idxOf g)=true ↔ lin v (tests f)[(tests f).idxOf g] k :=
        scan_bit (tests f) v k ⟨_,lt⟩
      rwa [List.getElem_idxOf] at h
    exact key _ (sub (List.mem_cons_self ..))

theorem nested (a : F) (h : a ∈ basis f) : basis a ⊆ basis f := by
  induction f with
  | atom | can => simp [basis] at h; subst a; exact List.Subset.refl _
  | bot => cases h
  | neg _ ih => exact ih h
  | conj _ _ ia ib =>
    rcases List.mem_append.mp h with l|r
    · exact fun _ p => List.mem_append_left _ (ia l p)
    · exact fun _ p => List.mem_append_right _ (ib r p)
  | nextTime _ ih =>
    rcases List.mem_cons.mp h with rfl|t
    · exact List.Subset.refl _
    · exact fun _ p => List.mem_cons_of_mem _ (ih t p)
  | untilF _ _ ia ib =>
    rcases List.mem_cons.mp h with rfl|t
    · exact List.Subset.refl _
    rcases List.mem_append.mp t with l|r
    · exact fun _ p => List.mem_cons_of_mem _ (List.mem_append_left _ (ia l p))
    · exact fun _ p => List.mem_cons_of_mem _ (List.mem_append_right _ (ib r p))

theorem actual_run (v : Trace n) : Run f v (actual f v) := by
  have sub (a) (h : a ∈ tests f) : basis a ⊆ tests f :=
    fun _ p => Ordered.mem_uniq.mpr (nested f a (Ordered.mem_uniq.mp h) p)
  have av (k a) (h : a ∈ tests f) := actual_val f v k a (sub a h)
  refine ⟨?_,?_,?_⟩
  · intro k a ha
    cases a <;> first | exact av k _ ha | trivial
  · intro k a ha
    have eq := av k _ ha
    have closed := sub a ha
    cases a with
    | nextTime a =>
      exact eq.trans (actual_val f v (k+1) a (fun {_} p => closed (List.mem_cons_of_mem _ p))).symm
    | untilF a b =>
      have ea := actual_val f v k a (fun {_} p => closed (List.mem_cons_of_mem _ (List.mem_append_left _ p)))
      have eb := actual_val f v k b (fun {_} p => closed (List.mem_cons_of_mem _ (List.mem_append_right _ p)))
      simp only [localStep,eq,ea,eb,av (k+1) _ ha,lin]
      constructor
      · rintro ⟨t,le,yes,prior⟩
        by_cases e : k=t
        · exact Or.inl (e.symm ▸ yes)
        · exact Or.inr ⟨prior k (by omega) (by omega),t,by omega,yes,fun j lo hi => prior j (by omega) hi⟩
      · rintro (now|⟨here,t,le,yes,prior⟩)
        · exact ⟨k,by omega,now,by intros; omega⟩
        · refine ⟨t,by omega,yes,?_⟩
          intro j lo hi
          by_cases e : j=k
          · exact e.symm ▸ here
          · exact prior j (by omega) hi
    | _ => trivial
  · intro a ha k
    cases a with
    | untilF a b =>
      by_cases pending : val f (actual f v k) (untilF a b)
      · obtain ⟨t,le,yes,_⟩ := (av k _ ha).mp pending
        have eq := actual_val f v t b (fun {_} p => sub _ ha (List.mem_cons_of_mem _ (List.mem_append_right _ p)))
        exact ⟨t,le,Or.inr (eq.mpr yes)⟩
      · exact ⟨k,Nat.le_refl _,Or.inl pending⟩
    | _ => exact ⟨k,Nat.le_refl _,trivial⟩

theorem accepts (v : Trace n) :
    lin v f 0 ↔ ∃ r, Run f v r ∧ val f (r 0) f := by
  have self : basis f ⊆ tests f := fun _ h => Ordered.mem_uniq.mpr h
  exact ⟨fun h => ⟨_,actual_run f v,(actual_val f v 0 f self).mpr h⟩,
    fun ⟨r,ok,p⟩ => (walk_truth f v r ok f self 0).mp p⟩

end ATLstar.Opt.Types

