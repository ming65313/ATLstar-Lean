import ATLstarMultiAgentLemmas
import ATLstarReduction

/-! The auxiliary semantics for a fixed number of agents. The original joint
move is retained up to the first exit. Only the designated agent controls
the allowed colour words after an exit. -/
namespace ATLstarMultiAgent

open ATLstarNonfinite.ATL ATLstarNonfinite.CTL ATLstarNonfinite.CTLAdmissible

/-- The tag on the right is a nonempty set of possible first colours. -/
structure Game (n m : Nat) where
  Outer : Type
  Action : Outer → Fin n → Type
  inhabitedAction : ∀ o i, Nonempty (Action o i)
  next : (o : Outer) → ((i : Fin n) → Action o i) →
    Sum Outer {D : Core m → Prop // ∃ j, D j}
  value : Nat → Sum Outer (Core m) → Prop

namespace Game

variable {n m : Nat} (H : Game n m) (d : Fin n)

abbrev State := Sum H.Outer (Core m)
abbrev Joint (o : H.Outer) := ∀ i, H.Action o i
abbrev Exit (m : Nat) := {D : Core m → Prop // ∃ i, D i}
abbrev Strategy (c : Coalition n) :=
  List H.Outer → (o : H.Outer) → (i : Fin n) → c.getLsbD i.val = true → H.Action o i

def agrees {c : Coalition n} (σ : H.Strategy c) (w : Path H.Outer) (k : Nat)
    (j : H.Joint (w k)) : Prop :=
  ∀ i hi, j i = σ ((List.range k).map w) (w k) i hi

def stays {c : Coalition n} (σ : H.Strategy c) (w : Path H.Outer) (k : Nat) : Prop :=
  ∃ j, H.agrees σ w k j ∧ H.next (w k) j = .inl (w (k+1))

def exits {c : Coalition n} (σ : H.Strategy c) (w : Path H.Outer) (k : Nat)
    (D : Exit m) : Prop :=
  ∃ j, H.agrees σ w k j ∧ H.next (w k) j = .inr D

noncomputable abbrev graph : Hybrid m where
  Outer := H.Outer
  outerR o t := ∃ j, H.next o j = .inl t
  enterR o i := ∃ j D, H.next o j = .inr D ∧ D.val i
  serial o := by
    classical
    let j : H.Joint o := fun i => Classical.choice (H.inhabitedAction o i)
    cases he : H.next o j with
    | inl t => exact Or.inl ⟨t,j,he⟩
    | inr D =>
      obtain ⟨i,hi⟩ := D.property
      exact Or.inr ⟨i,j,D,he,hi⟩
  val := H.value

def prepend (w : Path H.Outer) (k : Nat) (y : Path (Core m)) : Path H.State :=
  fun t => if t < k then .inl (w t) else .inr (y (t-k))

@[simp] theorem prepend_outer (w : Path H.Outer) {k t : Nat} (ht : t < k)
    (y : Path (Core m)) : H.prepend w k y t = .inl (w t) := by simp [prepend,ht]

@[simp] theorem prepend_core (w : Path H.Outer) (k t : Nat) (y : Path (Core m)) :
    H.prepend w k y (k+t) = .inr (y t) := by
  simp [prepend, show ¬ k+t < k by omega, show k+t-k=t by omega]

theorem prepend_paths {c : Coalition n} (σ : H.Strategy c) (w : Path H.Outer)
    (k : Nat) (hpre : ∀ t < k, H.stays σ w t) {D : Exit m} (he : H.exits σ w k D)
    (y : Path (Core m)) (hy : bundle y) (hD : D.val (y 0)) :
    H.graph.paths (H.prepend w (k+1) y) := by
  refine ⟨?_,?_⟩
  · intro t
    by_cases ht : t < k
    · obtain ⟨j,_,hj⟩ := hpre t ht
      simp only [prepend_outer H w (show t < k+1 by omega) y,
        prepend_outer H w (show t+1 < k+1 by omega) y]
      exact ⟨j,hj⟩
    · by_cases ht' : t=k
      · subst t
        rw [prepend_outer H w (Nat.lt_succ_self k) y,
          show H.prepend w (k+1) y (k+1)=.inr (y 0) by simpa using H.prepend_core w (k+1) 0 y]
        obtain ⟨j,_,hj⟩ := he
        exact ⟨j,D,hj,hD⟩
      · have h1 : ¬ t < k+1 := by omega
        have h2 : ¬ t+1 < k+1 := by omega
        rw [show H.prepend w (k+1) y t = .inr (y (t-(k+1))) by simp [prepend,h1],
          show H.prepend w (k+1) y (t+1) = .inr (y (t+1-(k+1))) by simp [prepend,h2]]
        trivial
  · obtain ⟨i,N,hn⟩ := hy
    refine ⟨i,k+1+N,fun t ht heq => ?_⟩
    have hh : ¬ t < k+1 := by omega
    have hc : y (t-(k+1))=i := by
      exact Sum.inr.inj (by simpa only [prepend,ite_eq_right hh] using heq)
    exact hn _ (by omega) hc

theorem stays_paths {c : Coalition n} (σ : H.Strategy c) (w : Path H.Outer)
    (h : ∀ k, H.stays σ w k) (i : Core m) :
    H.graph.paths (Sum.inl ∘ w) := by
  refine ⟨fun k => ?_,⟨i,0,fun _ _ h => nomatch h⟩⟩
  obtain ⟨j,_,hj⟩ := h k
  exact ⟨j,hj⟩

/-- On a fixed prefix the designated agent either chooses a word or can
produce any word against the coalition, according to coalition membership. -/
def chooseWord (c : Coalition n) (D : Core m → Prop)
    (P : Path (Core m) → Prop) : Prop :=
  if c.getLsbD d.val then ∃ y, bundle y ∧ D (y 0) ∧ P y
  else ∀ y, bundle y → D (y 0) → P y

theorem word_congr (c : Coalition n) (D : Core m → Prop)
    {P Q : Path (Core m) → Prop}
    (h : ∀ y, bundle y → D (y 0) → (P y ↔ Q y)) :
    chooseWord d c D P ↔ chooseWord d c D Q := by
  unfold chooseWord
  split
  · exact ⟨fun ⟨y,hy,hd,hp⟩ => ⟨y,hy,hd,(h y hy hd).1 hp⟩,
      fun ⟨y,hy,hd,hq⟩ => ⟨y,hy,hd,(h y hy hd).2 hq⟩⟩
  · exact ⟨fun hp y hy hd => (h y hy hd).1 (hp y hy hd),
      fun hq y hy hd => (h y hy hd).2 (hq y hy hd)⟩

def Wins (c : Coalition n) (P : Path H.State → Prop) : H.State → Prop
  | .inr i => chooseWord d c (· = i) (fun y => P (Sum.inr ∘ y))
  | .inl o =>
      ∃ σ : H.Strategy c,
        (∀ w : Path H.Outer, w 0 = o → (∀ k, H.stays σ w k) → P (Sum.inl ∘ w)) ∧
        (∀ (w : Path H.Outer) (k : Nat) (D : Exit m), w 0 = o →
          (∀ t < k, H.stays σ w t) → H.exits σ w k D →
          chooseWord d c D.val (fun y => P (H.prepend w (k+1) y)))

theorem wins_congr (hm : 0 < m) (c : Coalition n) (s : H.State)
    {P Q : Path H.State → Prop} (h : ∀ w, H.graph.paths w → (P w ↔ Q w)) :
    H.Wins d c P s ↔ H.Wins d c Q s := by
  cases s with
  | inr i =>
    exact word_congr d c (· = i) (P := fun y => P (Sum.inr ∘ y)) (Q := fun y => Q (Sum.inr ∘ y)) (fun y hy _ => h _ (H.graph.corePath_paths y hy))
  | inl o =>
    have tr (P Q : Path H.State → Prop) (hh : ∀ w, H.graph.paths w → P w → Q w) :
        H.Wins d c P (.inl o) → H.Wins d c Q (.inl o) := by
      rintro ⟨σ,hinf,hfin⟩
      refine ⟨σ,fun w h0 hw => hh _ (H.stays_paths σ w hw ⟨0,hm⟩) (hinf w h0 hw),?_⟩
      intro w k D h0 hpre he
      have hx := hfin w k D h0 hpre he
      unfold chooseWord at hx ⊢
      split at hx <;> rename_i Hc
      · rw [ite_eq_left Hc]
        obtain ⟨y,hy,hD,hP⟩ := hx
        exact ⟨y,hy,hD,hh _ (H.prepend_paths σ w k hpre he y hy hD) hP⟩
      · rw [ite_eq_right Hc]
        exact fun y hy hD => hh _ (H.prepend_paths σ w k hpre he y hy hD) (hx y hy hD)
    exact ⟨tr P Q (fun w hw => (h w hw).1),tr Q P (fun w hw => (h w hw).2)⟩

def holds : Formula n → Path H.State → Nat → Prop
  | .atom p,w,k => H.value p (w k)
  | .bot,_,_ => False
  | .neg a,w,k => ¬ holds a w k
  | .conj a b,w,k => holds a w k ∧ holds b w k
  | .nextTime a,w,k => holds a w (k+1)
  | .untilF a b,w,k =>
      ∃ t, k ≤ t ∧ holds b w t ∧ ∀ j, k ≤ j → j < t → holds a w j
  | .can c a,w,k => H.Wins d c (fun v => holds a v 0) (w k)

theorem holds_state (a : Formula n) (ha : a.isState=true)
    (w v : Path H.State) (k j : Nat) (h : w k=v j) :
    H.holds d a w k ↔ H.holds d a v j := by
  induction a with
  | atom | can => simp [holds,h]
  | bot => rfl
  | neg a ih => exact not_congr (ih ha)
  | conj a b ia ib =>
    simp only [Formula.isState,Bool.and_eq_true] at ha
    exact and_congr (ia ha.1) (ib ha.2)
  | nextTime | untilF => simp [Formula.isState] at ha

theorem holds_suffix (a : Formula n) (w : Path H.State) (k j : Nat) :
    H.holds d a (tail w k) j ↔ H.holds d a w (k+j) := by
  induction a generalizing j with
  | atom | bot | can => rfl
  | neg a ih => exact not_congr (ih j)
  | conj a b ia ib => exact and_congr (ia j) (ib j)
  | nextTime a ih => simpa only [holds, Nat.add_assoc] using ih (j+1)
  | untilF a b ia ib =>
    simp only [holds,ia,ib]
    constructor
    · rintro ⟨t,ht,hb,ha⟩
      refine ⟨k+t,by omega,hb,fun z hz hzt => ?_⟩
      have he : k+(z-k)=z := by omega
      simpa only [he] using ha (z-k) (by omega) (by omega)
    · rintro ⟨t,ht,hb,ha⟩
      have he : k+(t-k)=t := by omega
      exact ⟨t-k,by omega,by simpa only [he] using hb,fun z hz hzt => ha (k+z) (by omega) (by omega)⟩

abbrev revalue (V : Nat → H.State → Prop) : Game n m := { H with value := V }

theorem holds_subst (a : Formula n) (ss : Nat → Formula n)
    (hs : ∀ i, (ss i).isState=true) (w : Path H.State) (k : Nat) :
    (H.revalue (fun i s => H.holds d (ss i) (constPath s) 0)).holds d a w k ↔
      H.holds d (a.subst ss) w k := by
  induction a generalizing w k with
  | atom i => exact H.holds_state d (ss i) (hs i) _ _ 0 k rfl
  | bot => rfl
  | neg a ih => exact not_congr (ih w k)
  | conj a b ia ib => exact and_congr (ia w k) (ib w k)
  | nextTime a ih => exact ih w (k+1)
  | untilF a b ia ib => simp only [holds, Formula.subst,ia,ib]
  | can c a ih =>
    have hv : (H.revalue (fun i s => H.holds d (ss i) (constPath s) 0)).Wins d c
        (fun v => (H.revalue (fun i s => H.holds d (ss i) (constPath s) 0)).holds d a v 0) (w k) ↔
        H.Wins d c (fun v => H.holds d (a.subst ss) v 0) (w k) := by
      have he := funext fun v => propext (ih v 0)
      rw [he]
      cases h : w k <;> rfl
    exact hv

end Game

def GameValid {n : Nat} (d : Fin n) (m : Nat) (a : Formula n) : Prop :=
  ∀ (H : Game n m) (w : Path H.State), H.graph.paths w → H.holds d a w 0

theorem gameValid_us {n m : Nat} (d : Fin n) (a : Formula n) (ss : Nat → Formula n)
    (hs : ∀ i, (ss i).isState=true) (h : GameValid d m a) :
    GameValid d m (a.subst ss) := by
  intro H w hw
  let V := fun i s => H.holds d (ss i) (constPath s) 0
  have hp : (H.revalue V).graph.paths w := by
    refine ⟨fun k => ?_, hw.2⟩
    have he := hw.1 k
    cases ha : w k <;> cases hb : w (k+1) <;>
      simp [ha,hb,V,Game.revalue,Hybrid.rel] at he ⊢ <;> assumption
  exact (H.holds_subst d a ss hs w 0).1 (h (H.revalue V) w hp)

end ATLstarMultiAgent



namespace ATLstarMultiAgent
open ATLstarNonfinite.ATL ATLstarNonfinite.CTL ATLstarNonfinite.CTLAdmissible

namespace Game

def coreGame (n m : Nat) (V : Nat → Core m → Prop) : Game n m where
  Outer := Empty
  Action o := nomatch o
  inhabitedAction o := nomatch o
  next o := nomatch o
  value p := fun
    | .inl o => nomatch o
    | .inr i => V p i

theorem core_holds_congr {n m : Nat} (H K : Game n m) (d : Fin n)
    (hval : ∀ p i, H.value p (.inr i) ↔ K.value p (.inr i))
    (a : Formula n) (y : Path (Core m)) (k : Nat) :
    H.holds d a (Sum.inr ∘ y) k ↔ K.holds d a (Sum.inr ∘ y) k := by
  induction a generalizing y k with
  | atom p => exact hval p (y k)
  | bot => rfl
  | neg a ih => exact not_congr (ih y k)
  | conj a b ia ib => exact and_congr (ia y k) (ib y k)
  | nextTime a ih => exact ih y (k+1)
  | untilF a b ia ib => simp only [holds, ia, ib]
  | can c a ih =>
    exact word_congr d c (· = y k) (fun v _ _ => ih v 0)

end Game

/-- The non-strategic CTL* fragment uses the empty coalition and its dual. -/
def ctlFormula {n : Nat} : ATLstarNonfinite.CTL.Term → Formula n
  | .stateVar p => .atom p
  | .pathVar _ | .bot => .bot
  | .neg a => .neg (ctlFormula a)
  | .conj a b => .conj (ctlFormula a) (ctlFormula b)
  | .next a => .nextTime (ctlFormula a)
  | .untilF a b => .untilF (ctlFormula a) (ctlFormula b)
  | .ex a => Formula.somePath (ctlFormula a)

theorem ctlFormula_standard {n : Nat} (M : CGS.{0} n) (a : ATLstarNonfinite.CTL.Term)
    (w : M.Path) (k : Nat) :
    M.Holds (ctlFormula a) w k ↔
      Term.truth (legal M.Successor) M.value (fun _ _ => False) a (tail w.val k) := by
  classical
  induction a generalizing w k with
  | stateVar | pathVar | bot => rfl
  | neg a ih => exact not_congr (ih w k)
  | conj a b ia ib => exact and_congr (ia w k) (ib w k)
  | next a ih =>
    simpa only [CGS.Holds, ctlFormula, Term.truth, tail_tail] using ih w (k+1)
  | untilF a b ia ib =>
    simp only [CGS.Holds,ctlFormula,Term.truth,tail_tail]
    constructor
    · rintro ⟨t,hkt,hb,ha⟩
      refine ⟨t-k,?_,fun j hj => ?_⟩
      · rw [show k+(t-k)=t by omega]; exact (ib w t).1 hb
      · exact (ia w (k+j)).1 (ha (k+j) (by omega) (by omega))
    · rintro ⟨i,hi,hall⟩
      refine ⟨k+i,by omega,(ib w (k+i)).2 hi,fun j hj hji => ?_⟩
      have he : k+(j-k)=j := by omega
      exact (ia w j).2 (by simpa only [he] using hall (j-k) (by omega))
  | ex a ih =>
    simp only [ctlFormula, M.holds_somePath, Term.truth]
    constructor
    · rintro ⟨v,h0,hv⟩
      exact ⟨v.val,v.property,by simpa [tail] using h0,
        by simpa only [ATLstarNonfinite.tail_zero] using (ih v 0).1 hv⟩
    · rintro ⟨v,hv,h0,ha⟩
      let u : M.Path := ⟨v,hv⟩
      exact ⟨u,by simpa [tail,u] using h0,
        (ih u 0).2 (by simpa only [ATLstarNonfinite.tail_zero,u] using ha)⟩

theorem ctlFormula_core {n m : Nat} (H : Game n m) (d : Fin n)
    (a : ATLstarNonfinite.CTL.Term) (w : Path (Core m)) (k : Nat) :
    H.holds d (ctlFormula a) (Sum.inr ∘ w) k ↔
      Term.truth bundle (fun p i => H.value p (.inr i)) (fun _ _ => False) a (tail w k) := by
  classical
  induction a generalizing w k with
  | stateVar | pathVar | bot => rfl
  | neg a ih => exact not_congr (ih w k)
  | conj a b ia ib => exact and_congr (ia w k) (ib w k)
  | next a ih =>
    simpa only [Game.holds, ctlFormula, Term.truth, tail_tail] using ih w (k+1)
  | untilF a b ia ib =>
    simp only [Game.holds,ctlFormula,Term.truth,tail_tail]
    constructor
    · rintro ⟨t,hkt,hb,ha⟩
      refine ⟨t-k,?_,fun j hj => ?_⟩
      · rw [show k+(t-k)=t by omega]; exact (ib w t).1 hb
      · exact (ia w (k+j)).1 (ha (k+j) (by omega) (by omega))
    · rintro ⟨i,hi,hall⟩
      refine ⟨k+i,by omega,(ib w (k+i)).2 hi,fun j hj hji => ?_⟩
      have he : k+(j-k)=j := by omega
      exact (ia w j).2 (by simpa only [he] using hall (j-k) (by omega))
  | ex a ih =>
    simp only [ctlFormula, Formula.somePath, Formula.allPaths, Game.holds, Game.Wins,
      Game.chooseWord, Term.truth, ih, ATLstarNonfinite.tail_zero, Function.comp_apply, tail]
    have hbit : (0 : Coalition n).getLsbD d.val = false := by simp
    simp only [hbit, Bool.false_eq_true, ite_false]
    grind

abbrev separator (n m : Nat) : Formula n := ctlFormula (sep m)

theorem separator_valid {n m : Nat} (hm : 0 < m) :
    ATLstarNonfinite.ATL.Valid.{0} (separator n m) := by
  intro M w k
  apply (ctlFormula_standard M _ w k).2
  exact sep_valid m hm M.State M.Successor
    (fun s => ⟨M.outcome s (M.defaultJoint s), M.defaultJoint s, rfl⟩)
    M.value _ (M.suffix w k).property

theorem separator_not_gameValid {n m : Nat} (d : Fin n) (hm : 2 ≤ m) :
    ¬ GameValid d m (separator n m) := by
  intro h
  let H := Game.coreGame n m label
  let i : Core m := ⟨0,by omega⟩
  let w : Path (Core m) := constPath i
  have hw : bundle w := const_bundle hm i
  have ht := h H (Sum.inr ∘ w) (H.graph.corePath_paths w hw)
  have ht' := (ctlFormula_core H d (sep m) w 0).1 ht
  rw [ATLstarNonfinite.tail_zero] at ht'
  exact sep_false hm w ht'

#print axioms gameValid_us
#print axioms separator_valid
#print axioms separator_not_gameValid

end ATLstarMultiAgent

