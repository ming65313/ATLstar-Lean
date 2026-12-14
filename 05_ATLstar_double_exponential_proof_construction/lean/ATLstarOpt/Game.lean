import ATLstarSelectedRealization
namespace ATLstar.Opt
open Automata Game
variable {X Y : Type} {p : Nat}

structure Machine (X Y : Type) where
  size : Nat
  init : Fin size
  step : Fin size → X → Y → Fin size

namespace Machine
variable (D : Machine X Y)
abbrev Q := Fin D.size
def Run (r : Nat → D.Q) (x : Nat → X) (y : Nat → Y) :=
  r 0 = D.init ∧ ∀ k, r (k+1) = D.step (r k) (x k) (y k)
def First (goal : (Nat → X) → (Nat → Y) → Prop) :=
  ∃ f : D.Q → X, ∀ r y, D.Run r (fun k => f (r k)) y → goal (fun k => f (r k)) y
def Second (goal : (Nat → X) → (Nat → Y) → Prop) :=
  ∃ f : D.Q → X → Y, ∀ r x, D.Run r x (fun k => f (r k) (x k)) →
    ¬ goal x (fun k => f (r k) (x k))
abbrev Node := D.Q × Option X

inductive Edge : D.Node → D.Node → Prop
  | play (q x) : Edge (q,none) (q,some x)
  | reply (q x y) : Edge (q,some x) (D.step q x y,none)

def arena [Inhabited X] [Inhabited Y] : Arena D.Node where
  edge := D.Edge
  owner z := z.2.isSome
  serial
    | (q,none) => ⟨_,.play q default⟩
    | (q,some x) => ⟨_,.reply q x default⟩

def walk (r : Nat → D.Q) (x : Nat → X) (j : Nat) : D.Node :=
  (r (j/2),if j%2=0 then none else some (x (j/2)))

theorem liftWin [Inhabited X] [Inhabited Y] (side : Nat → Bool) (b : Bool)
    (V : D.Node → Prop) (move : D.Node → D.Node)
    (won : WinsOn D.arena b (ParityWin (fun z => z.1.val) side b) V move)
    (init : V (D.init,none)) (r : Nat → D.Q) (x : Nat → X) (y : Nat → Y)
    (run : D.Run r x y)
    (first : b=false → ∀ k, move (r k,none)=(r k,some (x k)))
    (second : b=true → ∀ k, move (r k,some (x k))=(r (k+1),none)) :
    ParityWin (fun q : D.Q => q.val) side b r := by
  have legal (j) : Step D.arena b move (D.walk r x j) (D.walk r x (j+1)) := by
    have even (k : Nat) : D.walk r x (2*k)=(r k,none) := by simp [walk]
    have odd (k : Nat) : D.walk r x (2*k+1)=(r k,some (x k)) := by
      simp [walk,show (2*k+1)/2=k by omega]
    by_cases e : j%2=0
    · obtain ⟨k,rfl⟩ : ∃ k, j=2*k := ⟨j/2,by omega⟩
      rw [even,odd]
      exact ⟨.play ..,fun eq => (first eq.symm k).symm⟩
    · obtain ⟨k,rfl⟩ : ∃ k, j=2*k+1 := ⟨j/2,by omega⟩
      rw [odd,show 2*k+1+1=2*(k+1) by omega,even]
      exact ⟨by rw [run.2]; exact .reply ..,fun eq => (second eq.symm k).symm⟩
  have win := won.wins (D.walk r x) (by simpa [walk,run.1] using init) legal
  have recurs (c) : Recurs (fun j => (D.walk r x j).1.val=c) ↔ Recurs (fun j => (r j).val=c) := by
    constructor
    · intro h k; obtain ⟨j,le,e⟩ := h (2*k); exact ⟨j/2,by omega,e⟩
    · intro h k; obtain ⟨j,le,e⟩ := h k; exact ⟨2*j,by omega,by simp [walk,e]⟩
  simpa only [ParityWin,recurs] using win

theorem solve [Inhabited X] [Inhabited Y] (side : Nat → Bool)
    (goal : (Nat → X) → (Nat → Y) → Prop)
    (reads : ∀ r x y, D.Run r x y → (goal x y ↔ ParityWin (fun q : D.Q => q.val) side false r)) :
    D.First goal ∨ D.Second goal := by
  classical
  obtain ⟨V,move,won,partition⟩ := positional_determinacy D.arena Prod.fst side
  by_cases h : V false (D.init,none)
  · have pick (q : D.Q) : ∃ x, move false (q,none)=(q,some x) := by
      have e := (won false).legal (q,none)
      generalize move false (q,none) = z at e ⊢
      cases e with | play _ x => exact ⟨x,rfl⟩
    left
    refine ⟨fun q => (pick q).choose,fun r y run => (reads _ _ _ run).mpr ?_⟩
    exact D.liftWin side false _ _ (won false) h _ _ _ run (fun _ k => (pick _).choose_spec) (by simp)
  · have pick (q : D.Q) (x : X) : ∃ y, move true (q,some x)=(D.step q x y,none) := by
      have e := (won true).legal (q,some x)
      generalize move true (q,some x) = z at e ⊢
      cases e with | reply _ _ y => exact ⟨y,rfl⟩
    right
    refine ⟨fun q x => (pick q x).choose,fun r x run g => ?_⟩
    have win := D.liftWin side true _ _ (won true) (Classical.byContradiction
      (fun no => h ((partition _).mpr no))) _ _ _ run (by simp)
      (fun _ k => by rw [run.2]; exact (pick _ _).choose_spec)
    exact Bool.noConfusion (parity_unique win ((reads _ _ _ run).mp g))
end Machine

theorem synthesis [Inhabited X] [Inhabited Y] (f : LTL) (lab : X → Y → Nat → Prop)
    (goal : (Nat → X) → (Nat → Y) → Prop)
    (spec : ∀ x y, f.holds (fun k => lab (x k) (y k)) 0 ↔ goal x y) :
    ∃ D : Machine X Y, D.First goal ∨ D.Second goal := by
  classical
  let width := letterWidth f
  let bits := fun x y => BitVec.ofBoolListLE ((List.range width).map (fun i => decide (lab x y i)))
  let code := fun x y => (bits x y).cast (show ((List.range width).map (fun i => decide (lab x y i))).length=width by simp)
  obtain ⟨N,ok⟩ := numbered_of_muller (ltlTable f width (Nat.le_refl _))
  let D : Machine X Y := ⟨N.extra+1,N.initial,fun q x y => N.step q (code x y)⟩
  refine ⟨D,D.solve N.winningSide goal ?_⟩
  intro r x y run
  let input := fun k => code (x k) (y k)
  have eq : r=N.run N.initial input := by
    funext k
    induction k with
    | zero => exact run.1
    | succ k ih => rw [run.2,ih]; rfl
  rw [eq,← spec,← ltlTable_correct f (Nat.le_refl _) input _ (by
    intro t j hj
    simp only [input,code,bits,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD]
    simp [width,hj]),← ok]
  exact N.good_iff_parity _
end ATLstar.Opt
