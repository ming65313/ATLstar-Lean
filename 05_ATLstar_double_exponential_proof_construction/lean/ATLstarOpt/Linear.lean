import ATLstarOpt.Calculus
import ATLstarStrategicGoal
import ATLstarFiniteConjunctions

namespace ATLstar.Opt
open Formula BooleanReasoning
variable {n : Nat}
local notation "F" => Formula n

def ordinary : Instruction n → Bool
  | .witness .. | .memory .. => false
  | _ => true

inductive Basic : F → Prop where
  | infer (r : Instruction n) (ps : List F) (a : F)
      (regular : ordinary r = true) (ok : expand r = some (ps,a))
      (prev : ∀ b ∈ ps, Basic b) : Basic a

theorem Basic.mp {a b : F} (p : Basic a) (q : Basic (imp a b)) : Basic b := by
  apply Basic.infer (.mp a b) [a,imp a b] b rfl rfl
  simpa using And.intro p q

theorem Basic.base {a b c f : F} {t : AxiomTag}
    (yes : allowed t=true) (ok : axiomInstance t a b c 0 0=some f) : Basic f :=
  .infer (.base t a b c) [] _ rfl (by simp only [expand,yes,↓reduceIte,ATLstar.expand,ok]; rfl) (by simp)

abbrev Trace (n : Nat) := Nat → Formula n → Prop

def lin (v : Trace n) : F → Nat → Prop
  | .bot, _ => False
  | .neg a, k => ¬ lin v a k
  | .conj a b, k => lin v a k ∧ lin v b k
  | .nextTime a, k => lin v a (k+1)
  | .untilF a b, k => ∃ j, k≤j ∧ lin v b j ∧ ∀ i, k≤i → i<j → lin v a i
  | a, k => v k a

@[simp] theorem lin_imp (v : Trace n) (a b : F) (k) :
    lin v (imp a b) k ↔ (lin v a k → lin v b k) := by
  simp only [imp,lin]; grind
@[simp] theorem lin_G (v : Trace n) (a : F) (k) :
    lin v (always a) k ↔ ∀ j,k≤j → lin v a j := by
  simp [always,eventually,top,lin]
@[simp] theorem lin_and (v : Trace n) (fs : List F) (k) :
    lin v (andList fs) k ↔ ∀ f ∈ fs,lin v f k := by
  induction fs with
  | nil => simp [andList,top,lin]
  | cons a fs ih =>
    cases fs with
    | nil => simp [andList]
    | cons b bs => rw [List.forall_mem_cons]; exact and_congr Iff.rfl ih
@[simp] theorem lin_or (v : Trace n) (fs : List F) (k) :
    lin v (orList fs) k ↔ ∃ f ∈ fs,lin v f k := by
  induction fs with
  | nil => simp [orList,lin]
  | cons a fs ih =>
    cases fs with
    | nil => simp [orList]
    | cons b bs =>
      change (¬ (¬ lin v a k ∧ ¬ lin v (orList (b::bs)) k)) ↔ _
      rw [ih]; simp only [List.mem_cons]; grind

open StrategicGoal
theorem skeleton_lin (pool : List F) (a : F) (v : Trace n) (w : LTL.Word)
    (eq : ∀ k b, b ∈ inputs a → (w k (pool.idxOf b) ↔ v k b)) (k : Nat) :
    (skeleton pool a).holds w k ↔ lin v a k := by
  induction a generalizing k with
  | atom | can => exact eq _ _ (by simp [inputs])
  | bot => rfl
  | neg _ ih => exact not_congr (ih eq k)
  | nextTime _ ih => exact ih eq _
  | conj a b ia ib | untilF a b ia ib =>
    have ha := ia (fun j f hf => eq j f (List.mem_append_left _ hf))
    have hb := ib (fun j f hf => eq j f (List.mem_append_right _ hf))
    simp only [skeleton,LTL.holds,lin,ha,hb]

theorem linear (a : F) (valid : ∀ v, lin v a 0) : Basic a := by
  let pool := inputs a
  let image := lookup pool
  have proof := LTL.Canonical.valid_at_zero_complete (skeleton pool a) (by
    intro w
    exact (skeleton_lin pool a (fun k f => w k (pool.idxOf f)) w (fun _ _ _ => Iff.rfl) 0).mpr
      (valid _))
  have lift (f : LTL) (p : Linear.Hilbert f) : Basic (f.embed.subst image) := by
    induction p with
    | base s x y z =>
      apply Basic.base (a:=x.embed.subst image) (b:=y.embed.subst image)
        (c:=z.embed.subst image) (t:=s.tag) <;> cases s <;> rfl
    | mp _ _ ih jh => exact ih.mp jh
    | @necG x _ ih =>
      exact .infer (.necG (x.embed.subst image)) [_] _ rfl rfl (by simpa using ih)
  exact (skeleton_correct pool a (fun _ h => h)).2 ▸ lift _ proof

theorem taut (a : F) (valid : ∀ v, eval v a) : Basic a := by
  apply linear
  intro v
  have e (f : F) : eval (fun b => lin v b 0) f ↔ lin v f 0 := by
    induction f with
    | neg _ ih => exact not_congr ih
    | conj _ _ ia ib => exact and_congr ia ib
    | _ => rfl
  exact (e a).mp (valid _)

end ATLstar.Opt
