import ATLstarPast.TemporalDerivations

/-! Finite signed descriptions and the syntactic next relation of c2-2.
Only consistent descriptions are vertices. Every finite disjunction in a
proof is an actual formula of the calculus. -/
namespace ATLstarPast.CanonicalTypes
open Expr BooleanReasoning TemporalDerivations
variable {n : Nat}
local notation "F" => Formula n

def Consistent (a : F) : Prop := ¬ Proves (neg a)

theorem Consistent.consequence {a b : F} (h : Consistent a) (implies : Proves (imp a b)) :
    Consistent b :=
  fun deny => h (fromTwo implies deny (by simp; grind))

def cubes : List F → List F
  | [] => [top]
  | a::rest => (cubes rest).flatMap fun d => [conj a d,conj (neg a) d]

theorem mem_cubes {a d : F} {S : List F} :
    d ∈ cubes (a::S) ↔ ∃ t ∈ cubes S, d=conj a t ∨ d=conj (neg a) t := by
  simp [cubes,List.mem_flatMap]

theorem cover (S : List F) : Proves (orList (cubes S)) := by
  classical
  apply tautology
  intro v
  apply (eval_orList ..).mpr
  induction S with
  | nil => exact ⟨top,by simp [cubes],eval_top v⟩
  | cons a S ih =>
    obtain ⟨d,mem,hd⟩ := ih
    by_cases h : eval v a
    · exact ⟨_,mem_cubes.mpr ⟨d,mem,Or.inl rfl⟩,⟨h,hd⟩⟩
    · exact ⟨_,mem_cubes.mpr ⟨d,mem,Or.inr rfl⟩,⟨h,hd⟩⟩

def Member (d a : F) := ∀ v, eval v d → eval v a
def Edge (d e : F) := Consistent (conj d (nextTime e))
abbrev Vertex (S : List F) := {d : F // d ∈ cubes S ∧ Consistent d}

private theorem agrees (S : List F) {d : F} (mem : d ∈ cubes S) {a} (ha : a ∈ S)
    (v w : F → Prop) (dv : eval v d) (dw : eval w d) : eval v a ↔ eval w a := by
  induction S generalizing d a with
  | nil => cases ha
  | cons b S ih =>
    obtain ⟨t,ht,eq | eq⟩ := mem_cubes.mp mem <;> subst d
    · rcases List.mem_cons.mp ha with rfl | rest
      · exact ⟨fun _ => dw.1,fun _ => dv.1⟩
      · exact ih ht rest dv.2 dw.2
    · rcases List.mem_cons.mp ha with rfl | rest
      · exact ⟨fun h => (dv.1 h).elim,fun h => (dw.1 h).elim⟩
      · exact ih ht rest dv.2 dw.2

theorem decides {S : List F} {d a : F} (hd : d∈cubes S) (ha : a∈S) (v : F → Prop)
    (dv : eval v d) : Member d a ↔ eval v a :=
  ⟨fun m => m v dv,fun yes w dw => (agrees S hd ha v w dv dw).mp yes⟩

/-- A consistent description can satisfy any finite list of already proven
constraints under one Boolean assignment. No semantic model is assumed. -/
theorem assignment {d : F} (consistent : Consistent d) (ps : List F)
    (proof : ∀ f ∈ ps, Proves f) : ∃ v, eval v d ∧ ∀ f ∈ ps, eval v f := by
  classical
  apply Classical.byContradiction
  intro none
  exact consistent (consequence ps (neg d) proof (fun v hp hd => none ⟨v,hd,hp⟩))

theorem cases_rule {fs : List F} {r : F} (all : Proves (orList fs))
    (each : ∀ f ∈ fs, Proves (imp f r)) : Proves r := by
  apply consequence (orList fs :: fs.map (fun f => imp f r))
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | mem
    · exact all
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mem
      exact each f hf
  · intro v h
    obtain ⟨f,hf,yes⟩ := (eval_orList v fs).mp (h _ (by simp))
    exact (eval_imp v f r).mp (h _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,hf,rfl⟩))) yes

theorem cases_left (fs : List F) (r : F) (each : ∀ f ∈ fs, Proves (imp f r)) :
    Proves (imp (orList fs) r) := by
  apply consequence (fs.map (fun f => imp f r))
  · intro b mem
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mem
    exact each f hf
  · intro v h
    apply (eval_imp ..).mpr
    intro any
    obtain ⟨f,hf,yes⟩ := (eval_orList v fs).mp any
    exact (eval_imp ..).mp (h _ (List.mem_map.mpr ⟨f,hf,rfl⟩)) yes

theorem edge_dest {d e : F} (h : Edge d e) : Consistent e := by
  intro no
  have forbids : Proves (neg (nextTime e)) := fromTwo (nextNot e) (necX no) (by simp only [eval_iffF,eval_neg]; exact fun _ eq => eq.mp)
  apply h
  exact fromOne forbids (by simp; grind)

/-- Equation (c-2.1) in its elimination form: if every compatible next
description entails r, then d entails Xr. -/
theorem next_region (S : List F) (d r : F)
    (inside : ∀ e ∈ cubes S, Edge d e → Proves (imp e r)) :
    Proves (imp d (nextTime r)) := by
  classical
  have all := (necX (cover S)).mp (next_orList (cubes S))
  apply cases_rule all
  intro f hf
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hf
  by_cases edge : Edge d e
  · exact fromOne (mapX (inside e he edge)) (by simp only [eval_imp]; grind)
  · have no : Proves (neg (conj d (nextTime e))) := Classical.byContradiction edge
    exact fromOne no (by simp; grind)

theorem serial {S : List F} (d : Vertex S) : ∃ e : Vertex S, Edge d.val e.val := by
  classical
  apply Classical.byContradiction
  intro none
  have closed := next_region S d.val bot (fun e he edge => (none ⟨⟨e,he,edge_dest edge⟩,edge⟩).elim)
  exact d.property.2 (fromTwo closed (nextFalse (n:=n)) (by simp; grind))

theorem choose_initial {a : F} (S : List F) (consistent : Consistent a) :
    ∃ d : Vertex S, Consistent (conj a d.val) := by
  classical
  apply Classical.byContradiction
  intro none
  apply consistent
  apply cases_rule (cover S)
  intro d hd
  by_cases common : Consistent (conj a d)
  · have consistentD : Consistent d := fun no => common (fromOne no (by simp; grind))
    exact (none ⟨⟨d,hd,consistentD⟩,common⟩).elim
  · exact fromOne (Classical.byContradiction common : Proves (neg (conj a d))) (by simp; grind)

/-- The sign of a formula at the target gives a next-time theorem at a source
which can have that description as its successor. -/
theorem transport {S : List F} (e : Vertex S) {a : F} (ha : a∈S) :
    ∃ law : F, Proves law ∧ ∀ v, eval v law → eval v (nextTime e.val) →
      (eval v (nextTime a) ↔ Member e.val a) := by
  classical
  by_cases yes : Member e.val a
  · have h : Proves (imp e.val a) := tautology _ (fun v => (eval_imp ..).mpr (yes v))
    exact ⟨_,mapX h,fun v law step => ⟨fun _ => yes,fun _ => (eval_imp ..).mp law step⟩⟩
  · have h : Proves (imp e.val (neg a)) := by
      apply tautology
      intro v
      exact (eval_imp ..).mpr (fun ev ha' => yes ((decides e.property.1 ha v ev).mpr ha'))
    have h' : Proves (imp (nextTime e.val) (neg (nextTime a))) :=
      fromTwo (mapX h) (nextNot a) (by simp only [eval_imp,eval_iffF,eval_neg]; grind)
    exact ⟨_,h',fun v law step => ⟨fun h => ((eval_imp ..).mp law step h).elim,fun h => (yes h).elim⟩⟩

end ATLstarPast.CanonicalTypes



