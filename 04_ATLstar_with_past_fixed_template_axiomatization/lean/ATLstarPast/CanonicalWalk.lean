import Std

/-! Scheduling all pending until-formulas on a single infinite walk (c2-3).
The graph supplies one finite route per pending obligation; a round services
the whole finite list. Rounds have positive length even when the list is empty. -/
namespace ATLstarPast.CanonicalWalk
universe u v
variable {V : Type u} {I : Type v}

structure Segment (edge : V → V → Prop) (s : V) where
  len : Nat
  vertex : Nat → V
  first : vertex 0 = s
  legal : ∀ j, j < len → edge (vertex j) (vertex (j+1))

namespace Segment
variable {edge : V → V → Prop} {s : V}
def join (a : Segment edge s) (b : Segment edge (a.vertex a.len)) : Segment edge s where
  len := a.len + b.len
  vertex j := if j < a.len then a.vertex j else b.vertex (j-a.len)
  first := by by_cases h : 0<a.len <;> simp_all [a.first,b.first]
  legal j h := by
    by_cases left : j<a.len
    · by_cases before : j+1<a.len
      · simpa [left,before] using a.legal j left
      · have eq : j+1=a.len := by omega
        simpa [left,before,eq,b.first] using a.legal j left
    · have rest : ¬ j+1<a.len := by omega
      simpa [left,rest,show j+1-a.len=j-a.len+1 by omega] using b.legal (j-a.len) (by omega)

theorem join_left (a : Segment edge s) (b : Segment edge (a.vertex a.len)) (j) (hj : j ≤ a.len) :
    (a.join b).vertex j = a.vertex j := by
  by_cases lt : j<a.len
  · simp [join,lt]
  · have eq : j=a.len := by omega
    simp [join,eq,b.first]

theorem join_right (a : Segment edge s) (b : Segment edge (a.vertex a.len)) (j) :
    (a.join b).vertex (a.len+j) = b.vertex j := by simp [join,show ¬ a.len+j<a.len by omega]

end Segment

private theorem tour (edge : V → V → Prop) (good : I → V → Prop)
    (serial : ∀ s, ∃ t, edge s t) (service : ∀ i s, ∃ a : Segment edge s, good i (a.vertex a.len))
    (tasks : List I) (s : V) : ∃ a : Segment edge s, 0<a.len ∧
      ∀ i ∈ tasks, ∃ j, j ≤ a.len ∧ good i (a.vertex j) := by
  induction tasks generalizing s with
  | nil =>
    obtain ⟨t,e⟩ := serial s
    refine ⟨⟨1,fun j => if j=0 then s else t,by simp,?_⟩,show 0 < 1 by decide,by simp⟩
    intro j hj
    have eq : j=0 := by omega
    simpa [eq] using e
  | cons i is ih =>
    obtain ⟨a,done⟩ := service i s
    obtain ⟨b,pos,others⟩ := ih (a.vertex a.len)
    refine ⟨a.join b,show 0<a.len+b.len by omega,?_⟩
    intro h mem
    rcases List.mem_cons.mp mem with rfl | hm
    · exact ⟨a.len,show a.len≤a.len+b.len by omega,(a.join_left b _ (Nat.le_refl _)) ▸ done⟩
    · obtain ⟨j,hj,hit⟩ := others h hm
      exact ⟨a.len+j,show a.len+j≤a.len+b.len by omega,(a.join_right b j) ▸ hit⟩

private def walk {edge : V → V → Prop} (block : ∀ s, Segment edge s) (positive : ∀ s, 0<(block s).len)
    (s : V) (k : Nat) : V :=
  if _h : k < (block s).len then (block s).vertex k else
    walk block positive ((block s).vertex (block s).len) (k-(block s).len)
termination_by k
decreasing_by have pos := positive s; omega

/-- A finite prefix followed by repetitions of a nonempty block. -/
def UltimatelyPeriodic (trace : Nat → V) : Prop :=
  ∃ first period, 0 < period ∧ ∀ j, first ≤ j → trace (j + period) = trace j

theorem UltimatelyPeriodic.map {trace : Nat → V} (h : UltimatelyPeriodic trace) (label : V → I) :
    UltimatelyPeriodic (fun t => label (trace t)) := by
  obtain ⟨first, period, positive, repeats⟩ := h
  exact ⟨first, period, positive, fun j hj => congrArg label (repeats j hj)⟩

theorem UltimatelyPeriodic.drop {trace : Nat → V} (h : UltimatelyPeriodic trace) (firstNew : Nat) :
    UltimatelyPeriodic (fun j => trace (firstNew + j)) := by
  obtain ⟨first, period, positive, repeats⟩ := h
  refine ⟨first, period, positive, fun j hj => ?_⟩
  change trace (firstNew + (j + period)) = trace (firstNew + j)
  rw [← Nat.add_assoc]
  exact repeats _ (by omega)

private theorem repeat_in_finite (pool : List V) (trace : Nat → V)
    (all : ∀ k, trace k ∈ pool) : ∃ i j, i < j ∧ trace i = trace j := by
  classical
  apply Classical.byContradiction
  intro no
  let segment := (List.range (pool.length + 1)).map trace
  have distinct : segment.Nodup := by
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj eq
    have hi' : i < (List.range (pool.length + 1)).length := by simpa [segment] using hi
    have hj' : j < (List.range (pool.length + 1)).length := by simpa [segment] using hj
    have positions : trace ((List.range (pool.length + 1))[i]'hi') =
        trace ((List.range (pool.length + 1))[j]'hj') := by
      simpa [segment, List.getElem_map] using eq
    rw [List.getElem_range, List.getElem_range] at positions
    by_cases same : i = j
    · exact same
    · by_cases order : i < j
      · exact (no ⟨i, j, order, positions⟩).elim
      · exact (no ⟨j, i, by omega, positions.symm⟩).elim
  have bounded := distinct.length_le_of_subset (fun x hx => by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    exact all k)
  simp [segment] at bounded
  omega


/-- Each requirement occurs arbitrarily far along the *same* infinite walk. -/
theorem fair_walk (edge : V → V → Prop) (tasks : List I) (good : I → V → Prop)
    (serial : ∀ s, ∃ t, edge s t) (service : ∀ i s, ∃ a : Segment edge s, good i (a.vertex a.len))
    (pool : List V) (full : ∀ v, v ∈ pool)
    (s : V) : ∃ path : Nat → V, path 0=s ∧ (∀ j, edge (path j) (path (j+1))) ∧
      (∀ i ∈ tasks, ∀ k, ∃ t, k≤t ∧ good i (path t)) ∧ UltimatelyPeriodic path := by
  classical
  let build := tour edge good serial service tasks
  let block t := (build t).choose
  have positive t : 0<(block t).len := (build t).choose_spec.1
  let f := walk block positive
  have zero t : f t 0=t := by rw [show f t 0 = _ from walk.eq_1 ..,dite_eq_left (positive t),(block t).first]
  have next (t : V) (j : Nat) :
      f t ((block t).len+j) = f ((block t).vertex (block t).len) j := by
    rw [show f t ((block t).len+j) = _ from walk.eq_1 ..,dite_eq_right (by omega)]
    simp [f]
  have within (t : V) (j : Nat) (hj : j ≤ (block t).len) : f t j = (block t).vertex j := by
    by_cases h : j < (block t).len
    · rw [show f t j = _ from walk.eq_1 ..,dite_eq_left h]
    · have eq : j=(block t).len+0 := by omega
      rw [eq,next,zero,Nat.add_zero]
  have legal (j : Nat) (t : V) : edge (f t j) (f t (j+1)) := by
    induction j using Nat.strongRecOn generalizing t with
    | ind j ih =>
      by_cases h : j<(block t).len
      · rw [within t j (by omega),within t (j+1) (by omega)]
        exact (block t).legal j h
      · let l := j-(block t).len
        have eq : j=(block t).len+l := by dsimp [l]; omega
        have pos := positive t
        have small : l<j := by dsimp [l]; omega
        rw [eq,Nat.add_assoc,next,next]
        exact ih l small _
  have eventual (i) (hi : i∈tasks) (k : Nat) (s : V) : ∃ t, k≤t ∧ good i (f s t) := by
    induction k using Nat.strongRecOn generalizing s with
    | ind k ih =>
      by_cases h : k=0
      · obtain ⟨j,hj,hg⟩ := (build s).choose_spec.2 i hi
        exact ⟨j,by omega,(within s j hj) ▸ hg⟩
      · let l := k-(block s).len
        have pos := positive s
        have small : l<k := by dsimp [l]; omega
        obtain ⟨j,hj,hg⟩ := ih l small ((block s).vertex (block s).len)
        exact ⟨(block s).len+j,by dsimp [l] at hj; omega,(next s j) ▸ hg⟩

  let entry : Nat → V := Nat.rec s (fun _ v => (block v).vertex (block v).len)
  let clock : Nat → Nat := Nat.rec 0 (fun i accumulated => accumulated + (block (entry i)).len)
  have boundary (i k : Nat) : f s (clock i + k) = f (entry i) k := by
    induction i generalizing k with
    | zero =>
      change f s (0 + k) = f s k
      rw [Nat.zero_add]
    | succ i ih =>
      change f s ((clock i + (block (entry i)).len) + k) =
        f ((block (entry i)).vertex (block (entry i)).len) k
      rw [Nat.add_assoc, ih, next]
  have increasing (i j : Nat) (ij : i < j) : clock i < clock j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have progresses := positive (entry j)
      change clock i < clock j + (block (entry j)).len
      by_cases eq : i = j
      · rw [eq]
        omega
      · have less := ih (by omega)
        omega
  obtain ⟨i, j, earlier, same⟩ := repeat_in_finite pool entry (fun k => full _)
  have ordered := increasing i j earlier
  refine ⟨f s, zero s, fun j => legal j s, (fun i hi k => eventual i hi k s), ?_⟩
  refine ⟨clock i, clock j - clock i, by omega, fun k hk => ?_⟩
  let offset := k - clock i
  have before : clock i + offset = k := by dsimp [offset]; omega
  have later : clock j + offset = k + (clock j - clock i) := by dsimp [offset]; omega
  rw [← later, boundary, ← before, boundary, same]



/-- Prepend a legal finite history without changing the fair tail. -/
theorem Segment.prepend {edge : V → V → Prop} {s : V} (a : Segment edge s)
    (tail : Nat → V) (starts : tail 0 = a.vertex a.len)
    (steps : ∀ j, edge (tail j) (tail (j + 1))) :
    ∃ path : Nat → V, path 0 = s ∧
      (∀ j, edge (path j) (path (j + 1))) ∧
      (∀ j, path (a.len + j) = tail j) ∧ ∀ j, j < a.len → path j = a.vertex j := by
  let path := fun j => if j < a.len then a.vertex j else tail (j - a.len)
  refine ⟨path, ?_, ?_, (fun j => ?_), fun j hj => ?_⟩
  · by_cases h : 0 < a.len
    · simp [path, h, a.first]
    · have eq : a.len = 0 := by omega
      simp [path, eq, starts, a.first]
  · intro j
    by_cases left : j < a.len
    · by_cases before : j + 1 < a.len
      · simpa [path, left, before] using a.legal j left
      · have eq : j + 1 = a.len := by omega
        simpa [path, left, before, eq, starts] using a.legal j left
    · have rest : ¬ j + 1 < a.len := by omega
      simpa [path, left, rest, show j + 1 - a.len = j - a.len + 1 by omega]
        using steps (j - a.len)
  · simp [path, show ¬ a.len + j < a.len by omega]
  · simp [path, hj]

inductive Reach (edge : V → V → Prop) (s : V) : V → Prop
  | start : Reach edge s s
  | step {t z} : Reach edge s t → edge t z → Reach edge s z

theorem Reach.prepend {edge : V → V → Prop} {s t q : V} (first : edge s t) (rest : Reach edge t q) :
    Reach edge s q := by
  induction rest with
  | start => exact .step .start first
  | step _ next ih => exact .step ih next

theorem Reach.route {edge : V → V → Prop} {s t : V} (h : Reach edge s t) :
    ∃ a : Segment edge s, a.vertex a.len = t := by
  induction h with
  | start => exact ⟨⟨0, fun _ => _, rfl, by simp⟩, rfl⟩
  | @step t z _ he ih =>
    obtain ⟨a, eq⟩ := ih
    let b : Segment edge (a.vertex a.len) :=
      ⟨1, fun j => if j = 0 then a.vertex a.len else z, by simp, by
        intro j hj
        have hj0 : j = 0 := by omega
        simpa [hj0, eq] using he⟩
    refine ⟨a.join b, ?_⟩
    exact (a.join_right b b.len).trans (show b.vertex b.len = z by simp [b])

end ATLstarPast.CanonicalWalk
