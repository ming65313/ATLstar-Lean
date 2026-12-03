import ATLstarTransfinite

/-! A well-order of an arbitrary index set for merging positional dominions.
At a height, choose an index that has not appeared at any smaller height.
A tree with one branch for each index already chosen bounds all first choices. -/
namespace ATLstar.Game.Height
universe u
theorem lt_le {a b c : Height.{u}} (ab : a.Lt b) (bc : b.Le c) : a.Lt c := by
  cases b with
  | node I f =>
    cases c with
    | node J g =>
      obtain ⟨i, hi⟩ := ab
      obtain ⟨j, hj⟩ := bc i
      exact ⟨j, trans hi hj⟩

theorem irreflexive (a : Height.{u}) : ¬ a.Lt a := by
  induction a using wf.induction with
  | h a ih => exact fun cycle => ih a cycle cycle

theorem lt_implies_le {a b : Height.{u}} (h : a.Lt b) : a.Le b := by
  apply Classical.byContradiction
  intro no
  have ba := lt_of_not_le a b no
  have asym (t : Height.{u}) : ∀ z, t.Lt z → z.Lt t → False := by
    induction t using wf.induction with
    | h t ih => exact fun z tz zt => ih z zt t zt tz
  exact asym a b h ba

private noncomputable def fresh (I : Type u) (used : I → Prop) : Option I := by
  classical
  exact if h : ∃ i, ¬ used i then some h.choose else none

private theorem fresh_spec {I : Type u} {used : I → Prop} {i}
    (eq : fresh I used = some i) : ¬ used i := by
  classical
  unfold fresh at eq
  split at eq
  next h => exact Option.some.inj eq ▸ h.choose_spec
  next => contradiction

private noncomputable def pick (I : Type u) (r : Height.{u}) : Option I :=
  wf.fix (C := fun _ => Option I)
    (fun r previous => fresh I (fun i => ∃ t, ∃ h : t.Lt r, previous t h = some i)) r

private theorem pick_eq (I : Type u) (r : Height.{u}) :
    pick I r = fresh I (fun i => ∃ t, t.Lt r ∧ pick I t = some i) := by
  unfold pick
  rw [WellFounded.fix_eq]
  congr 1
  funext i
  exact propext ⟨fun ⟨t,h,eq⟩ => ⟨t,h,eq⟩, fun ⟨t,h,eq⟩ => ⟨t,h,eq⟩⟩

private theorem pick_congr (I : Type u) {r s : Height.{u}} (rs : r.Le s) (sr : s.Le r) :
    pick I r = pick I s := by
  rw [pick_eq I r, pick_eq I s]
  congr 1
  funext i
  apply propext
  exact ⟨fun ⟨t, h, eq⟩ => ⟨t, lt_le h rs, eq⟩, fun ⟨t,h,eq⟩ => ⟨t, lt_le h sr, eq⟩⟩

private theorem pick_surjective (I : Type u) (i : I) : ∃ r, pick I r = some i := by
  classical
  apply Classical.byContradiction
  intro missing
  let Seen := {j : I // ∃ r, pick I r = some j}
  let stage (j : Seen) := j.property.choose
  let big : Height.{u} := .node Seen stage
  have available : ∃ x : I, ¬ ∃ t, t.Lt big ∧ pick I t = some x :=
    ⟨i, fun ⟨t,_, eq⟩ => missing ⟨t,eq⟩⟩
  have selected : pick I big = some available.choose := by
    rw [pick_eq, fresh, dite_eq_left available]
  let j : Seen := ⟨available.choose, big, selected⟩
  have below : (stage j).Lt big := ⟨j, refl _⟩
  exact available.choose_spec ⟨stage j, below, j.property.choose_spec⟩

/-- A height assigned to each index; equivalent heights have the same index. -/
noncomputable def indexRank {I : Type u} (i : I) : Height.{u} := (pick_surjective I i).choose

theorem indexRank_separates {I : Type u} {i j : I}
    (ij : (indexRank i).Le (indexRank j)) (ji : (indexRank j).Le (indexRank i)) : i = j := by
  have eq := pick_congr I ij ji
  exact Option.some.inj ((pick_surjective I i).choose_spec.symm.trans (eq.trans (pick_surjective I j).choose_spec))

end ATLstar.Game.Height
