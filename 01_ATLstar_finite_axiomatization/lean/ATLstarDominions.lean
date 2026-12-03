import ATLstarWellOrder

/-! Uniform positional strategies for unions of winning regions in a game
with a prefix-independent winning condition. -/
namespace ATLstar.Game
universe u
variable {V : Type u} (G : Arena V)
abbrev Condition (V : Type u) := (Nat → V) → Prop
def ShiftInvariant (W : Condition V) := ∀ path k, W (fun j => path (k+j)) ↔ W path

def Step (p : Bool) (pick : V → V) (v t : V) := G.edge v t ∧ (G.owner v = p → t = pick v)
structure WinsOn (p : Bool) (W : Condition V) (D : V → Prop) (pick : V → V) : Prop where
  legal : ∀ v, G.edge v (pick v)
  closed : ∀ v t, D v → Step G p pick v t → D t
  wins : ∀ path : Nat → V, D (path 0) → (∀ j, Step G p pick (path j) (path (j+1))) → W path

def Dominion (p : Bool) (W : Condition V) (D : V → Prop) := ∃ pick, WinsOn G p W D pick

theorem union_dominions {I : Type u} {p : Bool} {W : Condition V} (shift : ShiftInvariant W)
    (D : I → V → Prop) (localWin : ∀ i, Dominion G p W (D i)) :
    Dominion G p W (fun v => ∃ i, D i v) := by
  classical
  let member v := ∃ i, D i v
  let pick i := (localWin i).choose
  have spec i : WinsOn G p W (D i) (pick i) := (localWin i).choose_spec
  have best (v : V) (mem : member v) : ∃ i, D i v ∧
      ∀ j, D j v → (Height.indexRank i).Le (Height.indexRank j) := by
    obtain ⟨i, hi⟩ := mem
    let S (r : Height.{u}) := ∃ j, D j v ∧ Height.indexRank j = r
    obtain ⟨r, ⟨a, ha, eq⟩, min⟩ := Height.minimum S ⟨_, i, hi, rfl⟩
    exact ⟨a, ha, fun j hj => eq ▸ min _ ⟨j,hj,rfl⟩⟩
  let select v := if h : member v then pick (best v h).choose v else (G.serial v).choose
  have next {v t} (h : member v) (step : Step G p select v t) : D (best v h).choose t := by
    apply (spec _).closed v t (best v h).choose_spec.1
    exact ⟨step.1, fun own => by simpa [select,h] using step.2 own⟩
  refine ⟨select, ⟨fun v => ?_, fun v t h step => ⟨_, next h step⟩, fun path h0 edges => ?_⟩⟩
  · by_cases h : member v
    · simpa [select,h] using (spec (best v h).choose).legal v
    · simpa [select,h] using (G.serial v).choose_spec
  · have inside (j : Nat) : member (path j) := by
      induction j with
      | zero => exact h0
      | succ j ih => exact ⟨_, next ih (edges j)⟩
    let ix j := (best (path j) (inside j)).choose
    have monotone (j l : Nat) : (Height.indexRank (ix (j+l))).Le (Height.indexRank (ix j)) := by
      induction l with
      | zero => exact Height.refl _
      | succ l ih =>
        exact Height.trans ((best _ (inside (j+l+1))).choose_spec.2 _ (next (inside (j+l)) (edges _))) ih
    let used (r : Height.{u}) := ∃ j, Height.indexRank (ix j) = r
    obtain ⟨r, ⟨j, rfl⟩, min⟩ := Height.minimum used ⟨_, 0, rfl⟩
    have steady (l : Nat) : ix (j+l) = ix j :=
      Height.indexRank_separates (monotone j l) (min _ ⟨j+l,rfl⟩)
    apply (shift path j).mp
    apply (spec (ix j)).wins _ (best _ (inside j)).choose_spec.1
    intro l
    refine ⟨(edges (j+l)).1, fun owner => ?_⟩
    have eq : select (path (j+l)) = pick (ix j) (path (j+l)) := by
      change (if h : member _ then _ else _) = _
      rw [dite_eq_left (inside (j+l))]
      exact congrArg (fun i => pick i (path (j+l))) (steady l)
    exact ((edges _).2 owner).trans eq

def WinningRegion (p : Bool) (W : Condition V) (v : V) := ∃ D, Dominion G p W D ∧ D v

theorem winning_dominion (p : Bool) (W : Condition V) (shift : ShiftInvariant W) :
    Dominion G p W (WinningRegion G p W) := by
  let I := {D : V → Prop // Dominion G p W D}
  have all := union_dominions G shift (fun i : I => i.val) (fun i => i.property)
  have eq : (fun v => ∃ i : I, i.val v) = WinningRegion G p W := by
    funext v
    exact propext ⟨fun ⟨i, hi⟩ => ⟨i.val,i.property,hi⟩, fun ⟨D,h,mem⟩ => ⟨⟨D,h⟩,mem⟩⟩
  exact eq ▸ all

theorem attract_dominion {D : V → Prop} {p : Bool} {W : Condition V} (shift : ShiftInvariant W)
    (d : Dominion G p W D) : Dominion G p W (Attr G p D) := by
  classical
  obtain ⟨hold, inside⟩ := d
  obtain ⟨reach, legal, closed, hits⟩ := attr_positional_closed G p D
  let select v := if D v then hold v else reach v
  have keep {v t} (hv : D v) (step : Step G p select v t) : Step G p hold v t :=
    ⟨step.1, fun own => by simpa [select,hv] using step.2 own⟩
  refine ⟨select, ⟨fun v => ?_, fun v t mem step => ?_, fun path start steps => ?_⟩⟩
  · by_cases h : D v <;> simp [select,h,inside.legal,legal]
  · by_cases h : D v
    · exact .target (inside.closed v t h (keep h step))
    · exact closed v t mem h step.1 (fun own => by simpa [select,h] using step.2 own)
  · have visit : ∃ j, D (path j) := by
      apply Classical.byContradiction
      intro miss
      apply miss (hits path (fun j => (steps j).1) _ start)
      intro j own
      have h : ¬ D (path j) := fun mem => miss ⟨j,mem⟩
      simpa [select,h] using (steps j).2 own
    obtain ⟨j,hj⟩ := visit
    have stay (l : Nat) : D (path (j+l)) := by
      induction l with
      | zero => exact hj
      | succ l ih => exact inside.closed _ _ ih (keep ih (steps (j+l)))
    exact (shift path j).mp (inside.wins _ hj (fun l => keep (stay l) (steps (j+l))))

theorem winning_attr {p : Bool} {W : Condition V} (shift : ShiftInvariant W) {v} :
    Attr G p (WinningRegion G p W) v ↔ WinningRegion G p W v :=
  ⟨fun h => ⟨_, attract_dominion G shift (winning_dominion G p W shift),h⟩, Attr.target⟩

end ATLstar.Game
