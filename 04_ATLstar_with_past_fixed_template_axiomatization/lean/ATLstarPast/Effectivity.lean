import ATLstarPast.Syntax

/-! Equations (c-7.1) through (c-7.3). Abstract the four properties of a
fine type and recover its actual successor set on a finite universe of labels. -/
namespace ATLstarPast.Effectivity
universe u
variable {n : Nat} {V : Type u}

def FinitelyMany (V : Type u) : Prop :=
  ∃ (k : Nat) (enumerate : Fin k → V), ∀ v, ∃ i, enumerate i = v

abbrev Target (V : Type u) := V → Prop
def Included (X Y : Target V) := ∀ v, X v → Y v
def meet (X Y : Target V) : Target V := fun v => X v ∧ Y v
def whole : Target V := fun _ => True
def empty : Target V := fun _ => False
abbrev grand (n : Nat) : Coalition n := ~~~(0 : BitVec n)

structure Laws (G : Coalition n → Target V → Prop) : Prop where
  live : ∀ c, G c whole
  safe : ∀ c, ¬ G c empty
  up : ∀ c X Y, Included X Y → G c X → G c Y
  union : ∀ c e X Y, c &&& e = 0 → G c X → G e Y → G (c ||| e) (meet X Y)
  maximal : ∀ X, ¬ G 0 (fun v => ¬ X v) → G (grand n) X

variable {G : Coalition n → Target V → Prop}

def support (G : Coalition n → Target V → Prop) (v : V) :=
  ∀ X, G 0 X → X v

theorem coalition_mono (L : Laws G) {c e : Coalition n}
    (incl : ∀ i : Fin n, c.getLsbD i.val = true → e.getLsbD i.val = true)
    {X} (h : G c X) : G e X := by
  let extra := e &&& ~~~c
  have disjoint : c &&& extra = 0 := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp [extra]
    grind
  have cover : c ||| extra = e := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have edge := incl ⟨i,hi⟩
    change c[i] = true → e[i] = true at edge
    simp [extra]
    grind
  have both := L.union c extra X whole disjoint h (L.live extra)
  rw [cover] at both
  exact L.up _ _ X (fun _ h => h.1) both

private theorem has_point (L : Laws G) {c X} (h : G c X) : ∃ v, X v := by
  classical
  apply Classical.byContradiction
  intro no
  exact L.safe c (L.up c X empty (fun v hv => no ⟨v, hv⟩) h)

/-- A finite intersection suffices: for each point outside the support take
one empty-coalition target excluding it. -/
theorem support_enforceable (L : Laws G) (finite : FinitelyMany V) : G 0 (support G) := by
  classical
  obtain ⟨k, enumerate, onto⟩ := finite
  have reduce (xs : List V) : ∃ X, G 0 X ∧ ∀ v ∈ xs, X v → support G v := by
    induction xs with
    | nil => exact ⟨whole, L.live 0, by simp⟩
    | cons v vs ih =>
      obtain ⟨X, hX, cover⟩ := ih
      by_cases inSupport : support G v
      · refine ⟨X, hX, fun t ht hx => ?_⟩
        rcases List.mem_cons.mp ht with rfl | mem
        · exact inSupport
        · exact cover t mem hx
      · have counter : ∃ Y, G 0 Y ∧ ¬ Y v := by
          apply Classical.byContradiction
          intro no
          exact inSupport (fun Y hY => Classical.byContradiction (fun nv => no ⟨Y, hY, nv⟩))
        obtain ⟨Y, hY, excludes⟩ := counter
        refine ⟨meet X Y, ?_, fun t ht hx => ?_⟩
        · simpa using L.union 0 0 X Y (by simp) hX hY
        · rcases List.mem_cons.mp ht with rfl | mem
          · exact (excludes hx.2).elim
          · exact cover t mem hx.1
  obtain ⟨X, hX, all⟩ := reduce (List.ofFn enumerate)
  apply L.up 0 X _ _ hX
  intro v hv
  obtain ⟨i, rfl⟩ := onto v
  exact all _ (List.mem_ofFn.mpr ⟨i, rfl⟩) hv

theorem support_nonempty (L : Laws G) (finite : FinitelyMany V) : ∃ v, support G v :=
  has_point L (support_enforceable L finite)

theorem empty_coalition_iff (L : Laws G) (finite : FinitelyMany V) (X : Target V) :
    G 0 X ↔ Included (support G) X :=
  ⟨fun h _ hv => hv X h, fun h => L.up 0 _ X h (support_enforceable L finite)⟩

theorem restrict_to_support (L : Laws G) (finite : FinitelyMany V) (c : Coalition n)
    (X : Target V) : G c X ↔ G c (meet X (support G)) := by
  refine ⟨fun h => ?_, L.up c _ _ (fun _ hv => hv.1)⟩
  simpa using L.union c 0 _ _ (by simp) h (support_enforceable L finite)

theorem grand_coalition_iff (L : Laws G) (finite : FinitelyMany V) (X : Target V) :
    G (grand n) X ↔ ∃ v, X v ∧ support G v := by
  constructor
  · intro h
    exact has_point L ((restrict_to_support L finite _ _).mp h)
  · rintro ⟨v, hx, hs⟩
    exact L.maximal X (fun h => hs _ h hx)

end ATLstarPast.Effectivity


