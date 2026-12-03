import ATLstarDominions

/-! Restricting an arena and lifting positional strategies out of a subgame. -/
namespace ATLstar.Game
universe u
variable {V : Type u} (G : Arena V)

def Viable (K : V → Prop) := ∀ v, K v → ∃ t, G.edge v t ∧ K t

def subgame {K : V → Prop} (viable : Viable G K) : Arena {v // K v} where
  owner := fun v => G.owner v.val
  edge := fun v t => G.edge v.val t.val
  serial := fun v => by
    obtain ⟨t, e, ht⟩ := viable _ v.property
    exact ⟨⟨t,ht⟩,e⟩

def restrictW {K : V → Prop} (W : Condition V) : Condition {v // K v} :=
  fun path => W (fun j => (path j).val)

theorem outside_viable {p : Bool} {W : Condition V} (shift : ShiftInvariant W) :
    Viable G (fun v => ¬ WinningRegion G p W v) := by
  intro v out
  have off : ¬ Attr G p (WinningRegion G p W) v := fun h => out ((winning_attr G shift).mp h)
  obtain ⟨t,e,ht⟩ := complement_serial G p _ off
  exact ⟨t,e,fun h => ht (.target h)⟩

theorem outside_stays {p : Bool} {W : Condition V} (shift : ShiftInvariant W)
    {v t} (out : ¬ WinningRegion G p W v) (owner : G.owner v = p) (edge : G.edge v t) :
    ¬ WinningRegion G p W t := by
  intro target
  apply out ((winning_attr G shift).mp (.own owner edge (.target target)))

/-- In a trap for the opponent, a subgame dominion is already a dominion in
the ambient game. The strategy is extended arbitrarily away from its region. -/
theorem lift_trap {K : V → Prop} (viable : Viable G K) {p : Bool} {W : Condition V}
    (trap : ∀ v t, K v → G.owner v ≠ p → G.edge v t → K t)
    {D : {v // K v} → Prop} (sub : Dominion (subgame G viable) p (restrictW W) D) :
    Dominion G p W (fun v => ∃ h : K v, D ⟨v,h⟩) := by
  classical
  obtain ⟨localPick,spec⟩ := sub
  let pick v := if h : K v then (localPick ⟨v,h⟩).val else (G.serial v).choose
  have stay {v t} (hv : K v) (step : Step G p pick v t) : K t := by
    by_cases own : G.owner v = p
    · rw [step.2 own]
      simpa [pick,hv] using (localPick ⟨v,hv⟩).property
    · exact trap v t hv own step.1
  have inside {v t} (hv : K v) (ht : K t) (step : Step G p pick v t) :
      Step (subgame G viable) p localPick ⟨v,hv⟩ ⟨t,ht⟩ := by
    exact ⟨step.1, fun own => Subtype.ext (by simpa [pick,hv] using step.2 own)⟩
  refine ⟨pick, ⟨fun v => ?_, fun v t ⟨hv,hd⟩ step => ?_, fun path ⟨h0,hd⟩ steps => ?_⟩⟩
  · by_cases hv : K v
    · simpa [pick,hv,subgame] using spec.legal ⟨v,hv⟩
    · simpa [pick,hv] using (G.serial v).choose_spec
  · exact ⟨stay hv step, spec.closed _ _ hd (inside hv (stay hv step) step)⟩
  · have all (j) : K (path j) := by
      induction j with | zero => exact h0 | succ j ih => exact stay ih (steps j)
    exact spec.wins (fun j => ⟨path j,all j⟩) hd (fun j => inside (all j) (all (j+1)) (steps j))

/-- Opponent exits from the subgame land in a region already won by p. Once
the combined strategy enters that region it uses the original winning moves. -/
theorem lift_with_exit {A : V → Prop} (viable : Viable G (fun v => ¬ A v)) {p : Bool}
    {W : Condition V} (shift : ShiftInvariant W) (won : Dominion G p W A)
    {D : {v // ¬ A v} → Prop} (sub : Dominion (subgame G viable) p (restrictW W) D) :
    Dominion G p W (fun v => A v ∨ ∃ h : ¬ A v, D ⟨v,h⟩) := by
  classical
  obtain ⟨hold,base⟩ := won
  obtain ⟨localPick,spec⟩ := sub
  let pick v := if h : A v then hold v else (localPick ⟨v,h⟩).val
  have inA {v t} (hv : A v) (e : Step G p pick v t) : Step G p hold v t :=
    ⟨e.1, fun own => by simpa [pick,hv] using e.2 own⟩
  have outside {v t} (hv : ¬ A v) (ht : ¬ A t) (e : Step G p pick v t) :
      Step (subgame G viable) p localPick ⟨v,hv⟩ ⟨t,ht⟩ :=
    ⟨e.1, fun own => Subtype.ext (by simpa [pick,hv] using e.2 own)⟩
  refine ⟨pick, ⟨fun v => ?_, fun v t hv step => ?_, fun path start steps => ?_⟩⟩
  · by_cases h : A v
    · simpa [pick,h] using base.legal v
    · simpa [pick,h,subgame] using spec.legal ⟨v,h⟩
  · rcases hv with h | ⟨out,hd⟩
    · exact Or.inl (base.closed _ _ h (inA h step))
    · by_cases enters : A t
      · exact Or.inl enters
      · exact Or.inr ⟨enters,spec.closed _ _ hd (outside out enters step)⟩
  · by_cases visits : ∃ j, A (path j)
    · obtain ⟨j,hj⟩ := visits
      have stay (l : Nat) : A (path (j+l)) := by
        induction l with
        | zero => exact hj
        | succ l ih => exact base.closed _ _ ih (inA ih (steps (j+l)))
      exact (shift path j).mp (base.wins _ hj (fun l => inA (stay l) (steps (j+l))))
    · have off (j) : ¬ A (path j) := fun h => visits ⟨j,h⟩
      obtain ⟨_, hd⟩ := start.resolve_left (off 0)
      exact spec.wins (fun j => ⟨path j,off j⟩) hd (fun j => outside (off j) (off (j+1)) (steps j))

theorem no_wins_outside {p : Bool} {W : Condition V} (shift : ShiftInvariant W)
    (v : {v // ¬ WinningRegion G p W v}) :
    ¬ WinningRegion (subgame G (outside_viable G shift)) p (restrictW W) v := by
  rintro ⟨D,dom,mem⟩
  apply v.property
  exact ⟨_, lift_with_exit G (outside_viable G shift) shift (winning_dominion G p W shift) dom,
    Or.inr ⟨v.property,mem⟩⟩

end ATLstar.Game
