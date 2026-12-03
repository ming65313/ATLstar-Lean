import ATLstarTypeGame

/-! Apply positional determinacy to the manuscript's actual finite graph.
Either one choice of fine types works everywhere, or the responding player
has a nonempty closed set of coarse types and a spoiling response there. -/
namespace ATLstar.FineTypes.TypeContext
open Game Formula BooleanReasoning CanonicalTypes
variable {n m : Nat} (D : TypeContext n m)

abbrev roundWin (side : Nat → Bool) (p : Bool) :=
  ParityWin (fun v : D.Coarse => v.val.1.val) side p

def WinningSelection (side : Nat → Bool) :=
  ∃ choose : (v : D.Coarse) → D.Fine v, ∀ path : Nat → D.Coarse,
    (∀ k, D.edge (.inr ⟨path k,choose (path k)⟩) (.inl (path (k+1)))) →
    D.roundWin side false path

def SpoilingReplies (side : Nat → Bool) :=
  ∃ (J : D.Coarse → Prop) (reply : (v : D.Coarse) → D.Fine v → D.Coarse),
    (∃ v, J v) ∧
    (∀ v e, D.edge (.inr ⟨v,e⟩) (.inl (reply v e))) ∧
    (∀ v, J v → ∀ e, J (reply v e)) ∧
    ∀ path : Nat → D.Coarse, J (path 0) →
      (∀ k, ∃ e, reply (path k) e=path (k+1)) → D.roundWin side true path

private theorem from_rounds (side) (p) (V : D.Node → Prop) (move : D.Node → D.Node)
    (won : WinsOn D.arena p (ParityWin (fun v => (D.priority v).val) side p) V move)
    (path : Nat → D.Coarse) (e : (k : Nat) → D.Fine (path k)) (start : V (.inl (path 0)))
    (first : ∀ k, Step D.arena p move (.inl (path k)) (.inr ⟨path k,e k⟩))
    (second : ∀ k, Step D.arena p move (.inr ⟨path k,e k⟩) (.inl (path (k+1)))) :
    D.roundWin side p path := by
  apply (D.round_parity path e side p).mp
  apply won.wins
  · exact start
  · intro j
    by_cases even : j%2=0
    · obtain ⟨k,rfl⟩ : ∃ k, j=2*k := ⟨j/2,by omega⟩
      simpa only [interleave_even,interleave_odd] using first k
    · obtain ⟨k,rfl⟩ : ∃ k, j=2*k+1 := ⟨j/2,by omega⟩
      rw [show 2*k+1+1=2*(k+1) by omega,interleave_even,interleave_odd]
      exact second k

private theorem transport_fine {v w : D.Coarse} (h : v=w) (e : D.Fine w) :
    ∃ f : D.Fine v, (⟨w,e⟩ : Sigma D.Fine)=⟨v,f⟩ := by
  cases h
  exact ⟨e,rfl⟩

theorem selection_or_spoiler (side : Nat → Bool) : D.WinningSelection side ∨ D.SpoilingReplies side := by
  classical
  obtain ⟨V,move,won,partition⟩ := positional_determinacy D.arena D.priority side
  by_cases all : ∀ v : D.Coarse, V false (.inl v)
  · left
    have pick (v : D.Coarse) : ∃ e : D.Fine v, move false (.inl v)=.inr ⟨v,e⟩ := by
      have legal := (won false).legal (.inl v)
      cases h : move false (.inl v) with
      | inl w => rw [h] at legal; exact legal.elim
      | inr f =>
        obtain ⟨w,e⟩ := f
        rw [h] at legal
        have eq : v=w := legal
        obtain ⟨f,same⟩ := D.transport_fine eq e
        exact ⟨f,congrArg Sum.inr same⟩
    let choose := fun v => (pick v).choose
    refine ⟨choose,?_⟩
    intro path ok
    apply D.from_rounds side false _ _ (won false) path (fun k => choose (path k)) (all _)
    · exact fun k => ⟨rfl,fun _ => (pick (path k)).choose_spec.symm⟩
    · exact fun k => ⟨ok k,fun h => by contradiction⟩
  · right
    let J := fun v : D.Coarse => V true (.inl v)
    have someJ : ∃ v, J v := by
      apply Classical.byContradiction
      intro none
      exact all (fun v => (partition _).mpr (fun h => none ⟨v,h⟩))
    have pick (v : D.Coarse) (e : D.Fine v) :
        ∃ w : D.Coarse, move true (.inr ⟨v,e⟩)=.inl w := by
      have legal := (won true).legal (.inr ⟨v,e⟩)
      cases h : move true (.inr ⟨v,e⟩) with
      | inl w => exact ⟨w,rfl⟩
      | inr s => rw [h] at legal; exact legal.elim
    let reply := fun v e => (pick v e).choose
    have chosen (v e) := (pick v e).choose_spec
    have second (v e) : Step D.arena true (move true) (.inr ⟨v,e⟩) (.inl (reply v e)) := by
      rw [← chosen v e]
      exact ⟨(won true).legal _,fun _ => rfl⟩
    have first (v e) : Step D.arena true (move true) (.inl v) (.inr ⟨v,e⟩) :=
      ⟨rfl,fun h => by contradiction⟩
    refine ⟨J,reply,someJ,fun v e => (second v e).1,?_,?_⟩
    · exact fun v hv e => (won true).closed _ _ ((won true).closed _ _ hv (first v e)) (second v e)
    · intro path start follows
      let e := fun k => (follows k).choose
      apply D.from_rounds side true _ _ (won true) path e start (fun k => first _ _)
      intro k
      rw [← (follows k).choose_spec]
      exact second _ _

/-- Read off the one-step existential theorem for the concrete relation
chosen by a responding policy, eliminating the entire fine-type description. -/
theorem reply_formula (v : D.Coarse) (reply : D.Fine v → D.Coarse)
    (legal : ∀ e, D.edge (.inr ⟨v,e⟩) (.inl (reply e))) :
    Provable (imp (D.description v.val)
      (ex (orList ((D.fineList v).map (fun e => D.description (reply e).val))))) := by
  apply response_step D.names _ _ _ (D.update ..)
  intro d cube consistent
  let e : D.Fine v := ⟨d,cube,consistent⟩
  obtain ⟨a,ok,eq⟩ := legal e
  refine ⟨a,ok,?_⟩
  apply object_tautology
  intro val
  apply (eval_imp ..).mpr
  intro h
  apply (eval_orList ..).mpr
  refine ⟨_,List.mem_map.mpr ⟨e,D.fine_mem e,rfl⟩,?_⟩
  rw [← eq]
  exact h

end ATLstar.FineTypes.TypeContext
