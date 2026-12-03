import ATLstarBooleanReasoning

/-! Object-system derivations for the finite canonical graph, c2-1 to c2-3. -/
namespace ATLstar.TemporalDerivations
open Formula BooleanReasoning Linear
variable {n : Nat}

theorem necG {a : Formula n} (h : Proven a) : Proven (always a) :=
  .necG h

theorem necX {a : Formula n} (h : Proven a) : Proven (nextTime a) := by
  have triple : Proven (conj a (conj (nextTime a) (nextTime (always a)))) := (necG h).mp (Hilbert.base .t5 (erase a) .bot .bot)
  apply fromOne triple
  intro v all
  exact all.2.1

theorem mapX {a b : Formula n} (h : Proven (imp a b)) :
    Proven (imp (nextTime a) (nextTime b)) :=
  (necX h).mp (Hilbert.base .t3 (erase a) (erase b) .bot)

theorem mapG {a b : Formula n} (h : Proven (imp a b)) :
    Proven (imp (always a) (always b)) :=
  (necG h).mp (Hilbert.base .t4 (erase a) (erase b) .bot)

private theorem liftTwo {a b c : Formula n} (h : Proven (imp a (imp b c))) :
    Proven (imp (nextTime a) (imp (nextTime b) (nextTime c))) := by
  apply fromTwo (mapX h) (show Proven (imp (nextTime (imp b c)) (imp (nextTime b) (nextTime c))) from Hilbert.base .t3 (erase b) (erase c) .bot)
  simp only [eval_imp]
  exact fun _ h₁ h₂ x => h₂ (h₁ x)

theorem nextNot (a : Formula n) : Proven (iffF (nextTime (neg a)) (neg (nextTime a))) :=
  .base .t2 (erase a) .bot .bot

theorem nextOr (a b : Formula n) :
    Proven (imp (nextTime (disj a b)) (disj (nextTime a) (nextTime b))) := by
  classical
  have deny : Proven (imp (neg a) (imp (neg b) (neg (disj a b)))) :=
    tautology _ (by simp; grind)
  let ps := [iffF (nextTime (neg a)) (neg (nextTime a)),
    iffF (nextTime (neg b)) (neg (nextTime b)),
    iffF (nextTime (neg (disj a b))) (neg (nextTime (disj a b))),
    imp (nextTime (neg a)) (imp (nextTime (neg b)) (nextTime (neg (disj a b))))]
  apply consequence ps
  · intro f hf
    simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact nextNot a
    · exact nextNot b
    · exact nextNot _
    · exact liftTwo deny
  · intro v h
    simp only [ps,List.forall_mem_cons,eval_iffF,eval_imp,eval_neg,eval_disj] at h ⊢
    grind

theorem nextFalse : Proven (neg (nextTime (bot : Formula n))) := by
  have ht : Proven (nextTime (neg (bot : Formula n))) := necX (a := neg bot) (.base .p4 .bot .bot .bot)
  apply fromTwo (nextNot (bot : Formula n)) ht
  simp only [eval_iffF,eval_neg]
  exact fun _ h => h.mp

theorem next_orList (fs : List (Formula n)) :
    Proven (imp (nextTime (orList fs)) (orList (fs.map nextTime))) := by
  induction fs with
  | nil =>
    apply fromOne (nextFalse (n:=n))
    simp [orList]
  | cons a fs ih =>
    cases fs with
    | nil => exact tautology _ (by simp [orList])
    | cons b bs =>
      apply fromTwo (nextOr a (orList (b::bs))) ih
      change ∀ v, eval v (imp (nextTime (disj a (orList (b::bs)))) _) →
        eval v (imp (nextTime (orList (b::bs))) (orList ((b::bs).map nextTime))) →
        eval v (imp (nextTime (disj a (orList (b::bs))))
          (disj (nextTime a) (orList ((b::bs).map nextTime))))
      simp only [eval_imp,eval_disj]
      grind

theorem refute_closed_until {r a b : Formula n}
    (closed : Proven (imp r (nextTime r))) (pending : Proven (imp r (untilF a b)))
    (never : Proven (imp r (neg b))) : Proven (neg r) := by
  have fixed : Proven (imp r (always r)) := (necG closed).mp (Hilbert.base .t6 (erase r) .bot .bot)
  have forced : Proven (imp r (eventually b)) := by
    apply fromTwo pending (show Proven (imp (untilF a b) (eventually b)) from .base .t8 (erase a) (erase b) .bot)
    simp only [eval_imp]
    exact fun _ h₁ h₂ x => h₂ (h₁ x)
  have absent : Proven (imp r (always (neg b))) := by
    apply fromTwo fixed (mapG never)
    simp only [eval_imp]
    exact fun _ h₁ h₂ x => h₂ (h₁ x)
  have pair : Proven (conj (imp r (always (neg b))) (imp r (eventually b))) :=
    fromTwo absent forced (fun _ x y => ⟨x,y⟩)
  apply fromTwo pair (show Proven (iffF (eventually (neg (neg b))) (eventually b)) from
    .base .t1 (erase b) .bot .bot)
  simp only [eval_conj,eval_imp,always,eval_neg,eval_iffF]
  exact fun _ h eq hr => (h.1 hr) (eq.mpr (h.2 hr))

end ATLstar.TemporalDerivations
