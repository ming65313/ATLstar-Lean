import ATLstarPast.BooleanReasoning

/-! Object-system derivations for the finite canonical graph, c2-1 to c2-3. -/
namespace ATLstarPast.TemporalDerivations
open Expr BooleanReasoning Calculus
variable {n : Nat}

/-- Read a fixed future template by its position in the published list. -/
theorem inferFuture (index : Fin (futureRules n).length) (images : List (Formula n))
    (premises : ∀ p ∈ (futureRules n)[index.val].premises,
      Proves (Template.instantiate noStateHoles (pathImage images) p)) :
    Proves (Template.instantiate noStateHoles (pathImage images)
      (futureRules n)[index.val].conclusion) := by
  apply Derivable.infer _ _ _ _ premises
  have member : (futureRules n)[index.val] ∈ futureRules n := List.getElem_mem index.isLt
  simp [rules, member]

theorem inferPast (index : Fin (pastRules n).length) (images : List (Formula n))
    (premises : ∀ p ∈ (pastRules n)[index.val].premises,
      Proves (Template.instantiate noStateHoles (pathImage images) p)) :
    Proves (Template.instantiate noStateHoles (pathImage images)
      (pastRules n)[index.val].conclusion) := by
  apply Derivable.infer _ _ _ _ premises
  have member : (pastRules n)[index.val] ∈ pastRules n := List.getElem_mem index.isLt
  simp [rules, member]

theorem necG {a : Formula n} (h : Proves a) : Proves (always a) :=
  inferFuture ⟨8, by simp [futureRules]⟩ [a] (by simpa [futureRules, Template.instantiate, Expr.subst, pathImage] using h)

theorem necX {a : Formula n} (h : Proves a) : Proves (nextTime a) := by
  have triple : Proves (conj a (conj (nextTime a) (nextTime (always a)))) := (necG h).mp (inferFuture ⟨4, by simp [futureRules]⟩ [a] (by simp [futureRules, zeroPremise]))
  apply fromOne triple
  intro v all
  exact all.2.1

theorem mapX {a b : Formula n} (h : Proves (imp a b)) :
    Proves (imp (nextTime a) (nextTime b)) :=
  (necX h).mp (inferFuture ⟨2, by simp [futureRules]⟩ [a, b] (by simp [futureRules, zeroPremise]))

theorem mapG {a b : Formula n} (h : Proves (imp a b)) :
    Proves (imp (always a) (always b)) :=
  (necG h).mp (inferFuture ⟨3, by simp [futureRules]⟩ [a, b] (by simp [futureRules, zeroPremise]))

private theorem liftTwo {a b c : Formula n} (h : Proves (imp a (imp b c))) :
    Proves (imp (nextTime a) (imp (nextTime b) (nextTime c))) := by
  apply fromTwo (mapX h) (show Proves (imp (nextTime (imp b c)) (imp (nextTime b) (nextTime c))) from inferFuture ⟨2, by simp [futureRules]⟩ [b, c] (by simp [futureRules, zeroPremise]))
  simp only [eval_imp]
  exact fun _ h₁ h₂ x => h₂ (h₁ x)

theorem nextNot (a : Formula n) : Proves (iffF (nextTime (neg a)) (neg (nextTime a))) :=
  inferFuture ⟨1, by simp [futureRules]⟩ [a] (by simp [futureRules, zeroPremise])

theorem nextOr (a b : Formula n) :
    Proves (imp (nextTime (disj a b)) (disj (nextTime a) (nextTime b))) := by
  classical
  have deny : Proves (imp (neg a) (imp (neg b) (neg (disj a b)))) :=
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

theorem nextFalse : Proves (neg (nextTime (bot : Formula n))) := by
  have ht : Proves (nextTime (neg (bot : Formula n))) := necX (a := neg bot) (Propositional.Axiom.truth.proves)
  apply fromTwo (nextNot (bot : Formula n)) ht
  simp only [eval_iffF,eval_neg]
  exact fun _ h => h.mp

theorem next_orList (fs : List (Formula n)) :
    Proves (imp (nextTime (orList fs)) (orList (fs.map nextTime))) := by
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
    (closed : Proves (imp r (nextTime r))) (pending : Proves (imp r (untilF a b)))
    (never : Proves (imp r (neg b))) : Proves (neg r) := by
  have fixed : Proves (imp r (always r)) := (necG closed).mp (inferFuture ⟨5, by simp [futureRules]⟩ [r] (by simp [futureRules, zeroPremise]))
  have forced : Proves (imp r (eventually b)) := by
    apply fromTwo pending (show Proves (imp (untilF a b) (eventually b)) from inferFuture ⟨7, by simp [futureRules]⟩ [a, b] (by simp [futureRules, zeroPremise]))
    simp only [eval_imp]
    exact fun _ h₁ h₂ x => h₂ (h₁ x)
  have absent : Proves (imp r (always (neg b))) := by
    apply fromTwo fixed (mapG never)
    simp only [eval_imp]
    exact fun _ h₁ h₂ x => h₂ (h₁ x)
  have pair : Proves (conj (imp r (always (neg b))) (imp r (eventually b))) :=
    fromTwo absent forced (fun _ x y => ⟨x,y⟩)
  apply fromTwo pair (show Proves (iffF (eventually (neg (neg b))) (eventually b)) from
    inferFuture ⟨0, by simp [futureRules]⟩ [b] (by simp [futureRules, zeroPremise]))
  simp only [eval_conj,eval_imp,always,eval_neg,eval_iffF]
  exact fun _ h eq hr => (h.1 hr) (eq.mpr (h.2 hr))


theorem untilUnfold (a b : Formula n) :
    Proves (iffF (untilF a b) (disj b (conj a (nextTime (untilF a b))))) :=
  inferFuture ⟨6, by simp [futureRules]⟩ [a, b] (by simp [futureRules, zeroPremise])

theorem previousTop (a : Formula n) : Proves (imp (previous a) (previous top)) :=
  inferPast ⟨2, by simp [pastRules]⟩ [a] (by simp [pastRules, zeroPremise])

theorem previousNot (a : Formula n) :
    Proves (iffF (previous (neg a)) (conj (previous top) (neg (previous a)))) :=
  inferPast ⟨3, by simp [pastRules]⟩ [a] (by simp [pastRules, zeroPremise])

theorem nextPrevious (a : Formula n) : Proves (iffF (nextTime (previous a)) a) :=
  inferPast ⟨4, by simp [pastRules]⟩ [a] (by simp [pastRules, zeroPremise])

theorem previousNext (a : Formula n) :
    Proves (iffF (previous (nextTime a)) (conj (previous top) a)) :=
  inferPast ⟨5, by simp [pastRules]⟩ [a] (by simp [pastRules, zeroPremise])

theorem sinceUnfold (a b : Formula n) :
    Proves (iffF (since a b) (disj b (conj a (previous (since a b))))) :=
  inferPast ⟨6, by simp [pastRules]⟩ [a, b] (by simp [pastRules, zeroPremise])

theorem necH {a : Formula n} (h : Proves a) : Proves (historically a) :=
  inferPast ⟨9, by simp [pastRules]⟩ [a]
    (by simpa [pastRules, Template.instantiate, Expr.subst, pathImage] using h)

theorem mapH {a b : Formula n} (h : Proves (imp a b)) :
    Proves (imp (historically a) (historically b)) :=
  (necH h).mp (inferPast ⟨1, by simp [pastRules]⟩ [a, b] (by simp [pastRules, zeroPremise]))

theorem mapY {a b : Formula n} (h : Proves (imp a b)) :
    Proves (imp (previous a) (previous b)) := by
  have available : Proves (imp (previous top) (previous (imp a b))) :=
    inferPast ⟨10, by simp [pastRules]⟩ [imp a b]
      (by simpa [pastRules, Template.instantiate, Expr.subst, pathImage] using h)
  have normal : Proves (imp (previous (imp a b)) (imp (previous a) (previous b))) :=
    inferPast ⟨0, by simp [pastRules]⟩ [a, b] (by simp [pastRules, zeroPremise])
  apply consequence [imp (previous top) (previous (imp a b)), imp (previous (imp a b)) (imp (previous a) (previous b)), imp (previous a) (previous top)]
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact available
    · exact normal
    · exact previousTop a
  · simp only [List.forall_mem_cons, eval_imp, List.not_mem_nil, false_implies]
    grind


theorem refute_backward_closed {r : Formula n}
    (insidePast : Proves (imp r (previous top)))
    (forwardOutside : Proves (imp (neg r) (nextTime (neg r)))) :
    Proves (neg r) := by
  have back : Proves (imp r (previous r)) := by
    apply consequence [imp r (previous top),
      imp (previous (neg r)) (previous (nextTime (neg r))),
      iffF (previous (neg r)) (conj (previous top) (neg (previous r))),
      iffF (previous (nextTime (neg r))) (conj (previous top) (neg r))]
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact insidePast
      · exact mapY forwardOutside
      · exact previousNot _
      · exact previousNext _
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies,
        eval_imp, eval_iffF, eval_conj, eval_neg]
      grind
  have fixed : Proves (imp r (historically r)) :=
    (necH back).mp (inferPast ⟨7, by simp [pastRules]⟩ [r] (by simp [pastRules, zeroPremise]))
  have origin : Proves (since top (neg (previous (top : Formula n)))) :=
    inferPast ⟨8, by simp [pastRules]⟩ [] (by simp [pastRules, zeroPremise])
  apply consequence [imp r (historically r),
    imp (historically r) (historically (previous top)), since top (neg (previous top))]
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact fixed
    · exact mapH insidePast
    · exact origin
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies,
      eval_imp, historically, eval_neg]
    grind


theorem nextConj (a b : Formula n) :
    Proves (imp (conj (nextTime a) (nextTime b)) (nextTime (conj a b))) :=
  fromOne (liftTwo (Propositional.Axiom.both a b).proves) (by simp)

end ATLstarPast.TemporalDerivations







