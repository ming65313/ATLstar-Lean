import ATLstarMetatheory

/-! Syntactic consistency (types, c6-2). All inferences below build proofs
in the object calculus. They do not use semantic completeness or soundness. -/
namespace ATLstar
open Formula Propositional
variable {n : Nat}

/-- Consistency is defined by the absence of a finite proof of the negation. -/
def Consistent (f : Formula n) := ¬ Provable (neg f)


private def arr (a b : Skeleton) : Skeleton := .negation (.both a (.negation b))
private def dis (a b : Skeleton) : Skeleton := .negation (.both (.negation a) (.negation b))
private def images (a b d : Formula n) : Nat → Formula n
  | 0 => a
  | 1 => b
  | _ => d

theorem Provable.pair {a b : Formula n} (ha : Provable a) (hb : Provable b) : Provable (conj a b) :=
  hb.mp (ha.mp (.base .p6 a b bot 0 0 rfl))

theorem Consistent.consequence {a b : Formula n} (ha : Consistent a) (hab : Provable (imp a b)) :
    Consistent b := by
  intro hnb
  let x := Skeleton.letter 0
  let y := Skeleton.letter 1
  have contra : Provable (imp (imp a b) (imp (neg b) (neg a))) :=
    (arr (arr x y) (arr (.negation y) (.negation x))).provable_of_tautology
      (fun v => by cases hx : v 0 <;> cases hy : v 1 <;> simp [arr, x, y, Skeleton.eval, hx, hy])
      (images a b bot)
  exact ha (hnb.mp (hab.mp contra))

private theorem denyPair {a b : Formula n} (h : Provable (neg (conj a b))) :
    Provable (imp b (neg a)) := by
  let x := Skeleton.letter 0
  let y := Skeleton.letter 1
  exact h.mp ((arr (.negation (.both x y)) (arr y (.negation x))).provable_of_tautology
    (fun v => by cases hx : v 0 <;> cases hy : v 1 <;> simp [x, y, arr, Skeleton.eval, hx, hy])
    (images a b bot))

theorem Consistent.choose_disjunct {a : Formula n} (fs : List (Formula n))
    (h : Consistent (conj a (orList fs))) : ∃ b ∈ fs, Consistent (conj a b) := by
  classical
  induction fs with
  | nil =>
    have impossible : Provable (neg (conj a (bot : Formula n))) :=
      (Skeleton.negation (.both (.letter 0) .falsum)).provable_of_tautology
        (fun v => by simp [Skeleton.eval]) (images a bot bot)
    exact (h impossible).elim
  | cons b rest ih =>
    cases rest with
    | nil => exact ⟨b, by simp, h⟩
    | cons d ds =>
      by_cases hb : Consistent (conj a b)
      · exact ⟨b, by simp, hb⟩
      · have tail : Consistent (conj a (orList (d :: ds))) := by
          intro deny
          let x := Skeleton.letter 0
          let y := Skeleton.letter 1
          let z := Skeleton.letter 2
          have law := (arr (.negation (.both x y)) (arr (.negation (.both x z))
            (.negation (.both x (dis y z))))).provable_of_tautology
            (fun v => by cases hx : v 0 <;> cases hy : v 1 <;> cases hz : v 2 <;>
              simp [x, y, z, arr, dis, Skeleton.eval, hx, hy, hz])
            (images a b (orList (d::ds)))
          exact h (deny.mp ((Classical.byContradiction hb : Provable (neg (conj a b))).mp law))
        obtain ⟨x, member, consistent⟩ := ih tail
        exact ⟨x, List.mem_cons_of_mem _ member, consistent⟩

/-- Equation (c-6.5). The expansion equality packages precisely the rule's
freshness and state-formula checks for this invocation. -/
theorem Consistent.add_memory {a : Formula n} (updates : List (Nat × Formula n))
    (ok : memoryClause updates (neg a) =
      some ([imp (memoryCondition updates) (neg a)], neg a)) (h : Consistent a) :
    Consistent (conj a (memoryCondition updates)) := by
  intro deny
  apply h
  apply Provable.infer (.memory updates (neg a)) _ _ ok
  simpa using denyPair deny

/-- Equation (c-6.6). The certificate premise is an object-system proof.
The test that the premise and conclusion expand correctly uses witnessClause. -/
theorem Consistent.add_witness (d : WitnessData n) (a : Formula n)
    (inst : List (Nat × Formula n))
    (ok : witnessClause d (neg a) = some
      ([conj d.certificate (imp d.witnessCondition (neg a))], (neg a).replace inst))
    (cert : Provable d.certificate) (h : Consistent (a.replace inst)) :
    Consistent (conj a d.witnessCondition) := by
  intro deny
  apply h
  apply Provable.infer (.witness d (neg a)) _ _ ok
  simpa using cert.pair (denyPair deny)

end ATLstar
