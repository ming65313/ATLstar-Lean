import ATLstarOpt.Checking
import ATLstarOpt.Reduction

namespace ATLstar.Opt
universe u

/-- Qualitative results, explicit output, and the checker traversal bound. -/
theorem mainTheorem (n : Nat) (hn : 0<n) (a : Formula n) :
    (Provable a ↔ Valid.{u} a) ∧
    (Provable a ↔ FiniteValid.{u} a) ∧
    (Provable a ↔ NormalLines a) ∧
    (∀ ls, checkWork ls a ≤ polynomial (certificateSize ls a)) ∧
    (match construct a with
    | .inl ls => checkLines ls a=true ∧ specials (ls.map Line.rule)=[.ws,.mf] ∧ Valid.{u} a
    | .inr H =>
      let M := (task a).model H.machine H.out
      M.IsFinite ∧ ∃ w : M.Path, w.val 0=H.init ∧ ¬ M.Holds a w 0) := by
  have claim := mainClaim.{u} n hn a
  exact ⟨claim.1,claim.2.1,claim.1.trans (lines_iff a),fun ls => checker_polynomial ls a,
    construct_correct a⟩

end ATLstar.Opt
