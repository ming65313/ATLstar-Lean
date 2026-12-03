import Std

-- This independent example checks the environment, not the ATL* proof.
example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  · exact hp
  · exact hq

example (n : Nat) : n + 0 = n := by
  simp

#eval ("Lean environment OK", 2 + 2)
