import ATLstarOpt.Size
namespace ATLstar.Opt
open Formula

def Cap (b x : Nat) := x ≤ 2^(2^b)
namespace Cap
variable {b x y k : Nat}

theorem lift (h : Cap b x) (le : b≤k) : Cap k x :=
  Nat.le_trans h (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) le))

theorem mul (a : Cap b x) (c : Cap b y) : Cap (b+1) (x*y) := by
  unfold Cap
  rw [Nat.pow_succ,Nat.mul_two,Nat.pow_add]
  exact Nat.mul_le_mul a c

theorem add (a : Cap b x) (c : Cap b y) : Cap (b+1) (x+y) := by
  have two : Cap b 2 := Nat.le_trans (Nat.le_refl (2^1)) (Nat.pow_le_pow_right (by decide) (Nat.two_pow_pos b))
  apply Nat.le_trans _ (mul (x:=2^(2^b)) (Nat.le_refl _) two)
  rw [Nat.mul_two]
  exact Nat.add_le_add a c

theorem small (le : x≤b) : Cap b x :=
  Nat.le_trans le (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.le_of_lt Nat.lt_two_pow_self))
end Cap

private theorem arithmetic (l m p r b : Nat)
    (hb : 40≤b) (hl : l≤b) (hm : m≤b) (hp : p≤b) (hr : r≤2^b) :
    let t := Problem.testSize l m
    let c := tableSize p r t
    Cap (b+24) (40+r*(2*c+16)+m*(2*l+2*c+20)+t+l) ∧
    Cap (b+24) (2+(m+m*m)*(4*c+10+1)) := by
  have r0 : Cap b r := Nat.le_trans hr (Nat.le_of_lt Nat.lt_two_pow_self)
  have rows : Cap (b+1) (2^(p+r)) := by
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.pow_succ,Nat.mul_two]
    have := Nat.lt_two_pow_self (n:=b)
    omega
  have t0 : Cap (b+6) (Problem.testSize l m) := by
    unfold Problem.testSize
    repeat' first | (apply Cap.small; omega) | apply Cap.mul | apply Cap.add
  have c0 : Cap (b+16) (tableSize p r (Problem.testSize l m)) := by
    unfold tableSize
    repeat' first | (apply Cap.small; omega) | (apply rows.lift; omega) | (apply r0.lift; omega) | (apply t0.lift; omega) | apply Cap.mul | apply Cap.add
  dsimp only
  constructor <;> repeat' first | (apply Cap.small; omega) | (apply c0.lift; omega) | (apply r0.lift; omega) | (apply t0.lift; omega) | apply Cap.mul | apply Cap.add

def exponent (l b : Nat) := overhead l + 2*l + b + 40

/-- A quantitative reduction, parametrized by the memory bound of the
supplied controller. Both formula trees and both spaces of linear types
are bounded before any pure LTL proof is generated. -/
theorem double_bound {n} (a : Formula n) (D : Machine (task a).X (Joint n (slots (allPaths a)).length))
    (g : D.Q → (task a).X → Joint n (slots (allPaths a)).length)
    (b : Nat) (size : Cap b D.size) :
    let xi := (task a).Xi D g
    let cp := comp ((task a).requests D g)
    let e := exponent (nodes (allPaths a)) b + 24
    Cap e (nodes xi) ∧ Cap e (nodes cp) ∧ Cap e (2^rank xi) ∧ Cap e (2^rank cp) := by
  let T := task a
  let l := nodes (allPaths a)
  let m := (slots (allPaths a)).length
  let B := exponent l b
  have h : T.small := fun i => sub_nodes (allPaths a) _ (List.getElem_mem i.isLt)
  have nm : m ≤ 2*l := (counts (allPaths a)).2.2
  have le : b≤B := by unfold B exponent; omega
  have hp : T.pool.length ≤ B := by
    have p : T.pool.length ≤ l+2*(m*(l+1)) := T.pool_bound h
    have := Nat.mul_le_mul nm (show l+1 ≤ l+3 by omega)
    unfold B exponent overhead
    omega
  have hr := Nat.le_trans (T.memory_bound D b size) (Nat.pow_le_pow_right (by decide) le)
  have ar := arithmetic l m T.pool.length (T.names D).length B
    (by unfold B exponent; omega) (by unfold B exponent; omega) (by unfold B exponent; omega) hp hr
  refine ⟨Nat.le_trans (T.xi_size D g h) ar.1,Nat.le_trans (T.comp_size D g h) ar.2,
    Cap.lift (type_count a D g b size) (by unfold exponent; omega),?_⟩
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.le_trans (T.comp_rank D g)
  apply Nat.le_trans _ (Nat.pow_le_pow_right (n:=2) (i:=B+1) (j:=B+24) (by decide) (by omega))
  rw [Nat.pow_succ,Nat.mul_two]
  exact Nat.add_le_add (Nat.le_trans hp (Nat.le_of_lt Nat.lt_two_pow_self)) hr

end ATLstar.Opt
