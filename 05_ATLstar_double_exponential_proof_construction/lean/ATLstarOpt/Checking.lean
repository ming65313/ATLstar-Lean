import ATLstarOpt.Expansion
namespace ATLstar.Opt
open Formula
variable {n : Nat}
local notation "F" => Formula n

/-- Structural accounting for explicit certificates. Each identifier or
coalition comparison is one operation. Lists are sequential. An expansion
is charged for its entire output, even when validation fails early. -/
def lineSize (l : Line n) := 1 + dataSize l.rule + l.refs.length + nodes l.result
def certificateSize (ls : List (Line n)) (a : F) :=
  n + nodes a + ls.length + (ls.map lineSize).sum

/-- Charge a scan of the key list at every test or substitution site.
A witness pair is charged for both indexed lookups and all agents.
The formula traversal and the construction/comparison of expanded
syntax are accounted for separately in lineWork. -/
def sideWork : Instruction n → Nat
  | .us us a | .memory us a =>
      (us.length + (us.map fun u => nodes u.2).sum + nodes a) * (us.length+1)
  | .witness m R =>
      m*(m+1)*(n+m+1) + (dataSize (.witness m R))*(m+1)
  | r => dataSize r

def lineWork (prior : Nat) (l : Line n) :=
  lineSize l + l.refs.length*(prior+1) + sideWork l.rule + 2*treeWork (expand l.rule)

/-- Count all rows, including an unread suffix after a rejected line. -/
def visits (prior : Nat) : List (Line n) → Nat
  | [] => 0
  | l::ls => lineWork prior l + visits (prior+1) ls

def checkWork (ls : List (Line n)) (a : F) := nodes a + visits 0 ls
def perLine (k : Nat) :=
  k + k*(k+1) + (k*(k+1)*(k+k+1)+k*(k+1)) + 2*expansionBound k
def polynomial (k : Nat) := k+k*perLine k

theorem side_bound (r : Instruction n) (k) (hn : n ≤ k) (h : dataSize r ≤ k) :
    sideWork r ≤ k*(k+1)*(k+k+1)+k*(k+1) := by
  cases r with
  | us us a | memory us a =>
    apply Nat.le_trans _ (Nat.le_add_left ..)
    simp only [dataSize] at h
    exact Nat.mul_le_mul h (by omega)
  | witness m R =>
    have mk : m≤k := by simp only [dataSize] at h; omega
    exact Nat.add_le_add
      (Nat.mul_le_mul (Nat.mul_le_mul mk (by omega)) (by omega))
      (Nat.mul_le_mul h (by omega))
  | _ =>
    apply Nat.le_trans _ (Nat.le_add_left ..)
    apply Nat.le_trans h
    rw [Nat.mul_succ]; omega

theorem visits_bound (ls : List (Line n)) (prior k) (hn : n≤k)
    (hp : prior + ls.length ≤ k) (all : ∀ l∈ls,lineSize l ≤ k) :
    visits prior ls ≤ ls.length*perLine k := by
  induction ls generalizing prior with
  | nil => simp [visits]
  | cons l ls ih =>
    rw [List.length_cons] at hp
    rw [visits,List.length_cons,Nat.succ_mul,Nat.add_comm (ls.length*_)]
    apply Nat.add_le_add _ (ih (prior+1) (by omega) (fun x h => all x (List.mem_cons_of_mem _ h)))
    have sz := all l (by simp)
    have data : dataSize l.rule ≤ k := by unfold lineSize at sz; omega
    have refs : l.refs.length ≤ k := by unfold lineSize at sz; omega
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add sz (Nat.mul_le_mul refs (by omega)))
      (side_bound _ _ hn data)) (Nat.mul_le_mul_left _ (expansion_bound _ _ data))

theorem checker_polynomial (ls : List (Line n)) (a : F) :
    checkWork ls a ≤ polynomial (certificateSize ls a) := by
  let k := certificateSize ls a
  have eq : k = n + nodes a + ls.length + (ls.map lineSize).sum := rfl
  apply Nat.add_le_add (show nodes a≤k by omega)
  apply Nat.le_trans (visits_bound ls 0 k (by omega) (by omega) _)
  · exact Nat.mul_le_mul_right _ (by omega)
  · intro l h
    exact Nat.le_trans (sum_entry ls lineSize l h) (by omega)

end ATLstar.Opt
