import ATLstarMuller

/-! The finite aperiodic monoids and smaller local divisor of c4-1--c4-2.
The enumeration need not be irredundant. Filtering out the identity still
strictly decreases its length. -/
namespace ATLstar.Automata

def mulPower {Q : Type} (mul : Q → Q → Q) (one x : Q) : Nat → Q
  | 0 => one
  | k+1 => mul (mulPower mul one x k) x

structure MonoidTable where
  Elem : Type
  elems : List Elem
  full : ∀ x, x ∈ elems
  one : Elem
  mul : Elem → Elem → Elem
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  stable : ∀ x, ∃ k, 0<k ∧ mulPower mul one x k = mulPower mul one x (k+1)

namespace MonoidTable
variable (M : MonoidTable)
abbrev pow (x : M.Elem) := mulPower M.mul M.one x

theorem pow_succ_left (x) (k) : M.pow x (k+1) = M.mul x (M.pow x k) := by
  induction k with
  | zero => exact (M.one_mul x).trans (M.mul_one x).symm
  | succ k ih => exact (congrArg (fun y => M.mul y x) ih).trans (M.assoc ..)

def divides (d x : M.Elem) := (∃ a, M.mul a d=x) ∧ ∃ b, M.mul d b=x
abbrev Local (d : M.Elem) := {x // M.divides d x}

noncomputable def leftRep {d} (x : M.Local d) := Classical.choose x.property.1
noncomputable def rightRep {d} (x : M.Local d) := Classical.choose x.property.2

theorem left_eq {d} (x : M.Local d) : M.mul (M.leftRep x) d=x.val := Classical.choose_spec x.property.1
theorem right_eq {d} (x : M.Local d) : M.mul d (M.rightRep x)=x.val := Classical.choose_spec x.property.2

def center (d : M.Elem) : M.Local d := ⟨d,⟨M.one,M.one_mul d⟩,M.one,M.mul_one d⟩

noncomputable def localMul {d} (x y : M.Local d) : M.Local d := by
  refine ⟨M.mul x.val (M.rightRep y),⟨M.mul (M.leftRep x) (M.leftRep y),?_⟩,
    M.mul (M.rightRep x) (M.rightRep y),?_⟩
  · rw [M.assoc,M.left_eq,← M.right_eq y,← M.assoc,M.left_eq]
  · rw [← M.assoc,M.right_eq]

theorem local_mul_repr {d} (x y : M.Local d) {a b}
    (ha : M.mul a d=x.val) (hb : M.mul d b=y.val) :
    (M.localMul x y).val = M.mul (M.mul a d) b := by
  change M.mul x.val (M.rightRep y) = _
  rw [← ha,M.assoc,M.right_eq,← hb,M.assoc]

theorem local_pow {d} (x : M.Local d) (n) :
    (mulPower M.localMul (M.center d) x n).val = M.mul d (M.pow (M.rightRep x) n) := by
  induction n with
  | zero => exact (M.mul_one d).symm
  | succ n ih =>
    change M.mul (mulPower M.localMul (M.center d) x n).val (M.rightRep x) = _
    rw [ih,M.assoc]
    rfl

theorem identity_excluded {d} (hne : d≠M.one) : ¬ M.divides d M.one := by
  rintro ⟨_,z,hz⟩
  have cancel (n) : M.mul (M.pow d n) (M.pow z n) = M.one := by
    induction n with
    | zero => exact M.one_mul _
    | succ n ih =>
      rw [M.pow_succ_left z]
      change M.mul (M.mul (M.pow d n) d) (M.mul z (M.pow z n)) = _
      rw [M.assoc,← M.assoc d z,hz,M.one_mul,ih]
  obtain ⟨k,_,eq⟩ := M.stable d
  change M.pow d k = M.pow d (k+1) at eq
  have e := congrArg (fun x => M.mul x (M.pow z k)) eq
  change M.mul (M.pow d k) (M.pow z k)=M.mul (M.pow d (k+1)) (M.pow z k) at e
  rw [cancel,M.pow_succ_left,M.assoc,cancel,M.mul_one] at e
  exact hne e.symm

private noncomputable def localElems (d : M.Elem) : List (M.Local d) := by
  classical
  exact (M.elems.filter (fun x => decide (M.divides d x))).attach.map fun s =>
    ⟨s.val,by simpa using (List.mem_filter.mp s.property).2⟩

noncomputable def divisor (d : M.Elem) : MonoidTable where
  Elem := M.Local d
  elems := M.localElems d
  full := fun x => by
    classical
    unfold localElems
    apply List.mem_map.mpr
    exact ⟨⟨x.val,List.mem_filter.mpr ⟨M.full _,decide_eq_true x.property⟩⟩,List.mem_attach ..,rfl⟩
  one := M.center d
  mul := M.localMul
  assoc := fun x y z => by
    apply Subtype.ext
    change M.mul (M.mul x.val (M.rightRep y)) (M.rightRep z) =
      M.mul x.val (M.rightRep (M.localMul y z))
    rw [← M.left_eq x,M.assoc (M.leftRep x) d,M.right_eq,M.assoc,M.assoc,
      M.right_eq]
    rfl
  one_mul := fun x => Subtype.ext (M.right_eq x)
  mul_one := fun x => by
    apply Subtype.ext
    exact (M.local_mul_repr x (M.center d) (M.left_eq x) (M.mul_one d)).trans
      ((congrArg (fun t => M.mul t M.one) (M.left_eq x)).trans (M.mul_one x.val))
  stable := fun x => by
    obtain ⟨k,hk,eq⟩ := M.stable (M.rightRep x)
    exact ⟨k,hk,Subtype.ext ((M.local_pow x k).trans ((congrArg (M.mul d) eq).trans (M.local_pow x (k+1)).symm))⟩

theorem divisor_smaller {d} (h : d≠M.one) : (M.divisor d).elems.length < M.elems.length := by
  classical
  change (M.localElems d).length < _
  simp only [localElems,List.length_map,List.length_attach]
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨M.one,M.full _,by simp [M.identity_excluded h]⟩

/-- The letter corresponding to a complete gap between two delimiters. -/
def gap (d b : M.Elem) : M.Local d :=
  ⟨M.mul (M.mul d b) d,⟨M.mul d b,rfl⟩,M.mul b d,(M.assoc ..).symm⟩

theorem combine_gap {d} (x : M.Local d) (b : M.Elem) :
    (M.localMul x (M.gap d b)).val = M.mul (M.mul x.val b) d := by
  rw [M.local_mul_repr x _ (M.left_eq x) (M.assoc d b d).symm,M.left_eq,M.assoc]

end MonoidTable
end ATLstar.Automata
