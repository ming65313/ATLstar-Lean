import ATLstarMuller

/-! Ordered lists of single-mark attempts. Scanning retains the first
occurrence. The rank of a surviving value never increases after a transition. -/
namespace ATLstar.Automata
namespace Ordered
variable {Q R : Type} [DecidableEq Q] [DecidableEq R]

def push (xs : List Q) (q : Q) := if q ∈ xs then xs else xs ++ [q]
def scan (xs ys : List Q) := ys.foldl push xs
def uniq (xs : List Q) := scan [] xs

@[simp] theorem mem_push {xs : List Q} {q r : Q} : r ∈ push xs q ↔ r ∈ xs ∨ r=q := by
  by_cases h : q ∈ xs <;> simp [push,h] <;> grind

@[simp] theorem scan_append (xs ys zs : List Q) :
    scan xs (ys ++ zs) = scan (scan xs ys) zs := List.foldl_append ..

@[simp] theorem mem_scan {xs ys : List Q} {q : Q} :
    q ∈ scan xs ys ↔ q ∈ xs ∨ q ∈ ys := by
  induction ys generalizing xs with
  | nil => simp [scan]
  | cons y ys ih =>
    change q ∈ scan (push xs y) ys ↔ _
    simp only [ih,mem_push,List.mem_cons]
    grind

@[simp] theorem mem_uniq {xs : List Q} {q : Q} : q ∈ uniq xs ↔ q ∈ xs := by simp [uniq]

theorem nodup_scan {xs : List Q} (h : xs.Nodup) (ys : List Q) : (scan xs ys).Nodup := by
  induction ys generalizing xs with
  | nil => exact h
  | cons y ys ih =>
    apply ih
    by_cases hy : y ∈ xs <;> simp [push,hy,h,List.nodup_append] <;> grind

theorem nodup_uniq (xs : List Q) : (uniq xs).Nodup := nodup_scan (by simp) xs

theorem scan_map_scan (f : Q → R) (out xs ys) :
    scan out ((scan xs ys).map f) = scan out ((xs ++ ys).map f) := by
  induction ys generalizing xs out with
  | nil => simp [scan]
  | cons y ys ih =>
    change scan out ((scan (push xs y) ys).map f) = _
    rw [ih]
    simp only [List.map_append,scan_append,List.map_cons]
    change scan (scan out ((push xs y).map f)) (ys.map f) =
      scan (push (scan out (xs.map f)) (f y)) (ys.map f)
    congr 1
    by_cases h : y ∈ xs
    · have mem : f y ∈ scan out (xs.map f) := mem_scan.mpr (Or.inr (List.mem_map.mpr ⟨y,h,rfl⟩))
      simp [push,h,mem]
    · simp only [push,h,↓reduceIte,List.map_append,List.map_singleton,scan_append]
      rfl

theorem uniq_map_append (f : Q → R) (xs : List Q) (tail : List R) :
    uniq ((uniq xs).map f ++ tail) = uniq (xs.map f ++ tail) := by
  unfold uniq
  simp only [scan_append,scan_map_scan,List.nil_append]

theorem scan_skip (xs ys : List Q) (h : ∀ q ∈ ys, q ∈ xs) : scan xs ys = xs := by
  induction ys with
  | nil => rfl
  | cons q qs ih =>
    change scan (push xs q) qs = _
    rw [show push xs q=xs by simp [push,h q (by simp)]]
    exact ih (fun a ha => h a (by simp [ha]))

theorem uniq_duplicate_block (xs ys zs : List Q) (h : ∀ q ∈ ys, q ∈ xs) :
    uniq (xs ++ ys ++ zs) = uniq (xs ++ zs) := by
  simp only [uniq,scan_append]
  rw [scan_skip _ _ (fun q hq => mem_scan.mpr (Or.inr (h q hq)))]

theorem scan_extends (xs ys : List Q) : ∃ tail, scan xs ys = xs ++ tail := by
  induction ys generalizing xs with
  | nil => exact ⟨[],by simp [scan]⟩
  | cons y ys ih =>
    obtain ⟨tail,ht⟩ := ih (push xs y)
    change ∃ _, scan (push xs y) ys = _
    by_cases h : y∈xs
    · exact ⟨tail,by simpa [push,h] using ht⟩
    · exact ⟨y::tail,by simpa [push,h,List.append_assoc] using ht⟩

theorem length_scan (xs ys : List Q) : (scan xs ys).length ≤ xs.length+ys.length := by
  induction ys generalizing xs with
  | nil => simp [scan]
  | cons y ys ih =>
    have := ih (push xs y)
    change (scan (push xs y) ys).length ≤ _
    have size : (push xs y).length ≤ xs.length+1 := by unfold push; split <;> simp
    simp only [List.length_cons]
    omega

/-- Reading earlier candidates can only decrease the old rank. -/
theorem rank_bound (xs : List Q) (q : Q) (suffix : List Q) :
    (uniq (xs ++ q :: suffix)).idxOf q ≤ xs.length := by
  let head := push (uniq xs) q
  have member : q ∈ head := mem_push.mpr (Or.inr rfl)
  obtain ⟨tail,ht⟩ := scan_extends head suffix
  have eq : uniq (xs ++ q :: suffix) = head ++ tail := by
    unfold uniq
    rw [scan_append]
    exact ht
  have bound := length_scan ([] : List Q) xs
  have smaller := List.idxOf_lt_length_of_mem member
  have maxlen : head.length ≤ (uniq xs).length+1 := by
    dsimp [head,push]; split <;> simp
  rw [eq,List.idxOf_append]
  simp only [member,↓reduceIte]
  change (uniq xs).length ≤ 0+xs.length at bound
  omega

end Ordered

variable {Q : Type}
/-- Enumerate all lists of length at most the bound, including the empty list. -/
def boundedLists (pool : List Q) : Nat → List (List Q)
  | 0 => [[]]
  | n+1 => [] :: pool.flatMap (fun q => (boundedLists pool n).map (q :: ·))

theorem boundedLists_full (pool : List Q) (full : ∀ q, q ∈ pool) (n) (xs : List Q)
    (h : xs.length ≤ n) : xs ∈ boundedLists pool n := by
  induction n generalizing xs with
  | zero => cases xs <;> simp_all [boundedLists]
  | succ n ih =>
    cases xs with
    | nil => simp [boundedLists]
    | cons x xs =>
      apply List.mem_cons_of_mem
      exact List.mem_flatMap.mpr ⟨x,full x,List.mem_map.mpr ⟨xs,ih xs (by simpa using h),rfl⟩⟩


end ATLstar.Automata
