import ATLstarProjectedRun

/-! Recent appearances (c5-1). For each state h remember the set of states
visited strictly after the last h. At the next h this is precisely the
prefix of its latest-appearance order, with h added. -/
namespace ATLstar.Automata.Recency
variable {Q : Type}
abbrev Memory (Q : Type) := Q → Q → Bool

def observe [DecidableEq Q] (mem : Memory Q) (q : Q) : Memory Q :=
  fun h x => if h=q then false else decide (x=q) || mem h x

def sample [DecidableEq Q] (mem : Memory Q) (q x : Q) : Bool := decide (x=q) || mem q x

theorem observations_idempotent [DecidableEq Q] (xs : List Q) (mem : Memory Q) :
    xs.foldl observe (xs.foldl observe mem) = xs.foldl observe mem := by
  have unvisited (ys : List Q) (src : Memory Q) (h x) (off : h∉ys) :
      ys.foldl observe src h x=true ↔ x∈ys ∨ src h x=true := by
    induction ys generalizing src with
    | nil => simp
    | cons q ys ih =>
      simp only [List.mem_cons,not_or] at off
      rw [List.foldl_cons,ih _ off.2]
      simp [observe,off.1,List.mem_cons]
      grind
  have visited (ys : List Q) (a b : Memory Q) (h) (seen : h∈ys) :
      ys.foldl observe a h = ys.foldl observe b h := by
    have congrRow (zs : List Q) (s t : Memory Q) (eq : s h=t h) :
        zs.foldl observe s h=zs.foldl observe t h := by
      induction zs generalizing s t with
      | nil => exact eq
      | cons q zs ih => exact ih _ _ (by funext x; simp [observe,eq])
    induction ys generalizing a b with
    | nil => simp at seen
    | cons q ys ih =>
      rcases List.mem_cons.mp seen with eq | later
      · exact congrRow ys _ _ (by funext x; simp [observe,eq])
      · exact ih _ _ later
  funext h
  by_cases seen : h∈xs
  · exact visited xs _ _ h seen
  · funext x
    have a := unvisited xs (xs.foldl observe mem) h x seen
    have b := unvisited xs mem h x seen
    grind

section
variable [DecidableEq Q] (r : Nat → Q) (start : Memory Q)
def memoryAt : Nat → Memory Q
  | 0 => start
  | j+1 => observe (memoryAt j) (r j)

def seenAt (j : Nat) := sample (memoryAt r start j) (r j)

/-- A visit after the tail cutoff erases all older entries of that row. -/
private theorem row_safe {K l n} (tail : ∀ j, K≤j → Inf r (r j))
    (kl : K≤l) (ln : l<n) (x) (hx : memoryAt r start n (r l) x=true) : Inf r x := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (if r l=r n then false else decide (x=r n) || memoryAt r start n (r l) x)=true at hx
    by_cases hit : r l=r n
    · simp [hit] at hx
    · by_cases eq : x=r n
      · exact eq ▸ tail n (by omega)
      · have prev : memoryAt r start n (r l) x=true := by simpa [hit,eq] using hx
        apply ih _ prev
        by_cases same : l=n <;> simp_all <;> omega

private theorem row_contains {h x : Q} {l n} (lt : l<n) (hit : r l=x)
    (clear : ∀ j,l≤j → j<n → r j≠h) : memoryAt r start n h x=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have skip : h≠r n := Ne.symm (clear n (by omega) (by omega))
    change (if h=r n then false else decide (x=r n) || memoryAt r start n h x)=true
    by_cases same : l=n
    · subst n
      have ne : h≠x := hit ▸ skip
      simp [hit,ne]
    · simp [skip,ih (by omega) (fun j lo hi => clear j lo (by omega))]

omit [DecidableEq Q] in
private theorem cover_after (pool : List Q) (k : Nat) :
    ∃ b, k≤b ∧ ∀ q∈pool, Inf r q → ∃ j, k≤j ∧ j≤b ∧ r j=q := by
  induction pool with
  | nil => exact ⟨k,by omega,by simp⟩
  | cons q qs ih =>
    obtain ⟨b,kb,old⟩ := ih
    by_cases inf : Inf r q
    · obtain ⟨l,kl,eq⟩ := inf k
      refine ⟨max l b,by omega,?_⟩
      intro x mem hx
      rcases List.mem_cons.mp mem with rfl | hm
      · exact ⟨l,kl,by omega,eq⟩
      · obtain ⟨j,hj,le,eq⟩ := old x hm hx
        exact ⟨j,hj,by omega,eq⟩
    · exact ⟨b,kb,fun x hm hx => old x ((List.mem_cons.mp hm).resolve_left (fun eq => inf (eq ▸ hx))) hx⟩

theorem smallest {P : Nat → Prop} (h : ∃ j, P j) : ∃ j, P j ∧ ∀ k,k<j → ¬ P k := by
  obtain ⟨j,hj⟩ := h
  induction j using Nat.strongRecOn with
  | ind j ih =>
    classical
    by_cases prior : ∃ k, k<j ∧ P k
    · obtain ⟨k,lt,p⟩ := prior
      exact ih k lt p
    · exact ⟨j,hj,fun k lt p => prior ⟨k,lt,p⟩⟩

/-- Late samples are contained in the recurring set; cofinally many samples
contain every recurring state. Together these characterize maximal rank. -/
theorem recurring_samples (pool : List Q) (full : ∀ q, q∈pool) :
    (∃ K, ∀ j, K≤j → ∀ x, seenAt r start j x=true → Inf r x) ∧
    (∀ k, ∃ j, k≤j ∧ ∀ x, Inf r x → seenAt r start j x=true) := by
  classical
  obtain ⟨K,tail⟩ := (MarkProjection.eventual_iff pool full r (Inf r)).mpr (fun _ h => h)
  constructor
  · obtain ⟨b,kb,covered⟩ := cover_after r pool K
    refine ⟨b+1,fun j hj x hx => ?_⟩
    obtain ⟨l,kl,lb,eq⟩ := covered _ (full _) (tail j (by omega))
    by_cases same : x=r j
    · exact same ▸ tail j (by omega)
    · have entry : memoryAt r start j (r l) x=true := by simpa [seenAt,sample,same,eq] using hx
      exact row_safe r start tail kl (by omega) x entry
  · intro k
    let P := fun b => k≤b ∧ ∀ x∈pool, Inf r x → ∃ j,k≤j ∧ j≤b ∧ r j=x
    obtain ⟨b,⟨kb,covered⟩,minimal⟩ := smallest (P:=P) (cover_after r pool k)
    have fresh (l) (kl : k≤l) (lb : l<b) : r l≠r b := by
      intro eq
      apply minimal (b-1) (by omega)
      refine ⟨by omega,fun x mem inf => ?_⟩
      obtain ⟨j,kj,jb,ex⟩ := covered x mem inf
      by_cases endAt : j=b
      · exact ⟨l,kl,by omega,eq.trans (endAt ▸ ex)⟩
      · exact ⟨j,kj,by omega,ex⟩
    refine ⟨b,kb,fun x inf => ?_⟩
    by_cases eq : x=r b
    · simp [seenAt,sample,eq]
    · obtain ⟨j,kj,jb,hit⟩ := covered x (full x) inf
      have lt : j<b := by by_cases e : j=b <;> simp_all <;> omega
      have stored := row_contains r start lt hit (fun l jl lb => fresh l (by omega) lb)
      simp [seenAt,sample,stored]

end
end ATLstar.Automata.Recency
