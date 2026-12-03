import ATLstarRecentVisits
import ATLstarTransitionMonoid

/-! The deterministic latest-appearance monitor used to number states in
c5-1. The sample stored after a step is the set used to assign its rank. -/
namespace ATLstar.Automata.Recency
variable {A Q R : Type}

abbrev Record (Q : Type) := Q × Memory Q × (Q → Bool)

def advance [DecidableEq Q] (step : Q → A → Q) (s : Record Q) (a : A) : Record Q :=
  (step s.1 a,observe s.2.1 s.1,sample s.2.1 s.1)

private def visits (step : Q → A → Q) : List A → Q → List Q
  | [],_ => []
  | a::u,q => q :: visits step u (step q a)

theorem monitor_stable [DecidableEq Q] (step : Q → A → Q) (ap : Aperiodic step) :
    Aperiodic (advance step) := by
  intro u ne
  let f := fun q => u.foldl step q
  let g := fun s => u.foldl (advance step) s
  obtain ⟨k,hk,eq⟩ := ap u ne
  have block (v : List A) (s : Record Q) :
      (v.foldl (advance step) s).1=v.foldl step s.1 ∧
      (v.foldl (advance step) s).2.1=(visits step v s.1).foldl observe s.2.1 := by
    induction v generalizing s with
    | nil => exact ⟨rfl,rfl⟩
    | cons a v ih => exact ih (advance step s a)
  have iter (i) (s : Record Q) : (power g i s).1 = power f i s.1 := by
    induction i with | zero => rfl | succ i ih => exact (block u _).1.trans (congrArg f ih)
  refine ⟨k+2,by omega,fun s => ?_⟩
  let t := power g k s
  have same : (g t).1 = t.1 := (iter (k+1) s).trans (((eq s.1).symm).trans (iter k s).symm)
  have again : (g (g t)).1 = (g t).1 := (block u _).1.trans ((congrArg f same).trans (block u t).1.symm)
  have sameMem : (g (g t)).2.1 = (g t).2.1 := by
    change (u.foldl (advance step) (g t)).2.1=_
    rw [(block u (g t)).2,same,(block u t).2]
    exact observations_idempotent _ _
  obtain ⟨a,v,rfl⟩ := List.exists_cons_of_ne_nil ne
  change v.foldl _ (advance step (g t) a)=v.foldl _ (advance step (g (g t)) a)
  simp only [advance,again,sameMem]

private noncomputable def functions (domain : List Q) (codomain : List R) (fallback : R) : List (Q → R) := by
  classical
  exact (boundedLists codomain domain.length).map (fun values q => (values[domain.idxOf q]?).getD fallback)

private theorem functions_full (domain : List Q) (codomain : List R) (fallback : R)
    (hq : ∀ q, q∈domain) (hr : ∀ r, r∈codomain) (f : Q → R) :
    f∈functions domain codomain fallback := by
  classical
  refine List.mem_map.mpr ⟨domain.map f,boundedLists_full codomain hr _ _ (by simp),?_⟩
  funext q
  have lookup : domain[domain.idxOf q]?=some q := List.getElem?_eq_some_iff.mpr
    ⟨List.idxOf_lt_length_of_mem (hq q),List.getElem_idxOf _⟩
  simp [lookup]

private noncomputable def samples (pool : List Q) := functions pool [false,true] false
private noncomputable def memories (pool : List Q) := functions pool (samples pool) (fun _ => false)
noncomputable def records (pool : List Q) : List (Record Q) := pool.flatMap (fun q =>
  (memories pool).flatMap (fun m => (samples pool).map (fun b => (q,m,b))))

theorem records_full (pool : List Q) (full : ∀ q, q∈pool) (s : Record Q) : s∈records pool := by
  have masks (b) : b ∈ samples pool := functions_full pool [false,true] false full (by intro b; cases b <;> simp) b
  have mem (m) : m ∈ memories pool := functions_full pool (samples pool) (fun _ => false) full masks m
  exact List.mem_flatMap.mpr ⟨s.1,full _,List.mem_flatMap.mpr ⟨s.2.1,mem _,List.mem_map.mpr ⟨s.2.2,masks _,rfl⟩⟩⟩

noncomputable def monitor (M : Table A) : Table A := by
  classical
  exact ⟨Record M.State,records M.states,records_full _ M.full,
    (M.initial,fun _ _ => false,fun _ => false),advance M.step,
    fun _ => False,monitor_stable M.step M.stable⟩

theorem monitor_run (M : Table A) (w : Nat → A) (s : Record M.State) (k) :
    let r := M.runFrom s.1 w
    let v := (monitor M).runFrom s w
    (v k).1=r k ∧ (v k).2.1=@memoryAt M.State (Classical.typeDecidableEq _) r s.2.1 k ∧
    (v (k+1)).2.2=@seenAt M.State (Classical.typeDecidableEq _) r s.2.1 k := by
  classical
  dsimp only
  induction k with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨cur,mem,_⟩ := ih
    have qeq := congrArg (fun q => M.step q (w k)) cur
    have meq := congr (congrArg observe mem) cur
    refine ⟨qeq,meq,?_⟩
    exact congr (congrArg sample meq) qeq

private theorem filter_incl (pool : List Q) (a b : Q → Bool) (inc : ∀ q, a q=true → b q=true) :
    (pool.filter a).Sublist (pool.filter b) := by
  induction pool with
  | nil => exact .slnil
  | cons q qs ih =>
    cases ha : a q <;> cases hb : b q <;> simp [ha,hb] <;>
      first | exact ih | exact ih.cons _ | exact ih.cons_cons _ | exact Bool.noConfusion ((inc q ha).symm.trans hb)

/-- Every recurrent monitor state has a sample contained in the recurring
old states, and some recurrent monitor state samples the entire set. -/
theorem monitor_samples (M : Table A) (w : Nat → A) (s : Record M.State) :
    let r := M.runFrom s.1 w
    let v := (monitor M).runFrom s w
    (∀ z, Inf v z → ∀ x, z.2.2 x=true → Inf r x) ∧
      ∃ z, Inf v z ∧ ∀ x, Inf r x → z.2.2 x=true := by
  classical
  let r := M.runFrom s.1 w
  let v := (monitor M).runFrom s w
  obtain ⟨⟨K,small⟩,big⟩ := recurring_samples r s.2.1 M.states M.full
  have tick (j) : (v (j+1)).2.2=seenAt r s.2.1 j := (monitor_run M w s j).2.2
  constructor
  · intro z inf x hx
    obtain ⟨j,le,eq⟩ := inf (K+1)
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    change v (l+1)=z at eq
    exact small l (by omega) x (by rw [← tick,eq]; exact hx)
  · apply (MarkProjection.often_iff (monitor M).states (monitor M).full v
      (fun z => ∀ x, Inf r x → z.2.2 x=true)).mp
    intro k
    obtain ⟨j,le,all⟩ := big k
    exact ⟨j+1,by omega,fun x hx => by rw [tick]; exact all x hx⟩

def count (pool : List Q) (s : Record Q) := (pool.filter s.2.2).length

theorem maximal_sample (M : Table A) (w : Nat → A) (s : Record M.State) {z}
    (inf : Inf ((monitor M).runFrom s w) z)
    (maximal : ∀ y, Inf ((monitor M).runFrom s w) y → count M.states y ≤ count M.states z) :
    (fun x => z.2.2 x=true) = Inf (M.runFrom s.1 w) := by
  classical
  obtain ⟨small,y,hy,large⟩ := monitor_samples M w s
  have incl := filter_incl M.states z.2.2 y.2.2 (fun x hx => large x (small z inf x hx))
  have eq := incl.eq_of_length_le (maximal y hy)
  funext x
  exact propext ⟨small z inf x,fun hx => (List.mem_filter.mp
    (eq ▸ (List.mem_filter.mpr ⟨M.full x,large x hx⟩) : x∈M.states.filter z.2.2)).2⟩

end ATLstar.Automata.Recency
