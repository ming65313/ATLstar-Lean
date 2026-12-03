import ATLstarOrderedAttempts

/-! Projection of a track marked at exactly one position (c3-4). Each entry
is the oldest representative of its state. The previous candidates' images
recover the manuscript's J by comparing the two lists at the same index. -/
namespace ATLstar.Automata
namespace MarkProjection
open Ordered
variable {A Q : Type}

structure Snapshot (Q : Type) where
  background : Q
  items : List Q
  images : List Q
  deriving DecidableEq

def Matches (s : Snapshot Q) (j : Nat) := ∃ q, s.items[j]?=some q ∧ s.images[j]?=some q

section
variable [DecidableEq Q] (off onMark : Q → A → Q)

def update (s : Snapshot Q) (a : A) : Snapshot Q :=
  let old := s.items.map (fun q => off q a)
  ⟨off s.background a, uniq (old ++ [onMark s.background a]), old⟩

def block (u : List A) (q : Q) := u.foldl off q
def births : List A → Q → List Q
  | [],_ => []
  | a::u,b => block off u (onMark b a) :: births u (off b a)

theorem block_background (u : List A) (s : Snapshot Q) :
    (u.foldl (update off onMark) s).background = block off u s.background := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih => exact ih (update off onMark s a)

private theorem scan_nodup (xs ys : List Q) (h : (xs++ys).Nodup) : scan xs ys=xs++ys := by
  induction ys generalizing xs with
  | nil => simp [scan]
  | cons y ys ih =>
    have fresh : y ∉ xs := by
      have dis := (List.nodup_append.mp h).2.2
      exact fun mem => dis y mem y (by simp) rfl
    change scan (push xs y) ys = _
    rw [show push xs y=xs++[y] by simp [push,fresh],ih]
    · simp [List.append_assoc]
    · simpa [List.append_assoc] using h

theorem block_items (u : List A) (s : Snapshot Q) (nd : s.items.Nodup) :
    (u.foldl (update off onMark) s).items =
      uniq (s.items.map (block off u) ++ births off onMark u s.background) := by
  induction u generalizing s with
  | nil =>
    simpa [uniq,show block off [] = id from rfl,births] using (scan_nodup [] s.items (by simpa using nd)).symm
  | cons a u ih =>
    rw [List.foldl_cons,ih (update off onMark s a) (nodup_uniq _)]
    change uniq ((uniq (_ ++ [_])).map _ ++ _) = _
    rw [uniq_map_append]
    simp [update,List.map_append, List.map_map,births,block,Function.comp_def] <;> rfl

private def layers (f : Q → Q) (B : List Q) : Nat → List Q
  | 0 => []
  | j+1 => B.map (power f j) ++ layers f B j

omit [DecidableEq Q] in
private theorem layers_succ (f : Q → Q) (B : List Q) (j) :
    layers f B (j+1) = (layers f B j).map f ++ B := by
  induction j with
  | zero => simp [layers,power]
  | succ j ih =>
    change B.map (power f (j+1)) ++ layers f B (j+1) =
      (B.map (power f j) ++ layers f B j).map f ++ B
    rw [ih]
    simp [List.map_map,Function.comp_def,power,List.append_assoc]

private theorem power_add {T : Type} (f : T → T) (i j) (q) :
    power f (i+j) q = power f j (power f i q) := by
  induction j with | zero => rfl | succ j ih => exact congrArg f ih

theorem projection_stable (stable : Aperiodic off) : Aperiodic (update off onMark) := by
  intro u ne
  let f := block off u
  let g := fun s => u.foldl (update off onMark) s
  obtain ⟨k,hk,fix⟩ := stable u ne
  change ∀ q, power f k q=power f (k+1) q at fix
  have bg (n) (s : Snapshot Q) : (power g n s).background = power f n s.background := by
    induction n with
    | zero => rfl
    | succ n ih => exact (block_background off onMark u _).trans (congrArg f ih)
  have nd (s : Snapshot Q) : (g s).items.Nodup := by
    suffices all : ∀ (v : List A) (x : Snapshot Q), x.items.Nodup → (v.foldl (update off onMark) x).items.Nodup by
      obtain ⟨a,v,rfl⟩ := List.exists_cons_of_ne_nil ne
      exact all v _ (nodup_uniq _)
    intro v
    induction v with | nil => exact fun _ h => h | cons _ _ ih => exact fun _ _ => ih _ (nodup_uniq _)
  have after (s : Snapshot Q) (n) (hb : f s.background = s.background)
      (hs : s.items.Nodup) :
      (power g n s).items = uniq (s.items.map (power f n) ++
        layers f (births off onMark u s.background) n) := by
    induction n with
    | zero => simpa [power,layers,uniq] using (scan_nodup [] s.items (by simpa using hs)).symm
    | succ n ih =>
      have constBg : power f n s.background = s.background := by
        clear ih
        induction n with | zero => rfl | succ n h => exact (congrArg f h).trans hb
      have nn : (power g n s).items.Nodup := by cases n with | zero => exact hs | succ m => exact nd _
      change (g (power g n s)).items=_
      rw [block_items off onMark u _ nn,bg,constBg,ih,uniq_map_append,layers_succ]
      simp [List.map_append,List.map_map,Function.comp_def,power,f,List.append_assoc]
  have same (s : Snapshot Q) : (power g (k+(k+1)) s).items = (power g (k+(k+1)+1) s).items ∧
      (power g (k+(k+1)) s).background = (power g (k+(k+1)+1) s).background := by
    let t := power g k s
    let B := births off onMark u t.background
    have tb : f t.background=t.background := by
      change f (power g k s).background = (power g k s).background
      simp only [bg]
      exact (fix _).symm
    have tn : t.items.Nodup := by cases k with | zero => omega | succ l => exact nd _
    constructor
    · rw [show k+(k+1)+1=k+((k+1)+1) by omega,power_add g k (k+1),power_add g k (k+1+1)]
      change (power g (k+1) t).items=(power g (k+1+1) t).items
      rw [after t _ tb tn,after t _ tb tn]
      have f1 : power f (k+1) = power f k := funext fun q => (fix q).symm
      have f2 : power f (k+1+1) = power f (k+1) := funext fun q => (stable_later fix (k+1) (by omega) q).symm
      change uniq (t.items.map _ ++ (B.map (power f k) ++ layers f B k)) =
        uniq (t.items.map _ ++ (B.map (power f (k+1)) ++ (B.map (power f k) ++ layers f B k)))
      rw [f2,f1]
      simp only [← List.append_assoc]
      apply Eq.symm
      apply uniq_duplicate_block
      intro q h
      simp [h]
    · rw [bg,bg]
      exact stable_later fix _ (by omega) _
  refine ⟨k+(k+1)+1,by omega,fun s => ?_⟩
  obtain ⟨items,back⟩ := same s
  obtain ⟨a,v,rfl⟩ := List.exists_cons_of_ne_nil ne
  change v.foldl _ (update off onMark (power g (k+(k+1)) s) a) =
    v.foldl _ (update off onMark (power g (k+(k+1)+1) s) a)
  simp only [update,items,back]

end

abbrev Bounded (n : Nat) (s : Snapshot Q) := s.items.length ≤ n ∧ s.images.length ≤ n
abbrev Carrier (Q : Type) (n : Nat) := {s : Snapshot Q // Bounded n s}

private def poolStates (pool : List Q) : List (Carrier Q pool.length) :=
  let words := boundedLists pool pool.length
  let raw := pool.flatMap fun b => words.flatMap fun xs => words.map fun ys => (⟨b,xs,ys⟩ : Snapshot Q)
  let good := raw.filter fun s => decide (s.items.length ≤ pool.length ∧ s.images.length ≤ pool.length)
  good.attach.map fun s => ⟨s.val,by
    exact of_decide_eq_true (p:=s.val.items.length ≤ pool.length ∧ s.val.images.length ≤ pool.length)
      ((List.mem_filter.mp s.property).2)⟩

private theorem pool_full (pool : List Q) (full : ∀ q, q∈pool) (s : Carrier Q pool.length) :
    s ∈ poolStates pool := by
  obtain ⟨⟨b,xs,ys⟩,hx,hy⟩ := s
  unfold poolStates
  apply List.mem_map.mpr
  refine ⟨⟨_,List.mem_filter.mpr ⟨?_,decide_eq_true ⟨hx,hy⟩⟩⟩,List.mem_attach ..,rfl⟩
  exact List.mem_flatMap.mpr ⟨b,full b,List.mem_flatMap.mpr ⟨xs,boundedLists_full pool full _ _ hx,
    List.mem_map.mpr ⟨ys,boundedLists_full pool full _ _ hy,rfl⟩⟩⟩

noncomputable def project (M : Table (A × Bool)) : Table A := by
  classical
  let off := fun q a => M.step q (a,false)
  let onMark := fun q a => M.step q (a,true)
  let n := M.states.length
  let liftStep := fun (s : Carrier M.State n) a =>
    (⟨update off onMark s.val a,by
      constructor
      · apply (nodup_uniq _).length_le_of_subset
        exact fun q _ => M.full q
      · simpa [update] using s.property.1⟩ : Carrier M.State n)
  refine ⟨Carrier M.State n,poolStates M.states,pool_full _ M.full,⟨⟨M.initial,[],[]⟩,by
    simp [Bounded]⟩,liftStep,fun U => ∃ j, (∀ s, U s → Matches s.val j) ∧
      M.accept (fun q => ∃ s, U s ∧ s.val.items[j]?=some q),?_⟩
  intro u ne
  obtain ⟨k,hk,h⟩ := projection_stable off onMark (M.preimage (fun a => (a,false))).stable u ne
  have fold (v : List A) (s : Carrier M.State n) :
      (v.foldl liftStep s).val = v.foldl (update off onMark) s.val := by
    induction v generalizing s with | nil => rfl | cons a v ih => exact ih (liftStep s a)
  have iter (i) (s : Carrier M.State n) :
      (power (fun t => u.foldl liftStep t) i s).val = power (fun t => u.foldl (update off onMark) t) i s.val := by
    induction i with | zero => rfl | succ i ih => exact (fold u _).trans (congrArg (fun t => u.foldl (update off onMark) t) ih)
  exact ⟨k,hk,fun s => Subtype.ext ((iter _ s).trans ((h s.val).trans (iter _ s).symm))⟩

/-- The set of infinitely recurring positions satisfying a test is nonempty
iff that test holds of a recurrent state of the finite run. -/
theorem often_iff (pool : List Q) (full : ∀ q, q ∈ pool) (r : Nat → Q) (P : Q → Prop) :
    (∀ k, ∃ j, k≤j ∧ P (r j)) ↔ ∃ q, Inf r q ∧ P q := by
  classical
  let flag := fun j => decide (P (r j))
  constructor
  · intro h
    have freq : Inf flag true := fun k => by
      obtain ⟨j,hj,pj⟩ := h k
      exact ⟨j,hj,decide_eq_true pj⟩
    obtain ⟨q,both⟩ := (inf_pair flag r pool full true).mp freq
    obtain ⟨j,_,eq⟩ := both 0
    have hp : P (r j) := of_decide_eq_true (congrArg Prod.fst eq)
    refine ⟨q,fun k => ?_,(show r j=q from congrArg Prod.snd eq) ▸ hp⟩
    obtain ⟨t,ht,et⟩ := both k
    exact ⟨t,ht,congrArg Prod.snd et⟩
  · rintro ⟨q,h,pq⟩ k
    obtain ⟨j,hj,eq⟩ := h k
    exact ⟨j,hj,eq ▸ pq⟩

theorem eventual_iff (pool : List Q) (full : ∀ q, q ∈ pool) (r : Nat → Q) (P : Q → Prop) :
    (∃ k, ∀ j, k≤j → P (r j)) ↔ ∀ q, Inf r q → P q := by
  classical
  constructor
  · rintro ⟨k,h⟩ q hq
    obtain ⟨j,hj,eq⟩ := hq k
    exact eq ▸ h j hj
  · intro h
    apply Classical.byContradiction
    intro no
    have often (k) : ∃ j, k≤j ∧ ¬ P (r j) := Classical.byContradiction (fun none =>
      no ⟨k,fun j hj => Classical.byContradiction (fun bad => none ⟨j,hj,bad⟩)⟩)
    obtain ⟨q,hq,bad⟩ := (often_iff pool full r (fun q => ¬ P q)).mp often
    exact bad (h q hq)

end MarkProjection
end ATLstar.Automata
