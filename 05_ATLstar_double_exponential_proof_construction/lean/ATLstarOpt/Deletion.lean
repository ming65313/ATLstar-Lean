import ATLstarOpt.Types
namespace ATLstar.Opt.Types

/-- Each recursive call deletes at least one entry. The second component
counts strict rounds, independently of the order of the initial list. -/
def prune {α : Type} (keep : List α → α → Bool) (xs : List α) : List α × Nat :=
  let ys := xs.filter (keep xs)
  if h : ys.length < xs.length then
    let r := prune keep ys
    (r.1,r.2+1)
  else (xs,0)
termination_by xs.length
decreasing_by exact h

theorem prune_spec {α : Type} (keep : List α → α → Bool) (xs : List α)
    (inv : List α → Prop) (init : inv xs)
    (step : ∀ ys, inv ys → inv (ys.filter (keep ys))) :
    let r := prune keep xs
    inv r.1 ∧ r.2 ≤ xs.length ∧ r.1 ⊆ xs ∧ ∀ a ∈ r.1, keep r.1 a=true := by
  rw [prune]
  dsimp only
  split
  · rename_i h
    obtain ⟨i,b,sub,fix⟩ := prune_spec keep _ inv (step xs init) step
    exact ⟨i,Nat.le_trans (Nat.succ_le_succ b) h,
      fun _ mem => (List.mem_filter.mp (sub mem)).1,fix⟩
  · rename_i h
    exact ⟨init,Nat.zero_le _,List.Subset.refl _,List.filter_eq_self.mp
      (List.filter_sublist.eq_of_length_le (Nat.le_of_not_lt h))⟩
termination_by xs.length
decreasing_by assumption

open Formula Automata
variable {n : Nat} (f : Formula n)
local notation "F" => Formula n

instance decVal (q : State f) : (a : F) → Decidable (val f q a)
  | .bot => isFalse id
  | .atom _ | .can .. | .untilF .. | .nextTime _ => by
    unfold val; simp only [BooleanReasoning.eval]; infer_instance
  | .neg a => @instDecidableNot (val f q a) (decVal q a)
  | .conj a b => @instDecidableAnd (val f q a) (val f q b) (decVal q a) (decVal q b)

instance decStep (q r : State f) (a : F) : Decidable (localStep f q r a) := by
  cases a <;> unfold localStep <;> infer_instance
instance decHit (q : State f) (a : F) : Decidable (hit f q a) := by
  cases a <;> unfold hit <;> infer_instance
instance decEdge (q r : State f) : Decidable (Edge f q r) := by
  unfold Edge
  infer_instance

def block (xs : List (State f)) (a : F) (ys : List (State f)) (q : State f) :=
  decide (¬hit f q a) && xs.all fun r => !decide (Edge f q r) || ys.contains r

def trap (xs : List (State f)) (a : F) := (prune (block f xs a) xs).1
def live (xs : List (State f)) (q : State f) :=
  (xs.any fun r => decide (Edge f q r)) &&
    (tests f).all fun a => !(trap f xs a).contains q
def survivors := (prune (live f) (states f)).1
def valid := (survivors f).all fun q => decide (val f q f)

theorem rounds : (prune (live f) (states f)).2 ≤ 2^rank f ∧
    ∀ xs : List (State f), xs.length ≤ 2^rank f →
      ∀ a, (prune (block f xs a) xs).2 ≤ 2^rank f := by
  have bound (k : List (State f) → State f → Bool) (xs) :=
    (prune_spec k xs (fun _ => True) trivial (by simp)).2.1
  exact ⟨(count f) ▸ bound (live f) (states f),fun xs h a => Nat.le_trans (bound _ _) h⟩

theorem trap_spec (xs : List (State f)) (a : F) (q : State f) (h : q ∈ trap f xs a) :
    ¬hit f q a ∧ ∀ r ∈ xs, Edge f q r → r ∈ trap f xs a := by
  have good := (prune_spec (block f xs a) xs (fun _ => True) trivial (by simp)).2.2.2 q h
  simp only [block,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',decide_eq_false_iff_not,List.contains_iff_mem] at good
  exact ⟨good.1,fun r hr e => (good.2 r hr).resolve_left (fun no => no e)⟩

theorem survives (r : Nat → State f) (steps : ∀ k, Edge f (r k) (r (k+1))) (fair : Fair f r) :
    ∀ k, r k ∈ survivors f := by
  apply (prune_spec (live f) (states f) (fun xs => ∀ k, r k ∈ xs) (fun _ => enumerated f _) _).1
  intro xs all k
  refine List.mem_filter.mpr ⟨all _,Bool.and_eq_true_iff.mpr ⟨List.any_eq_true.mpr
    ⟨_,all _,decide_eq_true (steps k)⟩,List.all_eq_true.mpr ?_⟩⟩
  intro a ha
  simp only [Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem]
  intro mem
  have stays (j) : r (k+j) ∈ trap f xs a := by
    induction j with
    | zero => exact mem
    | succ j ih => exact (trap_spec f xs a _ ih).2 _ (all _) (steps _)
  obtain ⟨t,le,good⟩ := fair a ha k
  have blocked : r t ∈ trap f xs a := by simpa [Nat.add_sub_of_le le] using stays (t-k)
  exact (trap_spec f xs a _ blocked).1 good

abbrev Vertex (xs : List (State f)) := {x // x ∈ xs}
def link (xs : List (State f)) (q r : Vertex f xs) := Edge f q.val r.val

theorem service (xs : List (State f)) (a : F) (s : Vertex f xs) (notBlocked : s.val ∉ trap f xs a) :
    ∃ p : LTL.Segment (link f xs) s, hit f (p.vertex p.len).val a := by
  classical
  let served (q : Vertex f xs) := ∃ p : LTL.Segment (link f xs) q, hit f (p.vertex p.len).val a
  let inv := fun ys : List (State f) => ∀ q : Vertex f xs, ¬served q → q.val ∈ ys
  have step (ys) (ih : inv ys) : inv (ys.filter (block f xs a ys)) := by
    intro q no
    have miss : ¬ hit f q.val a := fun h => no ⟨⟨0,fun _ => q,rfl,by intros; omega⟩,h⟩
    refine List.mem_filter.mpr ⟨ih q no,Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true miss,List.all_eq_true.mpr ?_⟩⟩
    intro r hr
    by_cases edge : Edge f q.val r
    · have wait : ¬served ⟨r,hr⟩ := by
        rintro ⟨p,hp⟩
        let first : LTL.Segment (link f xs) q :=
          ⟨1,fun j => if j=0 then q else ⟨r,hr⟩,rfl,by
            intro j hj
            rw [show j=0 by omega]
            exact edge⟩
        apply no
        refine ⟨first.join p,?_⟩
        change hit f ((first.join p).vertex (first.len+p.len)).val a
        rw [first.join_right p p.len]
        exact hp
      exact Bool.or_eq_true_iff.mpr (.inr (List.contains_iff_mem.mpr (ih ⟨r,hr⟩ wait)))
    · simp [edge]
  exact Classical.byContradiction fun h => notBlocked
    ((prune_spec (block f xs a) xs inv (fun q _ => q.property) step).1 s h)

theorem realize (q : State f) (mem : q ∈ survivors f) :
    ∃ (v : Trace n) (r : Nat → State f), Run f v r ∧ r 0=q := by
  let xs := survivors f
  have good (s : Vertex f xs) := (prune_spec (live f) (states f)
    (fun _ => True) trivial (by simp)).2.2.2 _ s.property
  have serial (s : Vertex f xs) : ∃ t, link f xs s t := by
    obtain ⟨r,hr,e⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp (good s)).1
    exact ⟨⟨r,hr⟩,of_decide_eq_true (p:=Edge f s.val r) e⟩
  let task := fun a (s : Vertex f xs) => a ∈ tests f → hit f s.val a
  have serve (a) (s : Vertex f xs) : ∃ p : LTL.Segment (link f xs) s, task a (p.vertex p.len) := by
    by_cases ha : a ∈ tests f
    · have no := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (good s)).2 _ ha
      obtain ⟨p,hp⟩ := service f xs a s (fun h =>
        (by change (!(trap f xs a).contains s.val)=true at no; simp at no; exact no h))
      exact ⟨p,fun _ => hp⟩
    · exact ⟨⟨0,fun _ => s,rfl,by intros; omega⟩,fun h => (ha h).elim⟩
  obtain ⟨p,start,legal,visit⟩ := LTL.fair_walk (link f xs) (tests f) task serial serve ⟨q,mem⟩
  refine ⟨fun k => val f (p k).val,fun k => (p k).val,
    ⟨?_,legal,?_⟩,congrArg Subtype.val start⟩
  · intro k a _
    cases a <;> first | exact Iff.rfl | trivial
  · intro a ha k
    obtain ⟨j,le,hit⟩ := visit a ha k
    exact ⟨j,le,hit ha⟩

theorem valid_iff : valid f=true ↔ ∀ v, lin v f 0 := by
  rw [valid,List.all_eq_true]
  constructor
  · intro all v
    have r := actual_run f v
    exact (accepts f v).mpr ⟨_,r,of_decide_eq_true (all _ (survives f _ r.2.1 r.2.2 0))⟩
  · intro h q mem
    obtain ⟨v,r,ok,eq⟩ := realize f q mem
    apply decide_eq_true
    rw [← eq]
    exact (walk_truth f v r ok f (fun _ x => Ordered.mem_uniq.mpr x) 0).mpr (h v)

theorem proves (h : valid f=true) : Basic f := linear _ ((valid_iff f).mp h)
end ATLstar.Opt.Types
