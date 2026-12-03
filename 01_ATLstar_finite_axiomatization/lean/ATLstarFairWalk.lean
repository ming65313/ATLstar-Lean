import ATLstarLTL

/-! Scheduling all pending until-formulas on a single infinite walk (c2-3).
The graph supplies one finite route per pending obligation; a round services
the whole finite list. Rounds have positive length even when the list is empty. -/
namespace ATLstar.LTL
universe u v
variable {V : Type u} {I : Type v}

structure Segment (edge : V → V → Prop) (s : V) where
  len : Nat
  vertex : Nat → V
  first : vertex 0 = s
  legal : ∀ j, j < len → edge (vertex j) (vertex (j+1))

namespace Segment
variable {edge : V → V → Prop} {s : V}
def join (a : Segment edge s) (b : Segment edge (a.vertex a.len)) : Segment edge s where
  len := a.len + b.len
  vertex j := if j < a.len then a.vertex j else b.vertex (j-a.len)
  first := by by_cases h : 0<a.len <;> simp_all [a.first,b.first]
  legal j h := by
    by_cases left : j<a.len
    · by_cases before : j+1<a.len
      · simpa [left,before] using a.legal j left
      · have eq : j+1=a.len := by omega
        simpa [left,before,eq,b.first] using a.legal j left
    · have rest : ¬ j+1<a.len := by omega
      simpa [left,rest,show j+1-a.len=j-a.len+1 by omega] using b.legal (j-a.len) (by omega)

theorem join_left (a : Segment edge s) (b : Segment edge (a.vertex a.len)) (j) (hj : j ≤ a.len) :
    (a.join b).vertex j = a.vertex j := by
  by_cases lt : j<a.len
  · simp [join,lt]
  · have eq : j=a.len := by omega
    simp [join,eq,b.first]

theorem join_right (a : Segment edge s) (b : Segment edge (a.vertex a.len)) (j) :
    (a.join b).vertex (a.len+j) = b.vertex j := by simp [join,show ¬ a.len+j<a.len by omega]

end Segment

private theorem tour (edge : V → V → Prop) (good : I → V → Prop)
    (serial : ∀ s, ∃ t, edge s t) (service : ∀ i s, ∃ a : Segment edge s, good i (a.vertex a.len))
    (tasks : List I) (s : V) : ∃ a : Segment edge s, 0<a.len ∧
      ∀ i ∈ tasks, ∃ j, j ≤ a.len ∧ good i (a.vertex j) := by
  induction tasks generalizing s with
  | nil =>
    obtain ⟨t,e⟩ := serial s
    refine ⟨⟨1,fun j => if j=0 then s else t,by simp,?_⟩,show 0 < 1 by decide,by simp⟩
    intro j hj
    have eq : j=0 := by omega
    simpa [eq] using e
  | cons i is ih =>
    obtain ⟨a,done⟩ := service i s
    obtain ⟨b,pos,others⟩ := ih (a.vertex a.len)
    refine ⟨a.join b,show 0<a.len+b.len by omega,?_⟩
    intro h mem
    rcases List.mem_cons.mp mem with rfl | hm
    · exact ⟨a.len,show a.len≤a.len+b.len by omega,(a.join_left b _ (Nat.le_refl _)) ▸ done⟩
    · obtain ⟨j,hj,hit⟩ := others h hm
      exact ⟨a.len+j,show a.len+j≤a.len+b.len by omega,(a.join_right b j) ▸ hit⟩

private def walk {edge : V → V → Prop} (block : ∀ s, Segment edge s) (positive : ∀ s, 0<(block s).len)
    (s : V) (k : Nat) : V :=
  if _h : k < (block s).len then (block s).vertex k else
    walk block positive ((block s).vertex (block s).len) (k-(block s).len)
termination_by k
decreasing_by have pos := positive s; omega

/-- Each requirement occurs arbitrarily far along the *same* infinite walk. -/
theorem fair_walk (edge : V → V → Prop) (tasks : List I) (good : I → V → Prop)
    (serial : ∀ s, ∃ t, edge s t) (service : ∀ i s, ∃ a : Segment edge s, good i (a.vertex a.len))
    (s : V) : ∃ path : Nat → V, path 0=s ∧ (∀ j, edge (path j) (path (j+1))) ∧
      ∀ i ∈ tasks, ∀ k, ∃ t, k≤t ∧ good i (path t) := by
  classical
  let build := tour edge good serial service tasks
  let block t := (build t).choose
  have positive t : 0<(block t).len := (build t).choose_spec.1
  let f := walk block positive
  have zero t : f t 0=t := by rw [show f t 0 = _ from walk.eq_1 ..,dite_eq_left (positive t),(block t).first]
  have next (t : V) (j : Nat) :
      f t ((block t).len+j) = f ((block t).vertex (block t).len) j := by
    rw [show f t ((block t).len+j) = _ from walk.eq_1 ..,dite_eq_right (by omega)]
    simp [f]
  have within (t : V) (j : Nat) (hj : j ≤ (block t).len) : f t j = (block t).vertex j := by
    by_cases h : j < (block t).len
    · rw [show f t j = _ from walk.eq_1 ..,dite_eq_left h]
    · have eq : j=(block t).len+0 := by omega
      rw [eq,next,zero,Nat.add_zero]
  have legal (j : Nat) (t : V) : edge (f t j) (f t (j+1)) := by
    induction j using Nat.strongRecOn generalizing t with
    | ind j ih =>
      by_cases h : j<(block t).len
      · rw [within t j (by omega),within t (j+1) (by omega)]
        exact (block t).legal j h
      · let l := j-(block t).len
        have eq : j=(block t).len+l := by dsimp [l]; omega
        have pos := positive t
        have small : l<j := by dsimp [l]; omega
        rw [eq,Nat.add_assoc,next,next]
        exact ih l small _
  have eventual (i) (hi : i∈tasks) (k : Nat) (s : V) : ∃ t, k≤t ∧ good i (f s t) := by
    induction k using Nat.strongRecOn generalizing s with
    | ind k ih =>
      by_cases h : k=0
      · obtain ⟨j,hj,hg⟩ := (build s).choose_spec.2 i hi
        exact ⟨j,by omega,(within s j hj) ▸ hg⟩
      · let l := k-(block s).len
        have pos := positive s
        have small : l<k := by dsimp [l]; omega
        obtain ⟨j,hj,hg⟩ := ih l small ((block s).vertex (block s).len)
        exact ⟨(block s).len+j,by dsimp [l] at hj; omega,(next s j) ▸ hg⟩
  exact ⟨f s,zero s,fun j => legal j s,fun i hi k => eventual i hi k s⟩

/-- Canonical graph data before a fair path is chosen. The final field asks for
finite reachability of the right operand, separately for each pending until. -/
structure TypeGraph (S : List LTL) (V : Type u) where
  edge : V → V → Prop
  serial : ∀ s, ∃ t, edge s t
  member : V → LTL → Prop
  bot : LTL.bot ∈ S → ∀ s, ¬ member s .bot
  neg : ∀ a, LTL.neg a ∈ S → ∀ s, member s (.neg a) ↔ ¬ member s a
  conj : ∀ a b, LTL.conj a b ∈ S → ∀ s, member s (.conj a b) ↔ member s a ∧ member s b
  nextTime : ∀ a, LTL.nextTime a ∈ S → ∀ s t, edge s t → (member s (.nextTime a) ↔ member t a)
  unroll : ∀ a b, LTL.untilF a b ∈ S → ∀ s t, edge s t → (member s (.untilF a b) ↔
    member s b ∨ (member s a ∧ member t (.untilF a b)))
  reach : ∀ a b, LTL.untilF a b ∈ S → ∀ s, member s (.untilF a b) →
    ∃ segment : Segment edge s, member (segment.vertex segment.len) b

theorem TypeGraph.realize {S : List LTL} (G : TypeGraph S V) (s : V) :
    ∃ path : Nat → V, path 0=s ∧ (∀ j, G.edge (path j) (path (j+1))) ∧
      ∀ a, (∀ f ∈ a.subformulas, f ∈ S) → ∀ k,
        G.member (path k) a ↔ a.holds (fun j p => G.member (path j) (.atom p)) k := by
  classical
  let good : LTL → V → Prop
    | .untilF a b,t => G.member t (.untilF a b) → G.member t b
    | _,_ => True
  have service (f) (t) : ∃ seg : Segment G.edge t, (f ∈ S → good f (seg.vertex seg.len)) := by
    let idle : Segment G.edge t := ⟨0,fun _ => t,rfl,by simp⟩
    cases f with
    | untilF a b =>
      by_cases need : LTL.untilF a b ∈ S ∧ G.member t (.untilF a b)
      · obtain ⟨seg,hit⟩ := G.reach a b need.1 t need.2
        exact ⟨seg,fun _ _ => hit⟩
      · exact ⟨idle,fun mem active => (need ⟨mem,active⟩).elim⟩
    | _ => exact ⟨idle,fun _ => trivial⟩
  obtain ⟨path,start,edges,fair⟩ := fair_walk G.edge S (fun f t => f∈S → good f t) G.serial service s
  have fulfill (a b) (mem : LTL.untilF a b ∈ S) (k) (active : G.member (path k) (.untilF a b)) :
      ∃ t, k≤t ∧ G.member (path t) b := by
    obtain ⟨t,hkt,done⟩ := fair (.untilF a b) mem k
    apply Classical.byContradiction
    intro no
    have persists (j) : G.member (path (k+j)) (.untilF a b) := by
      induction j with
      | zero => exact active
      | succ j ih =>
        exact ((G.unroll a b mem _ _ (edges (k+j))).mp ih).resolve_left
          (fun h => no ⟨k+j,by omega,h⟩) |>.2
    have h := persists (t-k)
    rw [show k+(t-k)=t by omega] at h
    exact no ⟨t,hkt,done mem h⟩
  let sequence : FairTypes S := ⟨fun k => G.member (path k),fun mem k => G.bot mem _,fun a mem k => G.neg a mem _,
    fun a b mem k => G.conj a b mem _,fun a mem k => G.nextTime a mem _ _ (edges k),
    fun a b mem k => G.unroll a b mem _ _ (edges k),fulfill⟩
  exact ⟨path,start,edges,fun a closed k => sequence.truth a closed k⟩

end ATLstar.LTL

