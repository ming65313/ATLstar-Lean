import ATLstarCanonicalTypes
import ATLstarConsistency
import ATLstarFairWalk
import ATLstarLTLFinite
import ATLstarSoundness

/-! Weak completeness for the pure LTL fragment (c2-1 to c2-4). The finite
graph is built from signed descriptions. Failure to reach an until witness
yields a proof refuting the finite disjunction of the reachable descriptions. -/
namespace ATLstar.LTL.Canonical
universe u
open Formula BooleanReasoning CanonicalTypes TemporalDerivations Linear
variable {n : Nat}
local notation "F" => Formula n

private abbrev labels (n : Nat) (S : List LTL) := S.map (LTL.embed (n:=n))
private abbrev Node (n : Nat) (S : List LTL) := Vertex (labels n S)
private abbrev Has {S : List LTL} (s : Node n S) (a : LTL) := Member s.val a.embed
private abbrev stepTo {S : List LTL} (s t : Node n S) := Edge s.val t.val

private theorem label_mem {S : List LTL} {a : LTL} (ha : a∈S) : a.embed ∈ labels n S :=
  List.mem_map.mpr ⟨a,ha,rfl⟩

private theorem hereditary (a : LTL) {b : LTL} (hb : b∈a.subformulas) :
    ∀ c ∈ b.subformulas, c ∈ a.subformulas := by
  induction a with
  | bot | atom =>
    simp only [subformulas,List.mem_singleton] at hb
    subst b
    exact fun _ h => h
  | neg a ih | nextTime a ih =>
    rcases List.mem_cons.mp hb with rfl | h
    · exact fun _ hc => hc
    · exact fun c hc => List.mem_cons_of_mem _ (ih h c hc)
  | conj a b ih jh | untilF a b ih jh =>
    rcases List.mem_cons.mp hb with rfl | h
    · exact fun _ hc => hc
    · rcases List.mem_append.mp h with left | right
      · exact fun c hc => List.mem_cons_of_mem _ (List.mem_append_left _ (ih left c hc))
      · exact fun c hc => List.mem_cons_of_mem _ (List.mem_append_right _ (jh right c hc))

private theorem at_node {S : List LTL} (s : Node n S) {a : LTL} (h : a∈S)
    (v : F → Prop) (env : eval v s.val) : Has s a ↔ eval v a.embed :=
  decides s.property.1 (label_mem h) v env

private theorem next_at {S : List LTL} {a : LTL} (ha : a∈S) (hx : nextTime a∈S)
    {s t : Node n S} (edge : stepTo s t) : Has s (.nextTime a) ↔ Has t a := by
  obtain ⟨law,proof,read⟩ := transport t (label_mem ha)
  obtain ⟨v,pair,hlaw⟩ := assignment edge [law] (by simpa using proof)
  exact (at_node s hx v pair.1).trans (read v (hlaw _ (by simp)) pair.2)

private theorem until_at {S : List LTL} {a b : LTL} (ha : a∈S) (hb : b∈S)
    (hu : LTL.untilF a b∈S) {s t : Node n S} (edge : stepTo s t) :
    Has s (.untilF a b) ↔ Has s b ∨ (Has s a ∧ Has t (.untilF a b)) := by
  let u := LTL.untilF a b
  obtain ⟨law,proof,read⟩ := transport t (label_mem hu)
  let unfolding : F := iffF u.embed (disj b.embed (Formula.conj a.embed (Formula.nextTime u.embed)))
  have ax : Proven unfolding := .base .t7 (erase a.embed) (erase b.embed) .bot
  obtain ⟨v,pair,env⟩ := assignment edge [law,unfolding] (by
    intro f hf
    rcases List.mem_cons.mp hf with rfl | h
    · exact proof
    · have eq : f=unfolding := by simpa using h
      exact eq ▸ ax)
  have semantic := (eval_iffF ..).mp (env unfolding (by simp))
  rw [at_node s hu v pair.1,at_node s ha v pair.1,at_node s hb v pair.1]
  exact semantic.trans ((eval_disj ..).trans (or_congr Iff.rfl
    ((eval_conj ..).trans (and_congr Iff.rfl (read v (env law (by simp)) pair.2)))))

private inductive Reach {V : Type} (edge : V → V → Prop) (s : V) : V → Prop
  | start : Reach edge s s
  | step {t z} : Reach edge s t → edge t z → Reach edge s z

private theorem route {V : Type} {edge : V → V → Prop} {s t : V} (h : Reach edge s t) :
    ∃ a : Segment edge s, a.vertex a.len=t := by
  induction h with
  | start => exact ⟨⟨0,fun _ => _,rfl,by simp⟩,rfl⟩
  | @step t z _ he ih =>
    obtain ⟨a,eq⟩ := ih
    let b : Segment edge (a.vertex a.len) := ⟨1,fun j => if j=0 then a.vertex a.len else z,
      by simp,by
        intro j hj
        have hj0 : j=0 := by omega
        simpa [hj0,eq] using he⟩
    refine ⟨a.join b,?_⟩
    exact (a.join_right b b.len).trans (show b.vertex b.len=z by simp [b])

private theorem reach_until {S : List LTL} {a b : LTL} (ha : a∈S) (hb : b∈S)
    (hu : LTL.untilF a b∈S) (s : Node n S) (pending : Has s (.untilF a b)) :
    ∃ seg : Segment stepTo s, Has (seg.vertex seg.len) b := by
  classical
  apply Classical.byContradiction
  intro none
  let reached (t : Node n S) := Reach stepTo s t
  have absent (t : Node n S) (h : reached t) : ¬ Has t b := by
    obtain ⟨seg,eq⟩ := route h
    exact fun yes => none ⟨seg,eq ▸ yes⟩
  have active (t : Node n S) (h : reached t) : Has t (.untilF a b) := by
    induction h with
    | start => exact pending
    | step prev edge ih => exact (((until_at ha hb hu edge).mp ih).resolve_left (absent _ prev)).2
  let keep (f : F) := ∃ t : Node n S, t.val=f ∧ reached t
  let ds := (cubes (labels n S)).filter (fun f => decide (keep f))
  let r := orList ds
  have listed (t : Node n S) (h : reached t) : t.val∈ds :=
    List.mem_filter.mpr ⟨t.property.1,decide_eq_true ⟨t,rfl,h⟩⟩
  have recover (f : F) (h : f∈ds) : keep f := of_decide_eq_true (List.mem_filter.mp h).2
  have inclusion (t : Node n S) (h : reached t) : Proven (imp t.val r) :=
    tautology _ (fun v => (eval_imp ..).mpr (fun env => (eval_orList v ds).mpr ⟨_,listed t h,env⟩))
  have closed : Proven (imp r (Formula.nextTime r)) := by
    apply cases_left
    intro f hf
    obtain ⟨t,rfl,ht⟩ := recover f hf
    apply next_region (labels n S)
    intro e he edge
    exact inclusion ⟨e,he,edge_dest edge⟩ (.step ht edge)
  have alwaysPending : Proven (imp r (LTL.untilF a b).embed) := by
    apply cases_left
    intro f hf
    obtain ⟨t,rfl,ht⟩ := recover f hf
    exact tautology _ (fun v => (eval_imp ..).mpr (active t ht v))
  have never : Proven (imp r (Formula.neg b.embed)) := by
    apply cases_left
    intro f hf
    obtain ⟨t,rfl,ht⟩ := recover f hf
    exact tautology _ (fun v => (eval_imp ..).mpr (fun hv yes => absent t ht ((at_node t hb v hv).mpr yes)))
  have refuted := refute_closed_until closed alwaysPending never
  exact s.property.2 (fromTwo (inclusion s .start) refuted (by simp only [eval_imp,eval_neg]; grind))

private def graph (n : Nat) (f : LTL) : TypeGraph f.subformulas (Node n f.subformulas) where
  member := Has
  edge := stepTo
  serial := CanonicalTypes.serial
  bot := fun _ s h => by
    obtain ⟨v,env,_⟩ := assignment s.property.2 [] (by simp)
    exact h v env
  neg := fun a mem s => by
    have ha := hereditary f mem a (by simp [subformulas,self_mem])
    obtain ⟨v,env,_⟩ := assignment s.property.2 [] (by simp)
    exact (at_node s mem v env).trans (not_congr (at_node s ha v env).symm)
  conj := fun a b mem s => by
    have ha := hereditary f mem a (by simp [subformulas,self_mem])
    have hb := hereditary f mem b (by simp [subformulas,self_mem])
    obtain ⟨v,env,_⟩ := assignment s.property.2 [] (by simp)
    exact (at_node s mem v env).trans (and_congr (at_node s ha v env).symm (at_node s hb v env).symm)
  nextTime := fun a mem _ _ edge => next_at (hereditary f mem a (by simp [subformulas,self_mem])) mem edge
  unroll := fun a b mem _ _ edge => until_at (hereditary f mem a (by simp [subformulas,self_mem]))
    (hereditary f mem b (by simp [subformulas,self_mem])) mem edge
  reach := fun a b mem s => reach_until (hereditary f mem a (by simp [subformulas,self_mem]))
    (hereditary f mem b (by simp [subformulas,self_mem])) mem s

/-- A syntactically consistent pure formula is realized at position zero on
a word. The proof constructs all vertices and the starting type from syntax. -/
theorem consistent_word (f : LTL) (h : Compatible (f.embed (n:=n))) :
    ∃ word : Word, f.holds word 0 := by
  let S := f.subformulas
  obtain ⟨s,hs⟩ := choose_initial (labels n S) h
  obtain ⟨v,pair,_⟩ := assignment hs [] (by simp)
  have mem : Has s f := (at_node s f.self_mem v pair.2).mpr pair.1
  obtain ⟨path,start,_,truth⟩ := (graph n f).realize s
  exact ⟨_,(truth f (fun _ h => h) 0).mp (start ▸ mem)⟩

/-- Weak completeness of the pure P/T/MP/NecG Hilbert calculus. -/
theorem valid_at_zero_complete (f : LTL) (valid : ∀ w, f.holds w 0) : Hilbert f := by
  classical
  apply Classical.byContradiction
  intro no
  have consistent : Compatible ((LTL.neg f).embed (n:=0)) := by
    intro doubleNeg
    have positive : Proven (f.embed (n:=0)) := fromOne doubleNeg (by simp [embed])
    exact no (by simpa only [Proven,erase_embed] using positive)
  obtain ⟨w,fail⟩ := consistent_word (LTL.neg f) consistent
  exact fail (valid w)

theorem word_complete (f : LTL) (valid : ∀ w k, f.holds w k) : Hilbert f :=
  valid_at_zero_complete f (fun w => valid w 0)

theorem hilbert_iff_word_valid (f : LTL) : Hilbert f ↔ ∀ w k, f.holds w k :=
  ⟨fun h => (valid_embed_iff.{0} 1 f).mp (provable_valid (h.toProvable 1)),word_complete f⟩

theorem provable_iff_finiteValid {a : F} {alphabet : List Nat} (pure : a.ltlOver alphabet = true)
    (hn : 0<n) : Provable a ↔ FiniteValid.{u} a := by
  refine ⟨fun h => valid_to_finiteValid (provable_valid h),fun h => ?_⟩
  obtain ⟨f,rfl⟩ := of_ltlOver a alphabet pure
  exact (word_complete f ((valid_embed_iff n f).mp ((finiteValid_embed_iff hn f).mp h))).toProvable n

/-- A consistent formula in the pure fragment already has a concrete finite
CGS witness: one state for each valuation of its distinct letters, with one
agent allowed to choose the next valuation. Its witnessing path starts at 0. -/
theorem finite_model_of_consistent_pure (hn : 0<n) {a : F} {alphabet : List Nat}
    (pure : a.ltlOver alphabet=true) (h : Consistent a) :
    ∃ w : (wordArena.{u} (⟨0,hn⟩ : Fin n) a.letters.eraseDups).Path,
      (wordArena.{u} (⟨0,hn⟩ : Fin n) a.letters.eraseDups).Holds a w 0 := by
  obtain ⟨f,rfl⟩ := of_ltlOver a alphabet pure
  have compatible : Compatible (f.embed (n:=n)) := by
    intro no
    have der : Hilbert (.neg f) := by simpa only [Proven,erase,erase_embed] using no
    exact h (der.toProvable n)
  obtain ⟨word,truth⟩ := consistent_word f compatible
  exact ⟨_,(wordPath_holds.{u} ⟨0,hn⟩ _ word f (fun _ mem => List.mem_eraseDups.mpr mem) 0).mpr truth⟩

end ATLstar.LTL.Canonical
