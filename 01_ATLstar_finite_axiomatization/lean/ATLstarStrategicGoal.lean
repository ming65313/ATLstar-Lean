import ATLstarGoalCertificate
import ATLstarConsistency

/-! The c6-3 interface: expose the state inputs of an arbitrary ATL* path
formula and obtain a fresh, provable certificate for exactly that objective. -/
namespace ATLstar.StrategicGoal
open Automata
variable {n : Nat}

def inputs : Formula n → List (Formula n)
  | .atom j => [.atom j]
  | .can c a => [.can c a]
  | .bot => []
  | .neg a | .nextTime a => inputs a
  | .conj a b | .untilF a b => inputs a ++ inputs b

theorem input_is_state (a : Formula n) (b) (h : b∈inputs a) : b.isState=true := by
  induction a with
  | atom j | can j _ _ => simp [inputs] at h; subst b; rfl
  | bot => simp [inputs] at h
  | neg _ ih | nextTime _ ih => exact ih h
  | conj _ _ ia ib | untilF _ _ ia ib => exact (List.mem_append.mp h).elim ia ib

/-- Stop at a strategic subformula and retain its entire syntax as a state test. -/
def skeleton (pool : List (Formula n)) : Formula n → LTL
  | .atom j => .atom (pool.idxOf (.atom j))
  | .can c a => .atom (pool.idxOf (.can c a))
  | .bot => .bot
  | .neg a => .neg (skeleton pool a)
  | .nextTime a => .nextTime (skeleton pool a)
  | .conj a b => .conj (skeleton pool a) (skeleton pool b)
  | .untilF a b => .untilF (skeleton pool a) (skeleton pool b)

def lookup (pool : List (Formula n)) (j : Nat) : Formula n := (pool[j]?).getD .bot

theorem skeleton_correct (pool : List (Formula n)) (a : Formula n) (incl : ∀ b∈inputs a,b∈pool) :
    letterWidth (skeleton pool a)≤pool.length ∧ (skeleton pool a).embed.subst (lookup pool)=a := by
  have point (q : Formula n) (mem : q∈pool) : pool.idxOf q < pool.length ∧ lookup pool (pool.idxOf q)=q := by
    have lt := List.idxOf_lt_length_of_mem mem
    exact ⟨lt,by simp only [lookup,List.getElem?_eq_some_iff.mpr ⟨lt,List.getElem_idxOf lt⟩,Option.getD_some]⟩
  induction a with
  | atom j => exact point _ (incl _ (by simp [inputs]))
  | can c a => exact point _ (incl _ (by simp [inputs]))
  | bot => exact ⟨Nat.zero_le _,rfl⟩
  | neg _ ih => exact ⟨(ih incl).1,congrArg Formula.neg (ih incl).2⟩
  | nextTime _ ih => exact ⟨(ih incl).1,congrArg Formula.nextTime (ih incl).2⟩
  | conj a b ia ib | untilF a b ia ib =>
    obtain ⟨la,ea⟩ := ia (fun q mem => incl q (List.mem_append_left _ mem))
    obtain ⟨lb,eb⟩ := ib (fun q mem => incl q (List.mem_append_right _ mem))
    refine ⟨Nat.max_le.mpr ⟨la,lb⟩,?_⟩
    first | change Formula.conj _ _ = Formula.conj _ _ | change Formula.untilF _ _ = Formula.untilF _ _
    rw [ea,eb]

theorem certificate_with_inputs (C : Coalition n) (a : Formula n) (context : List Nat) :
    ∃ d : WitnessData n, ∃ i : d.Index, d.coalition=C ∧ d.Formed ∧
      (∀ j, d.test j∈inputs a) ∧ (∀ x∈context,x∉d.allNames) ∧ d.objective i=a ∧
      Provable d.certificate ∧ ∃ rs, checkRecords rs d.certificate=true := by
  let pool := Ordered.uniq (inputs a)
  obtain ⟨width,eq⟩ := skeleton_correct pool a (fun _ h => Ordered.mem_uniq.mpr h)
  have state (j) (hj : j<pool.length) : (lookup pool j).isState=true := by
    have get : lookup pool j=pool[j] := by simp [lookup,hj]
    rw [get]
    exact input_is_state a _ (Ordered.mem_uniq.mp (List.getElem_mem hj))
  obtain ⟨d,i,count,layout,coal,formed,fresh,goal,prov,rs⟩ := WitnessData.certificate_with_tests
    (skeleton pool a) width C (lookup pool) state context
  refine ⟨d,i,coal,formed,?_,fresh,goal.trans eq,prov,rs⟩
  intro j
  have hj : j.val<pool.length := count ▸ j.isLt
  rw [layout,show lookup pool j.val=pool[j.val] from by simp [lookup,hj]]
  exact Ordered.mem_uniq.mp (List.getElem_mem hj)

theorem certificate_for_path_objective (C : Coalition n) (a : Formula n) (context : List Nat) :
    ∃ d : WitnessData n, ∃ i : d.Index, d.coalition=C ∧ d.Formed ∧
      (∀ x∈context,x∉d.allNames) ∧ d.objective i=a ∧
      Provable d.certificate ∧ ∃ rs, checkRecords rs d.certificate=true := by
  obtain ⟨d,i,coal,formed,_,rest⟩ := certificate_with_inputs C a context
  exact ⟨d,i,coal,formed,rest⟩


open Formula

/-- Fill the marked occurrences of a strategic subformula simultaneously.
Other occurrences in previously accumulated witness conditions stay literal. -/
def plug (a : Formula n) (hole : Nat) (value : Formula n) :=
  a.subst (fun j => if j=hole then value else atom j)

private theorem state_plug (a : Formula n) (hole mark : Nat) (h : a.isState=true) :
    (plug a hole (atom mark)).isState=true := by
  induction a with
  | atom j => by_cases eq : j=hole <;> simp [plug,subst,eq,isState]
  | bot | can => rfl
  | neg a ih => exact ih h
  | conj a b ia ib =>
    exact Bool.and_eq_true_iff.mpr ⟨ia (Bool.and_eq_true_iff.mp h).1,ib (Bool.and_eq_true_iff.mp h).2⟩
  | nextTime | untilF => cases h

private theorem plug_letters (a : Formula n) (hole mark : Nat) :
    ∀ x ∈ (plug a hole (atom mark)).letters, x=mark ∨ x∈a.letters := by
  induction a with
  | atom j => by_cases eq : j=hole <;> simp [plug,subst,eq,letters]
  | bot => simp [plug,subst,letters]
  | neg a ih | can _ a ih | nextTime a ih => exact ih
  | conj a b ia ib | untilF a b ia ib =>
    intro x hx
    rcases List.mem_append.mp hx with left | right
    · exact (ia x left).imp_right (List.mem_append_left _)
    · exact (ib x right).imp_right (List.mem_append_right _)

theorem formed_clause (d : WitnessData n) (ok : d.Formed) (eta : Formula n)
    (state : eta.isState=true) (free : avoids eta d.reserved=true) :
    witnessClause d eta=some ([conj d.certificate (imp d.witnessCondition eta)],eta.replace d.candidates) := by
  have names : (decide d.allNames.Nodup && eta.isState && avoids eta d.reserved)=true := by
    simp [ok.distinct,state,free]
  have tests : ((List.finRange d.inputs).all (fun j => (d.test j).isState && avoids (d.test j) d.allNames))=true :=
    List.all_eq_true.mpr (fun j _ => Bool.and_eq_true_iff.mpr ⟨ok.state j,ok.fresh j⟩)
  have templates : ((List.finRange (d.extraStates+1)).all (fun i => (d.rho i).ltlOver d.xNames &&
      (d.follow i).ltlOver (d.xNames++d.vNames)))=true :=
    List.all_eq_true.mpr (fun i _ => Bool.and_eq_true_iff.mpr ⟨ok.rho i,ok.follow i⟩)
  unfold witnessClause
  change (do
    guard ((decide d.allNames.Nodup && eta.isState && avoids eta d.reserved)=true)
    guard (((List.finRange d.inputs).all (fun j => (d.test j).isState && avoids (d.test j) d.allNames))=true)
    guard (((List.finRange (d.extraStates+1)).all (fun i => (d.rho i).ltlOver d.xNames &&
      (d.follow i).ltlOver (d.xNames++d.vNames)))=true)
    pure ([conj d.certificate (imp d.witnessCondition eta)],eta.replace d.candidates) : Option (Clause n)) = _
  simp only [names,tests,templates]
  rfl

private theorem restore (d : WitnessData n) (ok : d.Formed) (i : d.Index) (a : Formula n) (hole)
    (fresh : ∀ x∈a.letters,x∉d.allNames) :
    (plug a hole (atom (d.p i))).replace d.candidates = plug a hole (can d.coalition (d.objective i)) := by
  induction a with
  | atom j =>
    by_cases eq : j=hole
    · change (if j=hole then atom (d.p i) else atom j).replace _ =
        (if j=hole then can d.coalition (d.objective i) else atom j)
      simp only [eq,↓reduceIte]
      apply replace_key
      · simpa [WitnessData.candidates,WitnessData.pNames,List.map_map,Function.comp_def] using
          (List.nodup_append.mp ok.distinct).2.1
      · exact List.mem_map.mpr ⟨i,by simp,rfl⟩
    · have no : d.candidates.find? (fun e => e.1 == j)=none := by
        apply List.find?_eq_none.mpr
        intro e he
        obtain ⟨l,_,rfl⟩ := List.mem_map.mp he
        have neq : d.p l≠j := fun h => fresh j (by simp [letters])
          (h ▸ List.mem_append_right _ (name_mem d.p l))
        simpa using neq
      simp [plug,subst,replace,eq,no]
  | bot => rfl
  | neg a ih => exact congrArg neg (ih fresh)
  | can c a ih => exact congrArg (can c) (ih fresh)
  | nextTime a ih => exact congrArg nextTime (ih fresh)
  | conj a b ia ib | untilF a b ia ib =>
    have ea := ia (fun x hx => fresh x (List.mem_append_left _ hx))
    have eb := ib (fun x hx => fresh x (List.mem_append_right _ hx))
    first | change Formula.conj _ _ = Formula.conj _ _ | change Formula.untilF _ _ = Formula.untilF _ _
    first | exact congr (congrArg Formula.conj ea) eb | exact congr (congrArg Formula.untilF ea) eb

/-- The inner-first replacement step of c6-3, with the actual witness rule
and certificate checked. The hole may have multiple marked occurrences. -/
theorem consistent_replacement_inputs (C : Coalition n) (goal frame : Formula n) (hole : Nat)
    (state : frame.isState=true) (consistent : Consistent (plug frame hole (can C goal)))
    (context : List Nat) :
    ∃ d : WitnessData n, ∃ i : d.Index, d.coalition=C ∧ d.Formed ∧ d.objective i=goal ∧ (∀ j, d.test j∈inputs goal) ∧
      (∀ x∈context,x∉d.allNames) ∧ Provable d.certificate ∧
      Consistent (conj (plug frame hole (atom (d.p i))) d.witnessCondition) := by
  obtain ⟨d,i,coal,ok,tests,fresh,obj,cert,_⟩ := certificate_with_inputs C goal (frame.letters++context)
  have apart (x) (hx : x∈frame.letters) := fresh x (List.mem_append_left _ hx)
  let a := plug frame hole (atom (d.p i))
  have nonreserved : d.p i∉d.reserved := fun mem =>
    (List.nodup_append.mp ok.distinct).2.2 _ mem _ (name_mem d.p i) rfl
  have free : avoids (neg a) d.reserved=true := by
    apply List.all_eq_true.mpr
    intro x hx
    have no : x∉d.reserved := by
      rcases plug_letters frame hole (d.p i) x hx with rfl | h
      · exact nonreserved
      · exact fun mem => apart x h (List.mem_append_left _ mem)
    simp [no]
  have back := restore d ok i frame hole apart
  rw [coal,obj] at back
  have rule := formed_clause d ok (neg a) (state_plug frame hole (d.p i) state) free
  exact ⟨d,i,coal,ok,obj,tests,fun x hx => fresh x (List.mem_append_right _ hx),cert,
    Consistent.add_witness d a d.candidates rule cert (back.symm ▸ consistent)⟩

theorem consistent_replacement (C : Coalition n) (goal frame : Formula n) (hole : Nat)
    (state : frame.isState=true) (consistent : Consistent (plug frame hole (can C goal)))
    (context : List Nat) :
    ∃ d : WitnessData n, ∃ i : d.Index, d.coalition=C ∧ d.Formed ∧ d.objective i=goal ∧
      (∀ x∈context,x∉d.allNames) ∧ Provable d.certificate ∧
      Consistent (conj (plug frame hole (atom (d.p i))) d.witnessCondition) := by
  obtain ⟨d,i,coal,ok,obj,_,rest⟩ := consistent_replacement_inputs C goal frame hole state consistent context
  exact ⟨d,i,coal,ok,obj,rest⟩

end ATLstar.StrategicGoal
