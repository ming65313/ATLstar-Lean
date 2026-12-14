import ATLstarOpt.Linear
import ATLstarFineTypes
namespace ATLstar.Opt
variable {n m : Nat}
abbrev Vote (m : Nat) := Option (Fin m × Bool) × BitVec (2*m+1)
abbrev Joint (n m : Nat) := Fin n → Vote m

theorem finite_vote : CGS.FinitelyMany (Vote m) := by
  let pool := none :: (List.finRange m).flatMap (fun i => [some (i,true),some (i,false)])
  have full (x : Option (Fin m × Bool)) : x ∈ pool := by
    rcases x with _ | ⟨i,b⟩
    · simp [pool]
    · cases b <;> simp [pool]
  let xs := pool.flatMap (fun x => (FineTypes.alphabet (2*m+1)).map (Prod.mk x))
  exact ⟨xs.length,xs.get,fun v => List.mem_iff_get.mp (List.mem_flatMap.mpr
    ⟨v.1,full _,List.mem_map.mpr ⟨v.2,FineTypes.alphabet_mem _,rfl⟩⟩)⟩

private def tally {k} (f : Fin n → BitVec k) (xs : List (Fin n)) := xs.foldr (fun i acc => f i ^^^ acc) 0

private theorem flip_tally {k} (f : Fin n → BitVec k) (i : Fin n) (d : BitVec k)
    (xs : List (Fin n)) (nd : xs.Nodup) :
    tally (fun j => if j=i then f j ^^^ d else f j) xs =
      if i∈xs then tally f xs ^^^ d else tally f xs := by
  induction xs with
  | nil => simp [tally]
  | cons h xs ih =>
    change (if h=i then _ else f h) ^^^ tally _ xs = if i∈h::xs then _ else _
    rw [ih (List.nodup_cons.mp nd).2]
    by_cases eq : h=i
    · subst h
      have no := (List.nodup_cons.mp nd).1
      simp [tally,no,BitVec.xor_assoc,BitVec.xor_comm]
    · by_cases mem : i∈xs <;> simp [tally,eq,Ne.symm eq,mem,BitVec.xor_assoc]



def ticket (i : Fin m) (b : Bool) := BitVec.ofNat (2*m+1) (2*i.val+b.toNat)
theorem ticket_inj {i j : Fin m} {a b : Bool} (eq : ticket i a=ticket j b) : i=j ∧ a=b := by
  have fits (l : Fin m) (x : Bool) : 2*l.val+x.toNat < 2^(2*m+1) :=
    Nat.lt_trans (by cases x <;> simp <;> omega : 2*l.val+x.toNat < 2*m+1) Nat.lt_two_pow_self
  have e := congrArg BitVec.toNat eq
  simp only [ticket,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (fits _ _)] at e
  cases a <;> cases b <;> simp at * <;> omega

abbrev InC (c : Coalition n) (a : Fin n) := c.getLsbD a.val=true
theorem member {c : Coalition n} (ne : c≠0) : ∃ a, InC c a := by
  apply Classical.byContradiction
  intro no
  apply ne
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have h : c[j] ≠ true := fun p => no ⟨⟨j,hj⟩,p⟩
  simp [h]

variable (R : Family n m) (d : Joint n m)
def support (i : Fin m) (b : Bool) := (R i).pos=true ∧ (R i).C≠0 ∧
  ∀ a, InC (R i).C a → (d a).1 = some (i,b)

def mark (i : Fin m) (b : Bool) := support R d i b ∨
  ((R i).pos=false ∧ tally (fun a => (d a).2) (List.finRange n) = ticket i b ∧
    ∀ j t, support R d j t → ∀ a, InC (R j).C a → InC (R i).C a)

theorem exclusive (i) : mark R d i true → ¬ mark R d i false := by
  rintro (p|p) (q|q)
  · obtain ⟨a,ha⟩ := member p.2.1
    have := (p.2.2 a ha).symm.trans (q.2.2 a ha)
    simp at this
  · exact Bool.noConfusion (p.1.symm.trans q.1)
  · exact Bool.noConfusion (p.1.symm.trans q.1)
  · exact Bool.noConfusion (ticket_inj (p.2.1.symm.trans q.2.1)).2

theorem compatible_marks {i j b t} (hi : mark R d i b) (hj : mark R d j t)
    (bad : (R i).conflict (R j)=true) : i=j := by
  rcases hi with p|p <;> rcases hj with q|q <;> simp [Request.conflict,p.1,q.1] at bad
  · obtain ⟨a,ha,hb⟩ := bad
    exact (Prod.mk.inj (Option.some.inj ((p.2.2 a ha).symm.trans (q.2.2 a hb)))).1
  · obtain ⟨a,ha,hb⟩ := bad
    have := q.2.2 i b p a ha
    exact Bool.noConfusion (this.symm.trans hb)
  · exact (ticket_inj (p.2.1.symm.trans q.2.1)).1

theorem respond (i : Fin m) (b : Bool) (neg : (R i).pos=false) (ng : (R i).C≠ ~~~0) :
    ∃ e : Joint n m, (∀ a, InC (R i).C a → e a=d a) ∧ mark R e i b := by
  have outsider : ∃ j, ¬InC (R i).C j := by
    apply Classical.byContradiction
    intro no
    apply ng
    apply BitVec.eq_of_getElem_eq
    intro a h
    have yes : (R i).C[a]=true := Classical.byContradiction (fun miss => no ⟨⟨a,h⟩,miss⟩)
    simp [yes]
  obtain ⟨j,out⟩ := outsider
  let votes := fun a => if InC (R i).C a then (d a).1 else none
  let f := fun a => (d a).2
  let old := tally f (List.finRange n)
  let diff := old ^^^ ticket i b
  let g := fun a => if a=j then f a ^^^ diff else f a
  let e : Joint n m := fun a => (votes a,g a)
  refine ⟨e,?_,.inr ⟨neg,?_,?_⟩⟩
  · intro a ha
    have ne : a≠j := fun eq => out (eq ▸ ha)
    simp only [e,votes,ite_eq_left ha,g,ite_eq_right ne,f]
  · change tally g _ = _
    rw [show tally g (List.finRange n)=_ from flip_tally f j diff _ (List.nodup_finRange n)]
    simp only [List.mem_finRange,↓reduceIte]
    change old ^^^ (old ^^^ ticket i b) = _
    rw [← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor]
  · intro l t sup a ha
    have eq := sup.2.2 a ha
    apply Classical.byContradiction
    intro no
    simp [e,votes,no] at eq

local instance boolAll (P : Bool → Prop) [DecidablePred P] : Decidable (∀ b, P b) :=
  decidable_of_iff (P true ∧ P false) ⟨fun h b => by cases b; exact h.2; exact h.1,fun h => ⟨h _,h _⟩⟩
local instance supDec (R : Family n m) (d : Joint n m) (i b) : Decidable (support R d i b) := by
  unfold support InC
  infer_instance
instance markDec (R : Family n m) (d : Joint n m) (i b) : Decidable (mark R d i b) := by
  unfold mark
  simp only [InC]
  infer_instance

end ATLstar.Opt

