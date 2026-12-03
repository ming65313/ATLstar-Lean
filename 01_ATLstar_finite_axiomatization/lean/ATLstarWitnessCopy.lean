import ATLstarProduct

/-! Construction of the copied model of section s6-5. The incoming joint move
determines all witness bits simultaneously, one per automaton index. -/
namespace ATLstar.WitnessData
universe u
open Formula
variable {n : Nat} (d : WitnessData n)
def eNames := (List.finRange (d.extraStates+1)).map d.e
def pNames := (List.finRange (d.extraStates+1)).map d.p
def reserved := d.xNames ++ d.zNames ++ d.vNames ++ d.eNames
def allNames := d.reserved ++ d.pNames
def candidates := (List.finRange (d.extraStates+1)).map (fun i => (d.p i, can d.coalition (d.objective i)))

structure Formed : Prop where
  distinct : d.allNames.Nodup
  state : ∀ i, (d.test i).isState = true
  fresh : ∀ i, avoids (d.test i) d.allNames = true
  rho : ∀ i, (d.rho i).ltlOver d.xNames = true
  follow : ∀ i, (d.follow i).ltlOver (d.xNames ++ d.vNames) = true

theorem Formed.templates {d : WitnessData n} (ok : d.Formed) :
    (d.xNames ++ d.zNames ++ d.vNames).Nodup :=
  (List.nodup_append.mp (List.nodup_append.mp ok.distinct).1).1

private theorem injName {m} {f : Fin m → Nat} (h : ((List.finRange m).map f).Nodup)
    {i j} (eq : f i = f j) : i=j := by
  apply Fin.ext
  apply h.eq_of_getElem_eq (by simp) (by simp)
  simpa using eq

variable (M : CGS.{u} n) (P : d.Policies M)

/-- On a winning state retain the coalition choice. On a losing state retain
the actual joint action chosen as the response to an announced move. -/
def mark (q : d.Index) (s : M.State) (j : M.Joint s) :=
  (P.positive q s → M.Agrees j (P.move q s)) ∧
  (¬ P.positive q s → ∃ x, P.respond q s x = j)

abbrev Register := ULift.{u} (d.Index → Prop)

def copies : CGS.CopyData M (d.Register.{u}) where
  initial := ⟨fun _ => False⟩
  update := fun s _ j => ⟨fun q => d.mark M P q s j⟩
  value := fun a (s,b) =>
    (∃ i, d.p i = a ∧ P.positive i s) ∨ (∃ i, d.e i = a ∧ b.down i) ∨
    ((∀ i, d.p i ≠ a) ∧ (∀ i, d.e i ≠ a) ∧ M.value a s)

variable (ok : d.Formed)
include ok
private theorem ep (h i) : d.e h ≠ d.p i :=
  (List.nodup_append.mp ok.distinct).2.2 _ (List.mem_append_right _ (name_mem d.e h)) _ (name_mem d.p i)

theorem readP (z : (d.copies M P).model.State) (q) :
    (d.copies M P).value (d.p q) z ↔ P.positive q z.1 := by
  constructor
  · rintro (⟨i,eq,pos⟩ | ⟨i,eq,_⟩ | ⟨none,_,_⟩)
    · exact injName (List.nodup_append.mp ok.distinct).2.1 eq ▸ pos
    · exact (d.ep ok i q eq).elim
    · exact (none q rfl).elim
  · exact fun h => Or.inl ⟨q,rfl,h⟩

theorem readE (z : (d.copies M P).model.State) (q) :
    (d.copies M P).value (d.e q) z ↔ z.2.down q := by
  constructor
  · rintro (⟨i,eq,_⟩ | ⟨i,eq,bit⟩ | ⟨_,none,_⟩)
    · exact (d.ep ok q i eq.symm).elim
    · exact injName (List.nodup_append.mp (List.nodup_append.mp ok.distinct).1).2.1 eq ▸ bit
    · exact (none q rfl).elim
  · exact fun h => Or.inr (Or.inl ⟨q,rfl,h⟩)

omit ok in
theorem readOther (p : Nat) (hp : ∀ i, d.p i ≠ p) (he : ∀ i, d.e i ≠ p) (z) :
    (d.copies M P).value p z ↔ M.value p z.1 := by
  constructor
  · rintro (⟨i,eq,_⟩ | ⟨i,eq,_⟩ | ⟨_,_,v⟩)
    · exact (hp i eq).elim
    · exact (he i eq).elim
    · exact v
  · exact fun h => Or.inr (Or.inr ⟨hp,he,h⟩)

omit ok in
theorem projectFresh {a : Formula n} (fresh : avoids a d.allNames = true) (w k) :
    (d.copies M P).model.Holds a w k ↔ M.Holds a ((d.copies M P).project w) k := by
  apply (d.copies M P).holds_project (fun p => p ∉ d.allNames) _ a (by simpa [avoids] using fresh)
  intro p hp z
  exact d.readOther M P p (fun i eq => hp (eq ▸ List.mem_append_right _ (name_mem d.p i)))
    (fun i eq => hp (eq ▸ List.mem_append_left _ (List.mem_append_right _ (name_mem d.e i)))) z

theorem input_project (z : (d.copies M P).model.State) :
    d.inputAt (d.copies M P).model z = d.inputAt M z.1 := by
  let D := d.copies M P
  apply BitVec.eq_of_getElem_eq
  intro j hj
  let i : Fin d.inputs := ⟨j,hj⟩
  have test := (d.projectFresh M P (ok.fresh i) (D.model.fromState z) 0).trans
    (M.holds_at_state (ok.state i) _ _)
  have bits := ((d.inputAt_bit D.model z i).trans test).trans (d.inputAt_bit M z.1 i).symm
  change (d.inputAt D.model z)[j] = true ↔ (d.inputAt M z.1)[j] = true at bits
  grind

theorem track_project (q) (w : (d.copies M P).model.Path) (k) :
    (d.copies M P).model.track (d.advance (d.copies M P).model) q w k =
    M.track (d.advance M) q ((d.copies M P).project w) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [CGS.track_next,CGS.track_next,ih]
    exact congrArg _ (d.input_project M P ok (w.val k))

theorem witness_in_copy (cert : Valid.{u} d.certificate) :
    ∀ (w : (d.copies M P).model.Path) k, (d.copies M P).model.Holds d.witnessCondition w k := by
  classical
  let D := d.copies M P
  let N := D.model
  intro w k
  apply (N.holds_allPaths _ w k).mpr
  intro v _
  apply (N.holds_always _ v 0).mpr
  intro t _
  apply (N.holds_andList _ v t).mpr
  intro f mem
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp mem
  constructor
  · apply (N.holds_andList _ v t).mpr
    intro one occ
    obtain ⟨bs,_,rfl⟩ := List.mem_map.mp occ
    apply (N.holds_imp _ _ v t).mpr
    intro pattern
    let z := v.val t
    have bits : bs = d.inputAt M z.1 := by
      apply BitVec.eq_of_getElem_eq
      intro j hj
      let l : Fin d.inputs := ⟨j,hj⟩
      have eq := ((d.holds_pattern N v bs d.test t).mp pattern l).symm.trans
        ((N.holds_at_state (ok.state l) v t).trans (d.inputAt_bit N z l).symm)
      rw [d.input_project M P ok z] at eq
      change bs[j] = true ↔ (d.inputAt M z.1)[j] = true at eq
      grind
    subst bs
    constructor
    · apply (N.holds_imp _ _ v t).mpr
      intro pos
      have win := (d.readP M P ok z q).mp pos
      apply (N.holds_step (a := conj (atom _) (atom _)) rfl _ v t).mpr
      refine ⟨P.move q z.1,fun j agree => ⟨?_,?_⟩⟩
      · exact (d.readE M P ok (N.outcome z j) q).mpr ⟨fun _ => agree,fun no => (no win).elim⟩
      · exact (d.readP M P ok (N.outcome z j) (d.advance M q z.1)).mpr (P.winClosed q _ win j agree)
    · apply (N.holds_imp _ _ v t).mpr
      intro noLetter
      have loss : ¬ P.positive q z.1 := fun h => noLetter ((d.readP M P ok z q).mpr h)
      apply (N.holds_dualStep (a := conj (atom _) (neg (atom _))) rfl _ v t).mpr
      intro x
      refine ⟨P.respond q z.1 x,P.agrees q z.1 x,?_,?_⟩
      · exact (d.readE M P ok (N.outcome z (P.respond q z.1 x)) q).mpr ⟨fun h => (loss h).elim,fun _ => ⟨x,rfl⟩⟩
      · exact fun h => P.loseClosed q _ loss x ((d.readP M P ok (N.outcome z (P.respond q z.1 x)) (d.advance M q z.1)).mp h)
  · apply (N.holds_allPaths _ v t).mpr
    intro path _
    apply (N.holds_imp _ _ path 0).mpr
    intro marked
    let base := D.project path
    let r := M.track (d.advance M) q base
    have meaning := d.template_meaning N cert ok.templates ok.state ok.follow q path
    have same : N.track (d.advance N) q path = r := funext (d.track_project M P ok q path)
    have objective : N.Holds (d.objective q) path 0 ↔ d.Accepts r := (meaning.1 (ok.rho q)).trans
      (iff_of_eq (congrArg d.Accepts same))
    have markAt (j) : (path.val (j+1)).2.down (r j) := by
      rw [← congrFun same j]
      exact (d.readE M P ok _ _).mp (meaning.2.mp marked j)
    have act (j) : ∃ a : M.Joint (base.val j), M.outcome _ a = base.val (j+1) ∧
        d.mark M P (r j) (base.val j) a := by
      obtain ⟨a,eq⟩ := path.property j
      exact ⟨a,congrArg Prod.fst eq,by have bit := markAt j; rw [← eq] at bit; exact bit⟩
    apply (N.holds_iff _ _ path 0).mpr
    rw [objective]
    constructor
    · intro letter
      have win := (d.readP M P ok _ _).mp letter
      have invariant (j) : P.positive (r j) (base.val j) := by
        induction j with
        | zero => exact win
        | succ j ih =>
          obtain ⟨a,out,h⟩ := act j
          change P.positive (M.track _ _ _ (j+1)) _
          rw [M.track_next,← out]
          exact P.winClosed _ _ ih a (h.1 ih)
      exact P.winPath q base win (fun j => by
        obtain ⟨a,out,h⟩ := act j
        exact ⟨a,h.1 (invariant j),out⟩)
    · intro accepts
      apply Classical.byContradiction
      intro no
      have loss : ¬ P.positive q (base.val 0) := fun h => no ((d.readP M P ok _ _).mpr h)
      have invariant (j) : ¬ P.positive (r j) (base.val j) := by
        induction j with
        | zero => exact loss
        | succ j ih =>
          obtain ⟨a,out,h⟩ := act j
          obtain ⟨x,resp⟩ := h.2 ih
          change ¬ P.positive (M.track _ _ _ (j+1)) _
          rw [M.track_next,← (congrArg (M.outcome _) resp).trans out]
          exact P.loseClosed _ _ ih x
      exact P.losePath q base loss (fun j => by
        obtain ⟨a,out,h⟩ := act j
        obtain ⟨x,resp⟩ := h.2 (invariant j)
        exact ⟨x,(congrArg (M.outcome _) resp).trans out⟩) accepts

end ATLstar.WitnessData

