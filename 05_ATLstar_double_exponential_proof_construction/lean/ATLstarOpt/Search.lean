import ATLstarOpt.GraphTest

namespace ATLstar.Opt
open ProofEnumeration Formula
universe u
variable {n m : Nat}

def task (a : Formula n) : Problem n (slots (allPaths a)).length :=
  ⟨allPaths a,(slots (allPaths a)).get,fun _ h => List.mem_iff_get.mp h⟩

abbrev Answer (a : Formula n) := Sum (List (Instruction n)) (task a).Graph

def Correct (a : Formula n) : Answer a → Prop
  | .inl p => check p a=true ∧ specials p=[.ws,.mf] ∧ Valid.{u} a
  | .inr H =>
    let M := (task a).model H.machine H.out
    M.IsFinite ∧ ∃ w : M.Path, w.val 0=H.init ∧ ¬ M.Holds a w 0

theorem refutation (a : Formula n) (H : (task a).Graph) (win : H.Wins) :
    Correct.{u} a (.inr H) := by
  let T := task a
  let M := T.model H.machine H.out
  let v := M.fromState H.init
  have run : H.machine.Run v.val (fun k => H.out (v.val k)) (fun k => (v.property k).choose) :=
    ⟨rfl,fun k => (v.property k).choose_spec.symm⟩
  have no : ¬M.Holds (allPaths a) v 0 := mt (T.truth H.machine H.out win T.target T.cover v rfl 0).mpr
    (win _ _ run).1
  refine ⟨⟨⟨H.size,id,fun q => ⟨q,rfl⟩⟩,fun _ _ => finite_vote⟩,?_⟩
  apply Classical.byContradiction
  intro fail
  exact no ((M.holds_allPaths ..).mpr fun w eq => Classical.byContradiction (fun h => fail ⟨w,eq,h⟩))

def trial (a : Formula n) (k : Nat) : Option (Answer a) :=
  if verify a k then
    (decode (α:=List (Instruction n)) k).map Sum.inl
  else do
    let (wire,j) ← decode (α:=(task a).Wire × Nat) k
    let H ← Problem.Graph.unpack (T:=task a) wire
    guard (verify (H.test.embed (n:=1)) j)
    return .inr H

theorem trial_correct (a : Formula n) (k) (ans) (ok : trial a k=some ans) :
    Correct.{u} a ans := by
  unfold trial at ok
  split at ok
  · rename_i yes
    obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp ok
    simp only [verify,hp,Bool.and_eq_true,decide_eq_true_eq] at yes
    exact ⟨yes.1,yes.2,sound (check_sound yes.1)⟩
  · cases h : decode (α:=(task a).Wire × Nat) k with
    | none => simp [h] at ok
    | some pair =>
      obtain ⟨wire,j⟩ := pair
      cases e : Problem.Graph.unpack (T:=task a) wire with
      | none => simp [h,e] at ok
      | some H =>
        by_cases pass : verify (H.test.embed (n:=1)) j=true
        · simp [h,e,pass,guard] at ok
          subst ans
          exact refutation a H (H.certifiable.mpr ⟨j,pass⟩)
        · simp [h,e,pass,guard] at ok
          cases ok

theorem trial_exists (a : Formula n) : ∃ k, (trial a k).isSome=true := by
  classical
  by_cases h : Valid.{0} a
  · obtain ⟨k,ok⟩ := (verify_iff a).mp h
    have e := ok
    unfold verify at e
    split at e
    · contradiction
    · rename_i p hp
      exact ⟨k,by simp [trial,ok,hp]⟩
  · have none (k) : verify a k≠true := fun yes => h ((verify_iff a).mpr ⟨k,yes⟩)
    let T := task a
    obtain ⟨D,⟨f,win⟩|⟨g,win⟩⟩ := T.determined
    · let H : T.Graph := ⟨D.size,D.init,f,fun q y => D.step q (f q) y⟩
      have ok : H.Wins := win
      obtain ⟨j,proof⟩ := H.certifiable.mp ok
      refine ⟨encode (H.pack,j),?_⟩
      unfold trial
      rw [ite_eq_right (none _)]
      simp only [decode_encode,Option.bind_eq_bind,Option.bind,H.roundtrip,guard,proof,↓reduceIte]
      rfl
    · have normal := assemble a (T.requests D g) (T.updates D g) (T.wf D g) (T.checked D g rfl)
        (T.comp_proof D g) (discharge rfl _ (T.xi D g win) (universal_all T))
      exact (h (sound normal.provable)).elim

/-- A witness is used only in the termination proof. The executable loop
tests consecutive integers and returns the first successful certificate. -/
private def seek {α : Type} (test : Nat → Option α) (limit : ∃ k, (test k).isSome=true)
    (i : Nat) (hi : i ≤ limit.choose) : {x : α // ∃ k, test k=some x} :=
  match h : test i with
  | some x => ⟨x,i,h⟩
  | none => seek test limit (i+1) (by
      have ne : i≠limit.choose := by
        intro e
        have eq := limit.choose_spec
        rw [← e,h] at eq
        contradiction
      omega)
termination_by limit.choose-i
decreasing_by
  have ne : i≠limit.choose := by
    intro e
    have eq := limit.choose_spec
    rw [← e,h] at eq
    contradiction
  omega

def search (a : Formula n) : Answer a :=
  (seek (trial a) (trial_exists a) 0 (Nat.zero_le _)).val

theorem search_correct (a : Formula n) : Correct.{u} a (search a) := by
  obtain ⟨k,h⟩ := (seek (trial a) (trial_exists a) 0 (Nat.zero_le _)).property
  exact trial_correct _ k _ h

end ATLstar.Opt
