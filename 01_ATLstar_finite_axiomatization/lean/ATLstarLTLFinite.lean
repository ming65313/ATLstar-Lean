import ATLstarLTL

/-! Finite countermodels for pure path formulas. A finite branching CGS can
carry every infinite word on a fixed finite alphabet on one of its paths;
the chosen path does not have to be ultimately periodic. -/
namespace ATLstar.LTL
universe u
open Formula
variable {n : Nat}

/-- One designated agent chooses the entire next letter valuation. -/
def wordArena (a : Fin n) (letters : List Nat) : CGS.{u} n where
  State := ULift.{u} (BitVec letters.length)
  inhabitedState := ⟨⟨0⟩⟩
  Action := fun _ _ => ULift.{u} (BitVec letters.length)
  inhabitedAction := fun _ _ => ⟨⟨0⟩⟩
  outcome := fun _ act => act a
  value := fun p s => s.down.getLsbD (letters.idxOf p) = true

theorem wordArena_finite (a : Fin n) (letters : List Nat) :
    (wordArena.{u} a letters).IsFinite := by
  have bits : CGS.FinitelyMany (ULift.{u} (BitVec letters.length)) :=
    ⟨2^letters.length,fun i => ⟨BitVec.ofNat _ i.val⟩,fun s =>
      ⟨⟨s.down.toNat,s.down.isLt⟩,by cases s; simp⟩⟩
  exact ⟨bits,fun _ _ => bits⟩

private noncomputable def encode (letters : List Nat) (valuation : Nat → Prop) : BitVec letters.length := by
  classical
  exact (BitVec.ofBoolListLE (letters.map (fun p => decide (valuation p)))).cast (by simp)

private theorem read_encode (letters : List Nat) {p : Nat} (mem : p∈letters) (valuation : Nat → Prop) :
    (encode letters valuation).getLsbD (letters.idxOf p) = true ↔ valuation p := by
  classical
  have bound := List.idxOf_lt_length_iff.mpr mem
  simp only [encode,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD]
  simp [bound,List.getElem_idxOf]

noncomputable def wordPath (a : Fin n) (letters : List Nat) (w : Word) : (wordArena.{u} a letters).Path :=
  ⟨fun k => ⟨encode letters (w k)⟩,fun k => ⟨fun _ => ⟨encode letters (w (k+1))⟩,rfl⟩⟩

theorem wordPath_holds (a : Fin n) (letters : List Nat) (w : Word) (f : LTL)
    (cover : ∀ p ∈ (f.embed (n:=n)).letters, p∈letters) (k) :
    (wordArena.{u} a letters).Holds f.embed (wordPath a letters w) k ↔ f.holds w k := by
  induction f generalizing k with
  | atom p => exact read_encode letters (cover p (by simp [Formula.letters,embed])) (w k)
  | bot => rfl
  | neg f ih => exact not_congr (ih cover k)
  | conj f g ih jh =>
    exact and_congr (ih (fun p hp => cover _ (List.mem_append_left _ hp)) k)
      (jh (fun p hp => cover _ (List.mem_append_right _ hp)) k)
  | nextTime f ih => exact ih cover (k+1)
  | untilF f g ih jh =>
    have left := ih (fun p hp => cover _ (List.mem_append_left _ hp))
    have right := jh (fun p hp => cover _ (List.mem_append_right _ hp))
    simp only [embed,CGS.Holds,holds,left,right]

theorem finiteValid_embed_iff (hn : 0<n) (f : LTL) :
    FiniteValid.{u} (f.embed (n:=n)) ↔ Valid.{u} (f.embed (n:=n)) := by
  refine ⟨fun all => (valid_embed_iff n f).mpr ?_,valid_to_finiteValid⟩
  intro w k
  let a : Fin n := ⟨0,hn⟩
  let letters := (f.embed (n:=n)).letters
  exact (wordPath_holds.{u} a letters w f (fun _ h => h) k).mp
    (all _ (wordArena_finite a letters) (wordPath a letters w) k)

theorem finiteValid_of_pure_iff (hn : 0<n) (f : Formula n) (alphabet : List Nat)
    (pure : f.ltlOver alphabet = true) : FiniteValid.{u} f ↔ Valid.{u} f := by
  obtain ⟨g,rfl⟩ := of_ltlOver f alphabet pure
  exact finiteValid_embed_iff hn g

end ATLstar.LTL

