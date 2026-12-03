import ATLstarTableToLTL
import ATLstarCertificateLanguages

/-! The two templates of c5-2 for an aperiodic numbered table. For the
follow template a failed check has a finite witness: visit h and read a
false v_h on the next letter. This uses the verified prefix construction
directly and does not require an extra rejecting state. -/
namespace ATLstar.WitnessData
open Automata LTL
variable {n : Nat} (d : WitnessData n)

def asTable (stable : Aperiodic d.delta) : Table (BitVec d.inputs) where
  State := d.Index
  states := List.finRange _
  full := fun _ => by simp
  initial := ⟨0,by omega⟩
  step := d.delta
  accept := fun U => ∃ i, d.accept i=true ∧ U i ∧ ∀ h, h<i → ¬ U h
  stable := stable

def substAtoms (f : Nat → LTL) : LTL → LTL
  | .atom j => f j
  | .bot => .bot
  | .neg a => .neg (substAtoms f a)
  | .conj a b => .conj (substAtoms f a) (substAtoms f b)
  | .nextTime a => .nextTime (substAtoms f a)
  | .untilF a b => .untilF (substAtoms f a) (substAtoms f b)

theorem subst_truth (f : Nat → LTL) (a : LTL) (w k) :
    (substAtoms f a).holds w k ↔ a.holds (fun l j => (f j).holds w l) k := by
  induction a generalizing k with
  | atom | bot => rfl
  | neg a ih => exact not_congr (ih k)
  | conj a b ia ib => exact and_congr (ia k) (ib k)
  | nextTime a ih => exact ih _
  | untilF a b ia ib => simp only [substAtoms,holds,ia,ib]

private def mask (xs : List Nat) := substAtoms (fun j => if j∈xs then .atom j else .bot)
private def restrictWord (xs : List Nat) (w : Word) : Word := fun k j => j∈xs ∧ w k j

private theorem mask_truth (xs : List Nat) (a : LTL) (w k) :
    (mask xs a).holds w k ↔ a.holds (restrictWord xs w) k := by
  apply (subst_truth ..).trans
  have eq : (fun l j => (if j∈xs then .atom j else .bot : LTL).holds w l)=restrictWord xs w := by
    funext l j
    by_cases mem : j∈xs <;> simp [mem,restrictWord,holds]
  rw [eq]

private theorem mask_over (xs : List Nat) (a : LTL) :
    ((mask xs a).embed (n:=n)).ltlOver xs=true := by
  induction a with
  | atom j => by_cases mem : j∈xs <;> simp [mask,substAtoms,mem,embed,Formula.ltlOver]
  | bot => rfl
  | neg a ih | nextTime a ih => exact ih
  | conj a b ia ib | untilF a b ia ib => exact Bool.and_eq_true_iff.mpr ⟨ia,ib⟩

private theorem input_restrict (xs : List Nat) (w : Word) (inc : ∀ i, d.x i∈xs) :
    d.inputStream (restrictWord xs w)=d.inputStream w := by
  funext k
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have eq := (d.inputStream_bit (restrictWord xs w) k ⟨j,hj⟩).trans
    ((show restrictWord xs w k (d.x ⟨j,hj⟩) ↔ w k (d.x ⟨j,hj⟩) from
      ⟨And.right,fun h => ⟨inc _,h⟩⟩).trans (d.inputStream_bit w k ⟨j,hj⟩).symm)
  change (d.inputStream (restrictWord xs w) k)[j]=true ↔ (d.inputStream w k)[j]=true at eq
  grind

private theorem at_zero_run (stable) (input) (i : d.Index) (k) :
    (d.asTable stable).atOffset input i 0 k = d.run input i k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change d.delta ((d.asTable stable).atOffset input i 0 k) (input (0+k)) = d.delta _ (input k)
    rw [ih,Nat.zero_add]

private theorem raw_templates (stable : Aperiodic d.delta) : ∃ rho follow : d.Index → LTL,
    ∀ w i, ( (rho i).holds w 0 ↔ d.Accepts (d.run (d.inputStream w) i)) ∧
      ((follow i).holds w 0 ↔ ∀ j, w (j+1) (d.v (d.run (d.inputStream w) i j))) := by
  let M := d.asTable stable
  let name := BitVec.ofNat d.inputs
  let D := List.range (2^d.inputs)
  let ren := fun j => if h : j<d.inputs then LTL.atom (d.x ⟨j,h⟩) else .bot
  let test := fun a => substAtoms ren (bitTest (name a))
  have code (b : BitVec d.inputs) : b.toNat∈D := List.mem_range.mpr b.isLt
  have onto (b : BitVec d.inputs) : b∈D.map name := List.mem_map.mpr ⟨b.toNat,code b,by simp [name]⟩
  obtain ⟨V,rho,meaning⟩ := M.visits_and_formulas_of_encoding D name test onto
  let follow := fun i => LTL.neg (someTest M.states (fun h => V i h (.nextTime (.neg (.atom (d.v h))))))
  refine ⟨rho,follow,?_⟩
  intro w i
  let input := d.inputStream w
  have test_ok (a k) : (test a).holds w k ↔ input k=name a := by
    refine (subst_truth ..).trans (bitTest_correct _ _ _ ?_ k)
    intro l j hj
    simpa [ren,hj,holds,input] using d.inputStream_bit w l ⟨j,hj⟩
  have ex : MonoidTable.Exclusive D test w := by
    intro a ma b mb k ha hb
    have eq := ((test_ok a k).mp ha).symm.trans ((test_ok b k).mp hb)
    simpa [name,Nat.mod_eq_of_lt (List.mem_range.mp ma),Nat.mod_eq_of_lt (List.mem_range.mp mb)]
      using congrArg BitVec.toNat eq
  have all (k) : ∃ a∈D, (test a).holds w k :=
    ⟨(input k).toNat,code _,(test_ok _ _).mpr (by simp [name])⟩
  obtain ⟨visits,accept⟩ := meaning input w ex all (fun a _ k h => ((test_ok a k).mp h).symm)
  have eq : M.atOffset input i 0 = d.run input i := funext (d.at_zero_run stable input i)
  refine ⟨(accept i 0).trans ?_,?_⟩
  · rw [eq]
    rfl
  · change (¬ (someTest _ _).holds w 0) ↔ _
    rw [someTest_holds]
    constructor
    · intro ok j
      apply Classical.byContradiction
      intro bad
      exact ok ⟨_,M.full (d.run input i j),(visits i _ _ 0).mpr
        ⟨j,congrFun eq j,by simpa [holds] using bad⟩⟩
    · rintro all ⟨r,_,bad⟩
      obtain ⟨j,hit,hm⟩ := (visits i _ _ 0).mp bad
      rw [eq] at hit
      change ¬ w (0+j+1) (d.v r) at hm
      exact hm (by rw [Nat.zero_add,← hit]; exact all j)

theorem on_embed (w : Word) (a : LTL) : OnWord w (a.embed (n:=n)) ↔ a.holds w 0 := by
  have h := LTL.holds_inst (LTL.chain.{0} n w) (LTL.chainPath n w) Formula.atom a 0
  rw [Formula.subst_id] at h
  exact h

/-- Build the two alphabet-checked templates for any aperiodic numbered
transition table. Its coalition, test formulas and names are parameters. -/
theorem templates_of_aperiodic (stable : Aperiodic d.delta) :
    ∃ rho follow : d.Index → Formula n,
      (∀ i, (rho i).ltlOver d.xNames=true ∧ (follow i).ltlOver (d.xNames++d.vNames)=true) ∧
      ({d with rho,follow} : WitnessData n).TemplateLanguages ∧
      Linear.Hilbert (Linear.erase ({d with rho,follow} : WitnessData n).certificate) := by
  obtain ⟨rawR,rawF,correct⟩ := d.raw_templates stable
  let xs := d.xNames
  let both := xs++d.vNames
  let rho := fun i => ((mask xs (rawR i)).embed (n:=n))
  let follow := fun i => ((mask both (rawF i)).embed (n:=n))
  let c := {d with rho,follow}
  have bounded (i) : (rho i).ltlOver xs=true ∧ (follow i).ltlOver both=true := ⟨mask_over ..,mask_over ..⟩
  have lang : c.TemplateLanguages := by
    intro w i
    have xi (l) : d.x l∈xs := name_mem d.x l
    have xBoth (l) : d.x l∈both := List.mem_append_left _ (xi l)
    have vi (l) : d.v l∈both := List.mem_append_right _ (name_mem d.v l)
    have same : c.run (c.inputStream w) i = d.run (d.inputStream w) i := by
      funext j
      induction j with
      | zero => rfl
      | succ j ih => exact congrArg (fun q => d.delta q (d.inputStream w j)) ih
    change (OnWord w (rho i) ↔ c.Accepts (c.run (c.inputStream w) i)) ∧
      (OnWord w (follow i) ↔ ∀ j, w (j+1) (c.v (c.run (c.inputStream w) i j)))
    rw [same]
    constructor
    · refine (on_embed ..).trans ((mask_truth ..).trans ?_)
      have meaning := (correct (restrictWord xs w) i).1
      rw [d.input_restrict xs w xi] at meaning
      exact meaning
    · refine (on_embed ..).trans ((mask_truth ..).trans ?_)
      have meaning := (correct (restrictWord both w) i).2
      rw [d.input_restrict both w xBoth] at meaning
      exact meaning.trans (forall_congr' (fun j => ⟨And.right,fun h => ⟨vi _,h⟩⟩))
  exact ⟨rho,follow,bounded,lang,c.linear_certificate_of_languages
    (fun i => Formula.pure_of_alphabet (bounded i).1) (fun i => Formula.pure_of_alphabet (bounded i).2) lang⟩

end ATLstar.WitnessData
