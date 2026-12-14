import ATLstarOpt.Records
namespace ATLstar.Opt
open Automata
variable {n m : Nat}

def votes (m : Nat) : List (Vote m) :=
  (none :: (List.finRange m).flatMap (fun i => [some (i,true),some (i,false)])).flatMap
    (fun x => (FineTypes.alphabet (2*m+1)).map (Prod.mk x))
theorem votes_full (v : Vote m) : v ∈ votes m := by
  refine List.mem_flatMap.mpr ⟨v.1,?_,List.mem_map.mpr ⟨v.2,FineTypes.alphabet_mem _,rfl⟩⟩
  rcases v with ⟨_|⟨i,b⟩,_⟩
  · simp
  · cases b <;> simp

def joints (n m : Nat) : List (Joint n m) :=
  (boundedLists (votes m) n).map fun l i => l[i.val]?.getD default

theorem joints_full (d : Joint n m) : d ∈ joints n m := by
  refine List.mem_map.mpr ⟨List.ofFn d,boundedLists_full _ votes_full _ _ (by simp),?_⟩
  funext i
  simp [i.isLt]

def key (d : Joint n m) : List (Vote m) := List.ofFn d
def moveIndex (d : Joint n m) := ((joints n m).map key).idxOf (key d)

theorem lookup_move {α : Type} (d : Joint n m) (f : Joint n m → α) :
    ((joints n m).map f)[moveIndex d]?=some (f d) := by
  let xs := joints n m
  have mem : key d ∈ xs.map key := List.mem_map.mpr ⟨d,joints_full d,rfl⟩
  have h := List.idxOf_lt_length_of_mem mem
  have lt : moveIndex d < xs.length := by simpa [moveIndex,xs] using h
  have eq : (xs.map key)[moveIndex d]=key d := List.getElem_idxOf h
  have ek : key xs[moveIndex d]=key d := (List.getElem_map (f:=key) (l:=xs) (i:=moveIndex d) (h:=h)).symm.trans eq
  have same : xs[moveIndex d]=d := by
    funext i
    have hit := congrArg (fun l : List (Vote m) => l[i.val]?) ek
    simpa [key,i.isLt] using hit
  change (xs.map f)[moveIndex d]?=some (f d)
  simp only [List.getElem?_map,List.getElem?_eq_getElem lt,same,Option.map_some]

namespace Problem
open Linear.Connective
variable (T : Problem n m)
abbrev Wire := Nat × Nat × List T.X × List (List Nat)

structure Graph where
  size : Nat
  init : Fin size
  out : Fin size → T.X
  next : Fin size → Joint n m → Fin size

namespace Graph
variable {T} (H : T.Graph)
abbrev Q := Fin H.size
def machine : Machine T.X (Y n m) := ⟨H.size,H.init,fun q _ => H.next q⟩
def Wins := ∀ r y, H.machine.Run r (fun k => H.out (r k)) y → T.goal (fun k => H.out (r k)) y

def pack : T.Wire := (H.size,H.init.val,List.ofFn H.out,
  List.ofFn fun q => (joints n m).map fun d => (H.next q d).val)
def unpack (w : T.Wire) : Option T.Graph :=
  if h : w.2.1<w.1 then
    let q : Fin w.1 := ⟨_,h⟩
    some ⟨w.1,q,fun i => w.2.2.1[i.val]?.getD 0,fun i d =>
      let j := ((w.2.2.2[i.val]?.getD [])[moveIndex d]?).getD 0
      if hj : j<w.1 then ⟨j,hj⟩ else q⟩
  else none

theorem roundtrip : unpack H.pack=some H := by
  cases H with
  | mk size init out next =>
    simp only [unpack,pack,init.isLt,↓reduceDIte]
    congr 2
    · funext i
      simp [i.isLt]
    · funext i d
      simp only [List.getElem?_ofFn,dite_eq_left i.isLt,Option.getD_some,lookup_move,
        dite_eq_left (next i d).isLt]

local instance boolSome (P : Bool → Prop) [DecidablePred P] : Decidable (∃ b, P b) :=
  decidable_of_iff (P true ∨ P false) ⟨fun h => h.elim (fun p => ⟨_,p⟩) (fun p => ⟨_,p⟩),
    by rintro ⟨b,h⟩; cases b; exact Or.inr h; exact Or.inl h⟩

instance labelDec (x : T.X) (y : Joint n m) (j : Nat) : Decidable (T.label x y j) := by
  unfold label
  split <;> infer_instance

def state (q : H.Q) : LTL := allL ((List.finRange H.size).map fun i =>
  let a := LTL.atom (letterWidth T.objective + i.val)
  if i=q then a else a.neg)

def display (q : H.Q) (d : Joint n m) : LTL :=
  allL ((List.range (letterWidth T.objective)).map fun i =>
    if T.label (H.out q) d i then LTL.atom i else .neg (.atom i))

def row (q : H.Q) (d : Joint n m) : LTL :=
  .conj (H.state q) (.conj (H.display q d) (.nextTime (H.state (H.next q d))))
def rows := (List.finRange H.size).flatMap fun q => (joints n m).map (H.row q)
def legal : LTL := .neg (allL (H.rows.map LTL.neg))
def test : LTL := imp (.conj (H.state H.init) (always H.legal)) T.objective

theorem state_iff (w : LTL.Word) (q : H.Q) (k) :
    (H.state q).holds w k ↔ ∀ i : H.Q, w k (letterWidth T.objective+i.val) ↔ i=q := by
  simp only [state,holds_all,List.forall_mem_map,List.mem_finRange,forall_const]
  apply forall_congr'
  intro i
  split <;> simp_all [LTL.holds]

theorem display_iff (w : LTL.Word) (q : H.Q) (d) (k) :
    (H.display q d).holds w k ↔ ∀ j, j<letterWidth T.objective → (w k j ↔ T.label (H.out q) d j) := by
  simp only [display,holds_all,List.forall_mem_map,List.mem_range]
  apply forall_congr'
  intro i
  split <;> simp_all [LTL.holds]

theorem legal_iff (w : LTL.Word) (k) :
    H.legal.holds w k ↔ ∃ q d, (H.row q d).holds w k := by
  simp only [legal,LTL.holds,holds_all,List.forall_mem_map]
  constructor
  · intro no
    apply Classical.byContradiction
    intro fail
    apply no
    intro a mem ha
    obtain ⟨q,_,mem⟩ := List.mem_flatMap.mp mem
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp mem
    exact fail ⟨q,d,ha⟩
  · rintro ⟨q,d,h⟩ denied
    exact denied _ (List.mem_flatMap.mpr ⟨q,List.mem_finRange _,List.mem_map.mpr ⟨d,joints_full _,rfl⟩⟩) h

theorem congr_word (a : LTL) (w z : LTL.Word)
    (e : ∀ k j, j<letterWidth a → (w k j ↔ z k j)) (k) : a.holds w k ↔ a.holds z k := by
  induction a generalizing k with
  | atom => exact e _ _ (Nat.lt_succ_self _)
  | bot => rfl
  | neg _ ih => exact not_congr (ih e k)
  | nextTime _ ih => exact ih e _
  | conj _ _ ia ib | untilF _ _ ia ib =>
    have ha := ia (fun t j lt => e t j (Nat.lt_of_lt_of_le lt (Nat.le_max_left ..)))
    have hb := ib (fun t j lt => e t j (Nat.lt_of_lt_of_le lt (Nat.le_max_right ..)))
    simp only [LTL.holds,ha,hb]

end Graph
end Problem
end ATLstar.Opt
