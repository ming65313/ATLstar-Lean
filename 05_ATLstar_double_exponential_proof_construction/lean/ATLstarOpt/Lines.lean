import ATLstarOpt.Search
namespace ATLstar.Opt
open Formula
universe u
variable {n : Nat}
local notation "F" => Formula n

/-- A reference of zero denotes the preceding line. Older lines have
larger indices. The conclusion is written out and checked independently. -/
structure Line (n : Nat) where
  rule : Instruction n
  refs : List Nat
  result : Formula n

def fetch (prev : List F) : List Nat → Option (List F)
  | [] => some []
  | i::rest => return (← prev[i]?) :: (← fetch prev rest)

theorem fetch_mem (prev : List F) (refs : List Nat) (ps : List F)
    (h : fetch prev refs=some ps) : ps ⊆ prev ∧ refs.length=ps.length := by
  induction refs generalizing ps with
  | nil => simp [fetch] at h; simp [h]
  | cons i refs ih =>
    cases e : prev[i]? with
    | none => simp [fetch,e] at h
    | some a =>
      cases r : fetch prev refs with
      | none => simp [fetch,e,r] at h
      | some tail =>
        simp [fetch,e,r] at h
        subst ps
        have t := ih tail r
        exact ⟨List.cons_subset.mpr ⟨List.mem_of_getElem? e,t.1⟩,congrArg Nat.succ t.2⟩

theorem fetch_indices (prev ps : List F) (h : ps ⊆ prev) :
    fetch prev (ps.map prev.idxOf)=some ps := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    have lt := List.idxOf_lt_length_of_mem (h (List.mem_cons_self ..))
    have get : prev[prev.idxOf a]?=some a := List.getElem?_eq_some_iff.mpr ⟨lt,List.getElem_idxOf lt⟩
    simp [fetch,get,ih (List.cons_subset.mp h).2]

def replayLines (prev : List F) : List (Line n) → Option (List F)
  | [] => some prev
  | l::ls => do
    let ps ← fetch prev l.refs
    guard (expand l.rule == some (ps,l.result))
    replayLines (l.result::prev) ls

def checkLines (ls : List (Line n)) (a : F) : Bool :=
  match replayLines [] ls with
  | some (b::_) => b==a
  | _ => false

def annotate (prev : List F) : List (Instruction n) → List (Line n)
  | [] => []
  | r::rs =>
    match expand r with
    | none => []
    | some (ps,a) => ⟨r,ps.map prev.idxOf,a⟩ :: annotate (a::prev) rs

theorem annotate_ok (rs : List (Instruction n)) (prev last : List F) (h : replay prev rs=some last) :
    replayLines prev (annotate prev rs)=some last ∧ (annotate prev rs).map Line.rule=rs := by
  induction rs generalizing prev with
  | nil => exact ⟨h,rfl⟩
  | cons r rs ih =>
    obtain ⟨ps,a,e,mem,rest⟩ := replay_cons_inv h
    obtain ⟨ok,eq⟩ := ih _ rest
    have get := fetch_indices prev ps (fun {_} hf => mem _ hf)
    simp [annotate,e,replayLines,get,guard,ok,eq]

theorem erase_ok (ls : List (Line n)) (prev last : List F)
    (h : replayLines prev ls=some last) : replay prev (ls.map Line.rule)=some last := by
  induction ls generalizing prev with
  | nil => exact h
  | cons l ls ih =>
    cases get : fetch prev l.refs with
    | none => simp [replayLines,get] at h
    | some ps =>
      by_cases eq : expand l.rule=some (ps,l.result)
      · simp [replayLines,get,eq,guard] at h
        rw [List.map_cons,replay_cons_of eq (fun _ hf => (fetch_mem prev _ _ get).1 hf)]
        exact ih _ h
      · simp [replayLines,get,guard,eq] at h
        cases h

theorem export_ok (rs : List (Instruction n)) (a : F) (h : check rs a=true) :
    checkLines (annotate [] rs) a=true ∧ (annotate [] rs).map Line.rule=rs := by
  cases e : replay [] rs with
  | none => simp [check,e] at h
  | some last =>
    obtain ⟨ok,eq⟩ := annotate_ok _ _ _ e
    exact ⟨by cases last <;> simpa only [checkLines,check,ok,e] using h,eq⟩

theorem checked_lines (ls : List (Line n)) (a : F) (h : checkLines ls a=true) :
    Valid.{u} a := by
  cases e : replayLines [] ls with
  | none => simp [checkLines,e] at h
  | some last =>
    have ok := erase_ok _ _ _ e
    exact sound (check_sound (proof:=ls.map Line.rule)
      (by cases last <;> simpa only [checkLines,check,e,ok] using h))

def NormalLines (a : F) := ∃ ls, checkLines ls a=true ∧ specials (ls.map Line.rule)=[.ws,.mf]
theorem lines_iff (a : F) : Valid.{u} a ↔ NormalLines a := by
  constructor
  · intro v
    obtain ⟨p,h,s⟩ := complete (valid_to_finiteValid v)
    obtain ⟨ok,eq⟩ := export_ok _ _ h
    exact ⟨_,ok,by rw [eq,s]⟩
  · rintro ⟨ls,h,_⟩
    exact checked_lines _ _ h

def construct (a : F) : Sum (List (Line n)) (task a).Graph :=
  (search a).map (annotate []) id

theorem construct_correct (a : F) :
    match construct a with
    | .inl ls => checkLines ls a=true ∧ specials (ls.map Line.rule)=[.ws,.mf] ∧ Valid.{u} a
    | .inr H =>
      let M := (task a).model H.machine H.out
      M.IsFinite ∧ ∃ w : M.Path, w.val 0=H.init ∧ ¬ M.Holds a w 0 := by
  have correct := search_correct.{u} a
  unfold construct
  cases h : search a with
  | inr H => rw [h] at correct; exact correct
  | inl p =>
    rw [h] at correct
    obtain ⟨ok,eq⟩ := export_ok _ _ correct.1
    exact ⟨ok,by rw [eq,correct.2.1],correct.2.2⟩
end ATLstar.Opt
