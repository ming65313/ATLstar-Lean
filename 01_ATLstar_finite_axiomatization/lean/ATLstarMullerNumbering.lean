import ATLstarAppearanceMonitor

/-! Assign distinct state numbers in descending sample-size order. The
smallest recurring number tests Muller acceptance in a finite aperiodic
numbered machine (c5-1). -/
namespace ATLstar.Automata
variable {A Q T : Type}

structure Numbered (A : Type) where
  extra : Nat
  initial : Fin (extra+1)
  step : Fin (extra+1) → A → Fin (extra+1)
  good : Fin (extra+1) → Bool
  stable : Aperiodic step

namespace Numbered
def run (N : Numbered A) (i : Fin (N.extra+1)) (w : Nat → A) : Nat → Fin (N.extra+1)
  | 0 => i
  | j+1 => N.step (run N i w j) (w j)

def Accepts (N : Numbered A) (w : Nat → A) :=
  ∃ i, N.good i=true ∧ Inf (N.run N.initial w) i ∧ ∀ h,h<i → ¬ Inf (N.run N.initial w) h
end Numbered

private theorem conjugate_stable (f : Q → A → Q) (g : T → A → T) (dec : T → Q)
    (inj : ∀ a b, dec a=dec b → a=b) (step : ∀ i a, dec (g i a)=f (dec i) a)
    (stable : Aperiodic f) : Aperiodic g := by
  intro u ne
  obtain ⟨k,hk,eq⟩ := stable u ne
  have fold (v : List A) (i) : dec (v.foldl g i) = v.foldl f (dec i) := by
    induction v generalizing i with
    | nil => rfl
    | cons a v ih => exact (ih (g i a)).trans (congrArg (fun x => v.foldl f x) (step i a))
  have iter (n i) : dec (power (fun s => u.foldl g s) n i)=power (fun s => u.foldl f s) n (dec i) := by
    induction n with
    | zero => rfl
    | succ n ih => exact (fold u _).trans (congrArg (fun s => u.foldl f s) ih)
  exact ⟨k,hk,fun i => inj _ _ ((iter _ i).trans ((eq _).trans (iter _ i).symm))⟩

private theorem least_recurring {n} (r : Nat → Fin n) :
    ∃ i, Inf r i ∧ ∀ h,h<i → ¬ Inf r h := by
  obtain ⟨i,inf,_⟩ := (MarkProjection.often_iff (List.finRange n) (by simp) r (fun _ => True)).mp
    (fun k => ⟨k,by omega,trivial⟩)
  let P := fun k => ∃ j : Fin n, j.val=k ∧ Inf r j
  obtain ⟨m,⟨j,mj,hj⟩,first⟩ := Recency.smallest (P:=P) ⟨i.val,i,rfl,inf⟩
  exact ⟨j,hj,fun l lt hl => first l.val (mj ▸ lt) ⟨l,rfl,hl⟩⟩

theorem numbered_of_muller (M : Table A) :
    ∃ N : Numbered A, ∀ w, N.Accepts w ↔ M.Accepts w := by
  classical
  let T := Recency.monitor M
  let weight := Recency.count M.states
  let le := fun (a b : T.State) => decide (weight b ≤ weight a)
  let xs := (Ordered.uniq T.states).mergeSort le
  have full (s : T.State) : s∈xs := List.mem_mergeSort.mpr (Ordered.mem_uniq.mpr (T.full s))
  have nd : xs.Nodup := (List.mergeSort_perm ..).symm.nodup (Ordered.nodup_uniq _)
  have sorted : xs.Pairwise (fun a b => le a b = true) := by
    apply List.pairwise_mergeSort
    · intro a b c ab bc; simp only [le,decide_eq_true_eq] at *; omega
    · intro a b; simp only [le,Bool.or_eq_true,decide_eq_true_eq]; omega
  let e := xs.length-1
  have pos := List.length_pos_of_mem (full T.initial)
  have len : e+1=xs.length := by dsimp [e]; omega
  let dec := fun i : Fin (e+1) => xs[i.val]'(len ▸ i.isLt)
  let enc := fun q : T.State => (⟨xs.idxOf q,by rw [len]; exact List.idxOf_lt_length_of_mem (full q)⟩ : Fin (e+1))
  have back (q) : dec (enc q)=q := List.getElem_idxOf _
  have forth (i) : enc (dec i)=i := Fin.ext (nd.idxOf_getElem i.val _)
  have inj (a b) (eq : dec a=dec b) : a=b := (forth a).symm.trans ((congrArg enc eq).trans (forth b))
  let step := fun i a => enc (T.step (dec i) a)
  let good := fun i => decide (M.accept (fun x => (dec i).2.2 x=true))
  let N : Numbered A := ⟨e,enc T.initial,step,good,conjugate_stable T.step step dec inj
    (fun i a => back _) T.stable⟩
  refine ⟨N,fun w => ?_⟩
  let r := N.run N.initial w
  let v := T.runFrom T.initial w
  have run (j) : dec (r j)=v j := by
    induction j with
    | zero => exact back _
    | succ j ih => exact (back _).trans (congrArg (fun s => T.step s (w j)) ih)
  have recurring (i) : Inf r i ↔ Inf v (dec i) := by
    constructor
    · intro h k
      obtain ⟨j,le,eq⟩ := h k
      exact ⟨j,le,(run j).symm.trans (congrArg dec eq)⟩
    · intro h k
      obtain ⟨j,le,eq⟩ := h k
      exact ⟨j,le,inj _ _ ((run j).trans eq)⟩
  have flag (i) (inf : Inf r i) (minimal : ∀ h,h<i → ¬ Inf r h) :
      good i=true ↔ M.Accepts w := by
    have maxRank (y) (hy : Inf v y) : weight y≤weight (dec i) := by
      have infY : Inf r (enc y) := (recurring _).mpr (by simpa only [back] using hy)
      by_cases eq : i=enc y
      · simp only [eq,back,Nat.le_refl]
      · have lt : i.val < (enc y).val := by
          have ne : i.val ≠ (enc y).val := fun h => eq (Fin.ext h)
          have no : ¬ (enc y).val<i.val := fun h => minimal _ h infY
          omega
        have ordered := List.pairwise_iff_getElem.mp sorted i.val (enc y).val (len ▸ i.isLt)
          (len ▸ (enc y).isLt) lt
        change decide (weight (dec (enc y)) ≤ weight (dec i))=true at ordered
        simpa only [back,decide_eq_true_eq] using ordered
    have eq := Recency.maximal_sample M w T.initial ((recurring i).mp inf) maxRank
    exact decide_eq_true_iff.trans (Iff.of_eq (congrArg M.accept eq))
  constructor
  · rintro ⟨i,yes,inf,minimal⟩
    exact (flag i inf minimal).mp yes
  · intro yes
    obtain ⟨i,inf,minimal⟩ := least_recurring r
    exact ⟨i,(flag i inf minimal).mpr yes,inf,minimal⟩

end ATLstar.Automata
