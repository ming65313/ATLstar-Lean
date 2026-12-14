import ATLstarOpt.Controller
namespace ATLstar.Opt.Problem
open Formula
variable {n m : Nat} (T : Problem n m) (D : Machine T.X (Y n m)) (g : D.Q → T.X → Y n m)
local notation "R" => T.requests D g

theorem output_iff (v : Trace n) (k i b) :
    lin v (T.output D g i b) k ↔ mark T.R (T.action D g v k) i b := (table_iff ..).trans decide_eq_true_eq.to_iff

theorem comp_lin : ∀ v, lin v (comp (T.requests D g)) 0 := by
  intro v
  let d := T.action D g v 0
  have active (i) (h : lin v ((R) i).active 0) : ∃ b, mark T.R d i b := by
    by_cases a : lin v ((R) i).start 0
    · exact ⟨true,(T.output_iff D g v 0 i true).mp a⟩
    · exact ⟨false,(T.output_iff D g v 0 i false).mp
        (Classical.byContradiction (fun no => h ⟨a,no⟩))⟩
  apply (lin_and ..).mpr
  intro f hf
  rcases List.mem_append.mp hf with h|h
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    intro bad
    exact exclusive T.R d i ((T.output_iff D g v 0 i true).mp bad.1)
      ((T.output_iff D g v 0 i false).mp bad.2)
  · obtain ⟨i,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    have badPair : forbidden (T.requests D g) i j=true := (List.mem_filter.mp hj).2
    have conf := (Bool.and_eq_true_iff.mp badPair).2
    intro bad
    obtain ⟨_,p⟩ := active i bad.1
    obtain ⟨_,q⟩ := active j bad.2
    exact (forbidden_ne badPair) (compatible_marks T.R d p q conf)

theorem comp_proof : Basic (comp (T.requests D g)) := linear _ (T.comp_lin D g)

theorem xi_lin (win : ∀ r x, D.Run r x (fun k => g (r k) (x k)) →
    ¬ T.goal x (fun k => g (r k) (x k))) :
    ∀ v, lin v (imp (linearLaw (T.updates D g))
      (imp (conj (always (body (T.requests D g))) (always T.U)) T.target)) 0 := by
  intro v
  apply (lin_imp ..).mpr
  intro law
  apply (lin_imp ..).mpr
  intro both
  apply Classical.byContradiction
  intro no
  have read (a) (h : a ∈ T.tests) (k) :
      lin (T.report (T.input v)) a k ↔ lin v a k :=
    scan_lin v T.pool a (fun _ hf => List.mem_flatMap.mpr ⟨a,h,hf⟩) k
  apply win _ _ (T.run D g v law)
  refine ⟨mt (read _ (by simp [tests]) 0).mp no,fun k =>
    (read _ (by simp [tests]) k).mpr ((lin_G ..).mp both.2 k (Nat.zero_le _)),?_⟩
  intro k i trigger st ct
  have ob := (lin_and ..).mp ((lin_G ..).mp both.1 k (Nat.zero_le _)) _
    (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
  have mem (f) (hf : f ∈ [(T.R i).trigger,(T.R i).signed (T.R i).goal]) : f ∈ T.tests :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,hf⟩))
  apply (read _ (mem _ (by simp)) k).mpr
  exact (lin_imp ..).mp ob ⟨(read (T.R i).trigger (mem _ (by simp)) k).mp trigger,
    (T.output_iff D g v k i true).mpr st,(lin_G ..).mpr (fun j hj =>
      (T.output_iff D g v j i false).mpr (ct j hj))⟩
theorem xi (win : ∀ r x, D.Run r x (fun k => g (r k) (x k)) →
    ¬ T.goal x (fun k => g (r k) (x k))) :
    Basic (imp (linearLaw (T.updates D g))
      (imp (conj (always (body (T.requests D g))) (always T.U)) T.target)) :=
  linear _ (T.xi_lin D g win)
end ATLstar.Opt.Problem
