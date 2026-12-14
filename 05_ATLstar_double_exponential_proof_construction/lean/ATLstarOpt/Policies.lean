import ATLstarOpt.Calculus
import ATLstarStrategicGoal

namespace ATLstar.Opt
open Formula
universe u
variable {n m : Nat} (M : CGS.{u} n)

theorem grand_valid (a : Formula n) : Valid.{u} (iffF (can (~~~0) a) (somePath a)) := by
  classical
  intro G w k
  apply (G.holds_iff ..).mpr
  rw [G.holds_somePath]
  constructor
  · rintro ⟨σ,h⟩
    have out := G.play_outcome σ (fun l s => G.completeMove (σ l s))
      (fun l s => G.completeMove_agrees _) (w.val k)
    exact ⟨_,out.1,h _ out⟩
  · rintro ⟨v,eq,h⟩
    let pick (l : List G.State) (s : G.State) : G.Joint s :=
      if p : G.Successor s (v.val (l.length+1)) then p.choose else G.defaultJoint s
    refine ⟨fun l s i _ => pick l s i, ?_⟩
    intro z out
    have same : z = v := by
      apply Subtype.ext
      funext j
      induction j with
      | zero => exact out.1.trans eq.symm
      | succ j ih =>
        obtain ⟨d,agree,next⟩ := out.2 j
        have e : d = pick ((List.range j).map z.val) (z.val j) := by
          funext i
          exact agree i (by simp [i.isLt])
        rw [← next,e]
        have step : G.Successor (z.val j) (v.val (((List.range j).map z.val).length+1)) := by
          simpa [ih] using v.property j
        unfold pick
        rw [dite_eq_left step]
        simpa using step.choose_spec
    exact same.symm ▸ h

structure Policy (r : Request n) where
  move : List M.State → (s : M.State) → M.Move s r.C
  reply : List M.State → (s : M.State) → M.Move s r.C → M.Joint s
  agrees : ∀ l s x, M.Agrees (reply l s x) x
  wins : ∀ (v : M.Path) (k : Nat), M.Holds r.trigger v k →
    (∀ j, let l := (List.range (k+j)).map v.val
          let s := v.val (k+j)
          ∃ d : M.Joint s, M.outcome s d = v.val (k+j+1) ∧
            (r.pos = true → M.Agrees d (move l s)) ∧
            (r.pos = false → ∃ x, reply l s x = d)) →
    (∀ j, M.StateHolds r.start (v.val (k+j)) ↔ j=0) →
    M.Holds (r.signed r.goal) v k

theorem policy_exists (r : Request n) : Nonempty (Policy M r) := by
  classical
  obtain ⟨d,i,coal,ok,_,obj,pr,_⟩ :=
    StrategicGoal.certificate_for_path_objective r.C r.goal []
  cases r with
  | mk C pos goal start cont =>
    change d.coalition = C at coal
    change d.objective i = goal at obj
    subst C goal
    let P := Classical.choice (d.policies_exist M)
    let reset (q : d.Index) (s : M.State) := if M.StateHolds start s then i else q
    let upd (q : d.Index) (s : M.State) := d.advance M (reset q s) s
    let idx (l : List M.State) (s : M.State) := reset (l.foldl upd i) s
    refine ⟨⟨fun l s => P.move (idx l s) s, fun l s => P.respond (idx l s) s,
      fun _ _ _ => P.agrees _ _ _, ?_⟩⟩
    intro v k trig steps launch
    let w := M.suffix v k
    have track (j : Nat) : idx ((List.range (k+j)).map v.val) (v.val (k+j)) =
        M.track (d.advance M) i w j := by
      induction j with
      | zero => exact ite_eq_left ((launch 0).mpr rfl)
      | succ j ih =>
        rw [M.track_next]
        unfold idx
        rw [show k+j.succ = (k+j)+1 by omega,List.range_succ,List.map_append,List.foldl_append]
        rw [show ∀ q, reset q (v.val (k+j+1)) = q from
          fun q => ite_eq_right (fun h => Nat.succ_ne_zero j ((launch (j+1)).mp h))]
        exact congrArg (fun q => d.advance M q (v.val (k+j))) ih
    have cert := provable_valid.{u} pr
    have truth := d.positive_iff_strategic ok cert M P i (w.val 0)
    have acc : M.Holds (d.objective i) w 0 ↔ d.Accepts (M.track (d.advance M) i w) :=
      (d.template_meaning M cert ok.templates ok.state ok.follow i w).1 (ok.rho i)
    apply (M.holds_suffix _ v k 0).mp
    cases pos
    · change ¬ M.Holds (d.objective i) w 0
      apply mt acc.mp
      apply P.losePath i w (mt truth.mp trig)
      intro j
      obtain ⟨a,h,_,b⟩ := steps j
      obtain ⟨x,e⟩ := b rfl
      refine ⟨x,?_⟩
      rw [← track]
      exact (congrArg (M.outcome _) e).trans h
    · apply acc.mpr
      apply P.winPath i w (truth.mpr trig)
      intro j
      obtain ⟨a,h,b,_⟩ := steps j
      rw [← track]
      exact ⟨a,b rfl,h⟩

end ATLstar.Opt
