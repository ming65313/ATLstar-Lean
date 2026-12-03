import ATLstarConsistency
import ATLstarBooleanReasoning
import ATLstarEffectivity

/-! Derived modal rules and equations (c-6.1)--(c-6.4) in the full calculus. -/
namespace ATLstar.ModalDerivations
open Formula BooleanReasoning
variable {n : Nat}
local notation "F" => Formula n

theorem from_one {a b : F} (pa : Provable a) (h : ∀ v, eval v a → eval v b) : Provable b :=
  pa.mp (object_tautology _ (fun v => (eval_imp ..).mpr (h v)))

theorem from_two {a b d : F} (pa : Provable a) (pb : Provable b)
    (h : ∀ v, eval v a → eval v b → eval v d) : Provable d :=
  from_one (pa.pair pb) (fun v both => h v both.1 both.2)

theorem chain {a b d : F} (ab : Provable (imp a b)) (bd : Provable (imp b d)) :
    Provable (imp a d) := from_two ab bd (by simp only [eval_imp]; grind)

theorem nec_A {a : F} (pr : Provable a) : Provable (allPaths a) :=
  .infer (.necA a) [a] _ rfl (by simpa using pr)

theorem nec_G {a : F} (pr : Provable a) : Provable (always a) :=
  .infer (.necG a) [a] _ rfl (by simpa using pr)

theorem map_A {a b : F} (pr : Provable (imp a b)) : Provable (imp (allPaths a) (allPaths b)) :=
  (nec_A pr).mp (.base .a1 a b bot 0 0 rfl)

theorem map_G {a b : F} (pr : Provable (imp a b)) : Provable (imp (always a) (always b)) :=
  (nec_G pr).mp (.base .t4 a b bot 0 0 rfl)

private theorem always_unfold (a : F) : Provable (imp (always a) (conj a (conj (nextTime a) (nextTime (always a))))) :=
  .base .t5 a bot bot 0 0 rfl

theorem map_X {a b : F} (pr : Provable (imp a b)) : Provable (imp (nextTime a) (nextTime b)) :=
  (from_one ((nec_G pr).mp (always_unfold _)) (fun _ h => h.2.1)).mp (.base .t3 a b bot 0 0 rfl)

theorem map_E {a b : F} (pr : Provable (imp a b)) : Provable (imp (somePath a) (somePath b)) := by
  have contra : Provable (imp (neg b) (neg a)) := from_one pr (by simp only [eval_imp,eval_neg]; grind)
  exact from_one (map_A contra) (by simp only [somePath,eval_neg,eval_imp]; grind)

/-- Finite conjunctions can be combined under either normal universal modality. -/
theorem combine_modal (M : F → F)
    (mon : ∀ {a b}, Provable (imp a b) → Provable (imp (M a) (M b)))
    (dist : ∀ a b, Provable (imp (M (imp a b)) (imp (M a) (M b)))) (a b : F) :
    Provable (imp (conj (M a) (M b)) (M (conj a b))) := by
  have pair : Provable (imp a (imp b (conj a b))) := .base .p6 a b bot 0 0 rfl
  exact from_two (mon pair) (dist b (conj a b)) (by simp only [eval_imp,eval_conj]; grind)

theorem combine_A (a b : F) : Provable (imp (conj (allPaths a) (allPaths b)) (allPaths (conj a b))) :=
  combine_modal allPaths map_A (fun x y => .base .a1 x y bot 0 0 rfl) a b

theorem combine_G (a b : F) : Provable (imp (conj (always a) (always b)) (always (conj a b))) :=
  combine_modal always map_G (fun x y => .base .t4 x y bot 0 0 rfl) a b

theorem combine_X (a b : F) : Provable (imp (conj (nextTime a) (nextTime b)) (nextTime (conj a b))) :=
  combine_modal nextTime map_X (fun x y => .base .t3 x y bot 0 0 rfl) a b

theorem mix_A_E (a b : F) : Provable (imp (conj (allPaths a) (somePath b)) (somePath (conj a b))) := by
  have deny : Provable (imp (conj a (neg (conj a b))) (neg b)) :=
    object_tautology _ (by simp only [eval_imp,eval_conj,eval_neg]; grind)
  exact from_one (chain (combine_A a _) (map_A deny))
    (by simp only [somePath,eval_neg,eval_imp,eval_conj]; grind)

theorem mix_AX_EX (a b : F) : Provable (imp (conj (ax a) (ex b)) (ex (conj a b))) :=
  chain (mix_A_E (nextTime a) (nextTime b)) (map_E (combine_X a b))

theorem map_step (c : Coalition n) {a b : F} (sa : a.isState=true) (sb : b.isState=true)
    (pr : Provable (imp a b)) : Provable (imp (step c a) (step c b)) := by
  apply Provable.infer (.monotone c a b) [imp a b] _ (by simp [expand,sa,sb])
  simpa using pr

theorem ex_grand (a : F) (state : a.isState=true) :
    Provable (iffF (ex a) (step (Effectivity.grand n) a)) := by
  let g := Effectivity.grand n
  have flip : Provable (iffF (nextTime (neg a)) (neg (nextTime a))) := .base .t2 a bot bot 0 0 rfl
  have map1 := map_A (from_one flip (b:=imp (nextTime (neg a)) (neg (nextTime a)))
    (by simp only [eval_iffF,eval_imp]; exact fun _ h => h.mp))
  have map2 := map_A (from_one flip (b:=imp (neg (nextTime a)) (nextTime (neg a)))
    (by simp only [eval_iffF,eval_imp]; exact fun _ h => h.mpr))
  have maximal : Provable (imp (neg (step 0 (neg a))) (step g a)) :=
    .base .c4 a bot bot 0 0 (by simp [axiomInstance,state,g,Effectivity.grand])
  have forward := chain (from_one map1 (b:=imp (ex a) (neg (step 0 (neg a))))
    (by simp only [ex,somePath,step,allPaths,eval_imp,eval_neg]; grind)) maximal
  have merge : Provable (imp (conj (step g a) (step 0 (neg a))) (step g (conj a (neg a)))) :=
    .base .c3 a (neg a) bot g 0 (by simp [axiomInstance,isState,state])
  have emptyTarget := map_step g (a:=conj a (neg a)) (b:=bot)
    (by simp [isState,state]) rfl (object_tautology _ (by simp))
  have impossible : Provable (neg (step g (conj a (neg a)))) :=
    from_two emptyTarget (show Provable (neg (step g bot)) from .base .c2 bot bot bot g 0 rfl)
      (by simp only [eval_neg,eval_imp]; grind)
  have backwards : Provable (imp (step g a) (neg (step 0 (neg a)))) :=
    from_two merge impossible (by simp only [eval_imp,eval_conj,eval_neg]; grind)
  exact forward.pair (chain backwards (from_one map2
    (by simp only [ex,somePath,step,allPaths,eval_imp,eval_neg]; grind)))

theorem ag_next (a : F) : Provable (imp (ag a) (nextTime (ag a))) := by
  have advance : Provable (imp (always a) (nextTime (always a))) :=
    from_one (always_unfold a) (by simp only [eval_imp,eval_conj]; grind)
  exact chain (map_A advance) (.base .a6 (always a) bot bot 0 0 rfl)

theorem ag_invariants (a : F) :
    Provable (imp (ag a) (ag (ag a))) ∧ Provable (imp (ag a) (ax (ag a))) := by
  have start : Provable (imp (ag a) (allPaths (ag a))) := .base .a5 (ag a) bot bot 0 0 rfl
  have persist : Provable (imp (ag a) (always (ag a))) :=
    (nec_G (ag_next a)).mp (.base .t6 (ag a) bot bot 0 0 rfl)
  exact ⟨chain start (map_A persist),chain start (map_A (ag_next a))⟩

theorem ag_all (a : F) : Provable (iffF (ag (allPaths a)) (ag a)) := by
  have now : Provable (imp (always a) a) := from_one (always_unfold a) (by simp only [eval_imp,eval_conj]; grind)
  have forward := map_A (map_G (show Provable (imp (allPaths a) a) from .base .a2 a bot bot 0 0 rfl))
  have backward := chain (ag_invariants a).1 (map_A (map_G (map_A now)))
  exact forward.pair backward

theorem existential_path (s : F) (state : s.isState=true) :
    Provable (imp (ag (imp s (ex s))) (imp s (somePath (always s)))) := by
  let u := untilF bot s
  have unfoldU : Provable (iffF u (disj s (conj bot (nextTime u)))) := .base .t7 bot s bot 0 0 rfl
  have us : Provable (imp u s) := from_one unfoldU (by simp only [eval_iffF,eval_disj,eval_conj,eval_bot,eval_imp]; grind)
  have su : Provable (imp s u) := from_one unfoldU (by simp only [eval_iffF,eval_disj,eval_conj,eval_bot,eval_imp]; grind)
  have lifts : Provable (imp (imp s (ex s)) (imp s (ex u))) :=
    from_one (map_E (map_X su)) (by simp only [ex,eval_imp]; grind)
  have lc : Provable (imp (ag (imp s (ex u))) (imp s (somePath (always u)))) :=
    .base .lc s bot bot 0 0 (by simp [axiomInstance,state,isState,u])
  exact from_two (chain (map_A (map_G lifts)) lc) (map_E (map_G us)) (by simp only [ag,eval_imp]; grind)

end ATLstar.ModalDerivations
