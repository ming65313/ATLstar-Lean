import ATLstarOpt.Extraction
namespace ATLstar.Opt
open Formula BooleanReasoning
variable {n m : Nat}
local notation "F" => Formula n

theorem one {a b : F} (p : Basic a) (h : ∀ v, eval v a → eval v b) : Basic b :=
  p.mp (taut _ fun v => (eval_imp ..).mpr (h v))
theorem two {a b c : F} (p : Basic a) (q : Basic b)
    (h : ∀ v, eval v a → eval v b → eval v c) : Basic c :=
  q.mp (one p (fun v ha => (eval_imp ..).mpr (h v ha)))
theorem pair {a b : F} (p : Basic a) (q : Basic b) : Basic (conj a b) :=
  two p q fun _ x y => ⟨x,y⟩
theorem trans {a b c : F} (p : Basic (imp a b)) (q : Basic (imp b c)) : Basic (imp a c) :=
  two p q (by simp only [eval_imp]; grind)
theorem liftA {a : F} (p : Basic a) : Basic (allPaths a) :=
  .infer (.necA a) [a] _ rfl rfl (by simpa using p)
theorem liftG {a : F} (p : Basic a) : Basic (always a) :=
  .infer (.necG a) [a] _ rfl rfl (by simpa using p)
theorem A1 (a b : F) : Basic (imp (allPaths (imp a b)) (imp (allPaths a) (allPaths b))) :=
  .base (t:=.a1) (a:=a) (b:=b) (c:=bot) rfl rfl
theorem A2 (a : F) : Basic (imp (allPaths a) a) :=
  .base (t:=.a2) (a:=a) (b:=bot) (c:=bot) rfl rfl
theorem A5 (a : F) (st : a.isState=true) : Basic (imp a (allPaths a)) :=
  .base (t:=.a5) (a:=a) (b:=bot) (c:=bot) rfl (by simp [axiomInstance,st])
theorem mapA {a b : F} (p : Basic (imp a b)) : Basic (imp (allPaths a) (allPaths b)) :=
  (liftA p).mp (A1 a b)
theorem mapG {a b : F} (p : Basic (imp a b)) : Basic (imp (always a) (always b)) :=
  (liftG p).mp (.base (t:=.t4) (a:=a) (b:=b) (c:=bot) rfl rfl)
theorem combineA (a b : F) : Basic (imp (conj (allPaths a) (allPaths b)) (allPaths (conj a b))) :=
  two (mapA (taut (imp a (imp b (conj a b))) (by simp; grind))) (A1 b (conj a b))
    (by simp only [eval_imp,eval_conj]; grind)

theorem universal_proof (r : Request n) : Basic (universal r) := by
  unfold universal
  split
  · split
    · rename_i eq; rw [eq]; exact A2 _
    · exact taut _ (by simp)
  · split
    · rename_i eq; rw [eq]
      have grand : Basic (iffF (can (~~~0) r.goal) (somePath r.goal)) :=
        .infer (.grand _) [] _ rfl rfl (by simp)
      exact two grand (A2 (neg r.goal)) (by simp only [eval_imp,eval_iffF,somePath,eval_neg]; grind)
    · exact taut _ (by simp)

theorem universal_all (T : Problem n m) : Basic (always T.U) := by
  apply liftG
  apply and_ok (P:=Basic) (taut _ (by simp)) (fun _ _ => pair)
  intro _ h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact universal_proof _

def bitLaw (u : Nat × F) := conj (imp u.2 (ax (atom u.1))) (imp (neg u.2) (ax (neg (atom u.1))))
theorem linearize (us : Updates n) : Basic (imp (andList (us.map bitLaw)) (andList (us.map linearBit))) := by
  let s := andList (us.map bitLaw)
  apply and_ok (P:=fun f => Basic (imp s f)) (taut _ (by simp))
    (fun _ _ p q => two p q (by simp only [eval_imp,eval_conj]; grind))
  intro _ h
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
  have item : Basic (imp s (bitLaw u)) := taut _ (fun v => (eval_imp ..).mpr
    (fun hv => (ModalDerivations.eval_andList ..).mp hv _ (List.mem_map.mpr ⟨u,hu,rfl⟩)))
  let b : F := atom u.1
  have flip : Basic (iffF (nextTime (neg b)) (neg (nextTime b))) :=
    .base (t:=.t2) (a:=b) (b:=bot) (c:=bot) rfl rfl
  apply trans item
  exact two (A2 (nextTime b)) (pair (A2 (nextTime (neg b))) flip)
    (by simp only [bitLaw,linearBit,b,ax,eval_imp,eval_iffF,eval_neg,eval_conj]; grind)

theorem memory_linear (us : Updates n) :
    Basic (imp (memoryCondition us) (allPaths (linearLaw us))) := by
  have st : (initial us).isState=true := by
    apply and_ok (P:=fun f => f.isState=true) rfl (fun _ _ x y => Bool.and_eq_true_iff.mpr ⟨x,y⟩)
    intro _ h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    rfl
  have eq : memoryCondition us=conj (initial us) (ag (andList (us.map bitLaw))) := by
    simp [memoryCondition,initial,List.map_map,Function.comp_def]; rfl
  rw [eq]
  apply trans _ (combineA _ _)
  exact two (A5 _ st) (mapA (mapG (linearize us))) (by simp only [ag,eval_imp,eval_conj]; grind)

theorem discharge {a u z : F} (st : a.isState=true) (us : Updates n)
    (xi : Basic (imp (linearLaw us) (imp (conj z u) a))) (all : Basic u) :
    Basic (imp (somePath z) (imp (memoryCondition us) a)) := by
  have contra : Basic (imp (linearLaw us) (imp (neg a) (neg z))) :=
    two xi all (by simp only [eval_imp,eval_conj,eval_neg]; grind)
  have law := trans (trans (memory_linear us) (mapA contra)) (A1 _ _)
  exact two law (A5 (neg a) st) (by simp only [somePath,eval_neg,eval_imp]; grind)
end ATLstar.Opt
