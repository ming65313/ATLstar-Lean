import ATLstarOpt.Soundness
import ATLstarOpt.Modal
import ATLstarOpt.Model

namespace ATLstar.Opt
open Formula
universe u
variable {n m : Nat}
local notation "F" => Formula n

inductive Special where
  | ws | mf
  deriving DecidableEq, Repr

def specials : List (Instruction n) → List Special :=
  List.filterMap fun r => match r with
    | .witness .. => some .ws
    | .memory .. => some .mf
    | _ => none

def Normal (a : F) := ∃ script, check script a=true ∧ specials script=[.ws,.mf]

theorem collect (fs : List F)
    (each : ∀ a ∈ fs, ∀ prior, ∃ script tail,
      replay prior script = some (a::tail) ∧ specials script=[])
    (prior : List F) : ∃ script final, replay prior script=some final ∧
      specials script=[] ∧ ∀ f ∈ fs, f ∈ final := by
  induction fs generalizing prior with
  | nil => exact ⟨[],prior,rfl,rfl,by simp⟩
  | cons a fs ih =>
    obtain ⟨p,t,hp,ep⟩ := each a (by simp) prior
    obtain ⟨q,final,hq,eq,mem⟩ := ih (fun f h => each _ (List.mem_cons_of_mem _ h)) (a::t)
    refine ⟨p++q,final,replay_append p q hp hq,?_,?_⟩
    · rw [specials,List.filterMap_append]; exact congr (congrArg List.append ep) eq
    · intro f hf
      rcases List.mem_cons.mp hf with rfl|h
      · exact replay_preserves q hq _ (by simp)
      · exact mem _ h

theorem basic_script {a : F} (p : Basic a) (prior : List F) :
    ∃ script tail, replay prior script=some (a::tail) ∧ specials script=[] := by
  induction p generalizing prior with
  | infer r ps a reg ok _ ih =>
    obtain ⟨lines,last,h,e,mem⟩ := collect ps ih prior
    refine ⟨lines++[r],last,replay_append lines [r] h ?_,?_⟩
    · rw [replay_cons_of ok mem]; rfl
    · have er : specials [r]=[] := by cases r <;> first | rfl | cases reg
      rw [specials,List.filterMap_append]
      exact congr (congrArg List.append e) er

theorem assemble (a : F) (R : Family n m) (us : Updates n)
    (wf : formed R=true)
    (ok : memoryClause us (allPaths a)=some ([imp (memoryCondition us) (allPaths a)],allPaths a))
    (cp : Basic (comp R))
    (proof : Basic (imp (somePath (always (body R))) (imp (memoryCondition us) (allPaths a)))) :
    Normal a := by
  let z := somePath (always (body R))
  let d := imp (memoryCondition us) (allPaths a)
  let fs := [comp R,imp z d,imp (allPaths a) a]
  have ready : ∀ b ∈ fs, Basic b := by
    simp only [fs,List.forall_mem_cons,List.not_mem_nil]
    exact ⟨cp,proof,A2 a,by simp⟩
  obtain ⟨lines,last,h,e,mem⟩ := collect fs (fun b hb => basic_script (ready b hb)) []
  let tail : List (Instruction n) := [.witness m R,.mp z d,.memory us (allPaths a),.mp (allPaths a) a]
  have run : replay last tail=some (a::allPaths a::d::z::last) := by
    have hw : expand (.witness m R)=some ([comp R],z) := by simp [expand,wf,z]
    have hm : expand (.memory us (allPaths a))=some ([d],allPaths a) := ok
    have c := mem (comp R) (by simp [fs])
    have p := mem (imp z d) (by simp [fs])
    have b := mem (imp (allPaths a) a) (by simp [fs])
    unfold tail
    rw [replay_cons_of hw (by simpa using c),
      replay_cons_of (r:=.mp z d) (premises:=[z,imp z d]) (a:=d) rfl (by simp [p]),
      replay_cons_of hm (by simp),
      replay_cons_of (r:=.mp (allPaths a) a) (premises:=[allPaths a,imp (allPaths a) a]) (a:=a)
        rfl (by simp [b])]
    rfl
  refine ⟨lines++tail,by simp [check,replay_append lines tail h run],?_⟩
  rw [specials,List.filterMap_append]
  exact congrArg (fun l => l ++ specials tail) e

theorem complete {a : F} (valid : FiniteValid.{u} a) : Normal a := by
  let s := allPaths a
  let T : Problem n (slots s).length := ⟨s,(slots s).get,fun _ mem => List.mem_iff_get.mp mem⟩
  obtain ⟨D,⟨f,win⟩|⟨g,win⟩⟩ := T.determined
  · exact (T.counter D f win ((finiteValid_allPaths a).mpr valid)).elim
  · exact assemble a (T.requests D g) (T.updates D g) (T.wf D g) (T.checked D g rfl)
      (T.comp_proof D g) (discharge rfl _ (T.xi D g win) (universal_all T))

theorem Normal.provable {a : F} (h : Normal a) : Provable a := by
  obtain ⟨_,ok,_⟩ := h
  exact check_sound ok

theorem mainClaim (n : Nat) (_hn : 0<n) (a : Formula n) :
    (Provable a ↔ Valid.{u} a) ∧ (Provable a ↔ FiniteValid.{u} a) ∧
    (Provable a ↔ Normal a) ∧ (Provable a ↔ ∃ script, check script a=true) := by
  have norm : FiniteValid.{u} a → Normal a := complete
  exact ⟨⟨sound,fun h => (norm (valid_to_finiteValid h)).provable⟩,
    ⟨fun h => valid_to_finiteValid (sound h),fun h => (norm h).provable⟩,
    ⟨fun h => norm (valid_to_finiteValid (sound h)),Normal.provable⟩,checker_correct a⟩

end ATLstar.Opt
