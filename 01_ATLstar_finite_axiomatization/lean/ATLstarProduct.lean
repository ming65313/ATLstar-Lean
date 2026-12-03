import ATLstarParity
import ATLstarWitnessTruth

/-! The alternating game for (s-7). One round chooses a coalition move and
then a compatible joint move. Both vertices carry the automaton state before
reading the current world's input. -/
namespace ATLstar.WitnessData
universe u
variable {n : Nat} (d : WitnessData n) (M : CGS.{u} n)

inductive Vertex : Type u
  | world (s : M.State) (q : d.Index)
  | reply (s : M.State) (q : d.Index) (x : M.Move s d.coalition)

noncomputable def advance (q : d.Index) (s : M.State) := d.delta q (d.inputAt M s)

inductive Edge : d.Vertex M → d.Vertex M → Prop
  | choose (s q x) : Edge (.world s q) (.reply s q x)
  | answer (s q x) (j : M.Joint s) (agree : M.Agrees j x) :
      Edge (.reply s q x) (.world (M.outcome s j) (d.advance M q s))

def arena : Game.Arena (d.Vertex M) where
  edge := d.Edge M
  owner
    | .world .. => true
    | .reply .. => false
  serial
    | .world s q => ⟨_,.choose s q (fun a _ => M.defaultJoint s a)⟩
    | .reply s q x => ⟨_,.answer s q x (M.completeMove x) (M.completeMove_agrees x)⟩

def priority : d.Vertex M → d.Index
  | .world _ q | .reply _ q _ => q

def side (k : Nat) := if h : k < d.extraStates+1 then d.accept ⟨k,h⟩ else false

def alternating (states : Nat → M.State) (r : Nat → d.Index)
    (moves : ∀ k, M.Move (states k) d.coalition) (j : Nat) : d.Vertex M :=
  if j%2 = 0 then .world (states (j/2)) (r (j/2)) else .reply (states (j/2)) (r (j/2)) (moves (j/2))

theorem alternating_even (states r moves) (k : Nat) :
    d.alternating M states r moves (2*k) = .world (states k) (r k) := by
  simp [alternating]

theorem alternating_odd (states r moves) (k : Nat) :
    d.alternating M states r moves (2*k+1) = .reply (states k) (r k) (moves k) := by
  have div : (2*k+1)/2 = k := by omega
  unfold alternating
  rw [ite_eq_right (by omega),div]

theorem parity_alternating (states r moves) (p : Bool) :
    Game.ParityWin (fun v => (d.priority M v).val) d.side p (d.alternating M states r moves) ↔
      ∃ i, d.accept i = p ∧ d.Recurrent r i ∧ ∀ h, h < i → ¬ d.Recurrent r h := by
  have color (j) : d.priority M (d.alternating M states r moves j) = r (j/2) := by
    unfold alternating
    split <;> rfl
  have recurrent (i : d.Index) :
      Game.Recurs (fun j => (d.priority M (d.alternating M states r moves j)).val = i.val) ↔
      d.Recurrent r i := by
    simp only [color]
    constructor
    · intro often k
      obtain ⟨j,hj,eq⟩ := often (2*k)
      exact ⟨j/2,by omega,Fin.ext eq⟩
    · intro often j
      obtain ⟨k,hk,eq⟩ := often j
      exact ⟨2*k,by omega,by simp [eq]⟩
  constructor
  · rintro ⟨c, hc, inf, low⟩
    obtain ⟨j,_,eq⟩ := inf 0
    have bound : c < d.extraStates+1 := eq ▸ (d.priority M _).isLt
    let i : d.Index := ⟨c,bound⟩
    exact ⟨i,by simpa [side,bound,i] using hc,(recurrent i).mp inf,
      fun h lt often => low h.val lt ((recurrent h).mpr often)⟩
  · rintro ⟨i,hi,inf,low⟩
    refine ⟨i.val,by simpa [side] using hi,(recurrent i).mpr inf,fun c hc often => ?_⟩
    let h : d.Index := ⟨c,Nat.lt_trans hc i.isLt⟩
    exact low h hc ((recurrent h).mp often)

/-- Action witnesses are chosen simultaneously at every original state and
automaton index. A response may depend on the coalition move just announced. -/
structure Policies where
  positive : d.Index → M.State → Prop
  move : ∀ _q : d.Index, (s : M.State) → M.Move s d.coalition
  respond : ∀ _q : d.Index, (s : M.State) → M.Move s d.coalition → M.Joint s
  agrees : ∀ q s x, M.Agrees (respond q s x) x
  winClosed : ∀ q s, positive q s → ∀ j, M.Agrees j (move q s) →
    positive (d.advance M q s) (M.outcome s j)
  loseClosed : ∀ q s, ¬ positive q s → ∀ x,
    ¬ positive (d.advance M q s) (M.outcome s (respond q s x))
  winPath : ∀ i (w : M.Path), positive i (w.val 0) →
    (∀ k, ∃ j : M.Joint (w.val k), M.Agrees j (move (M.track (d.advance M) i w k) (w.val k)) ∧
      M.outcome _ j = w.val (k+1)) → d.Accepts (M.track (d.advance M) i w)
  losePath : ∀ i (w : M.Path), ¬ positive i (w.val 0) →
    (∀ k, ∃ x : M.Move (w.val k) d.coalition,
      M.outcome _ (respond (M.track (d.advance M) i w k) _ x) = w.val (k+1)) →
      ¬ d.Accepts (M.track (d.advance M) i w)

theorem policies_exist : Nonempty (d.Policies M) := by
  classical
  let G := d.arena M
  obtain ⟨region,pick,spec,partition⟩ := Game.positional_determinacy G (d.priority M) d.side
  have choose (s q) : ∃ x, pick true (.world s q) = .reply s q x := by
    have legal := (spec true).legal (.world s q)
    generalize hv : pick true (.world s q) = v at legal ⊢
    cases legal with | choose _ _ x => exact ⟨x,rfl⟩
  let move q s := (choose s q).choose
  have pickMove (s q) := (choose s q).choose_spec
  have answer (s q x) : ∃ j : M.Joint s, M.Agrees j x ∧
      pick false (.reply s q x) = .world (M.outcome s j) (d.advance M q s) := by
    have legal := (spec false).legal (.reply s q x)
    generalize hv : pick false (.reply s q x) = v at legal ⊢
    cases legal with | answer _ _ _ j agree => exact ⟨j,agree,rfl⟩
  let respond q s x := (answer s q x).choose
  have replySpec (s q x) := (answer s q x).choose_spec
  let positive q s := region true (.world s q)
  have first (s q) : Game.Step G true (pick true) (.world s q) (.reply s q (move q s)) :=
    ⟨.choose ..,fun _ => (pickMove s q).symm⟩
  have second (s q x) (j : M.Joint s) (agree : M.Agrees j x) :
      Game.Step G true (pick true) (.reply s q x) (.world (M.outcome s j) (d.advance M q s)) :=
    ⟨.answer _ _ _ j agree,by intro h; cases h⟩
  have start (s q x) : Game.Step G false (pick false) (.world s q) (.reply s q x) :=
    ⟨.choose ..,by intro h; cases h⟩
  have finish (s q x) : Game.Step G false (pick false) (.reply s q x)
      (.world (M.outcome s (respond q s x)) (d.advance M q s)) :=
    ⟨.answer _ _ _ _ (replySpec s q x).1,fun _ => (replySpec s q x).2.symm⟩
  refine ⟨⟨positive,move,respond,fun q s x => (replySpec s q x).1,?_,?_,?_,?_⟩⟩
  · intro q s win j agree
    exact (spec true).closed _ _ ((spec true).closed _ _ win (first s q)) (second s q _ j agree)
  · intro q s loss x
    exact (partition _).mp ((spec false).closed _ _ ((spec false).closed _ _ ((partition _).mpr loss)
      (start s q x)) (finish s q x))
  · intro i w win steps
    let r := M.track (d.advance M) i w
    let xs k := move (r k) (w.val k)
    let walk := d.alternating M w.val r xs
    have valid (j) : Game.Step G true (pick true) (walk j) (walk (j+1)) := by
      let k := j/2
      by_cases even : j%2=0
      · have eq : j=2*k := by dsimp [k]; omega
        rw [eq,show walk (2*k) = _ from d.alternating_even M _ _ _ k,
          show walk (2*k+1) = _ from d.alternating_odd M _ _ _ k]
        exact first _ _
      · have eq : j=2*k+1 := by dsimp [k]; omega
        rw [eq,show 2*k+1+1=2*(k+1) by omega,show walk (2*(k+1)) = _ from d.alternating_even M _ _ _ _,
          show walk (2*k+1) = _ from d.alternating_odd M _ _ _ k]
        obtain ⟨act,agree,out⟩ := steps k
        simpa only [r,M.track_next,← out] using second (w.val k) (r k) _ act agree
    exact (d.parity_alternating M _ _ _ true).mp ((spec true).wins walk
      (show region true (.world (w.val 0) i) from win) valid)
  · intro i w loss steps accepts
    let r := M.track (d.advance M) i w
    let xs k := (steps k).choose
    let walk := d.alternating M w.val r xs
    have valid (j) : Game.Step G false (pick false) (walk j) (walk (j+1)) := by
      let k := j/2
      by_cases even : j%2=0
      · have eq : j=2*k := by dsimp [k]; omega
        rw [eq,show walk (2*k) = _ from d.alternating_even M _ _ _ k,
          show walk (2*k+1) = _ from d.alternating_odd M _ _ _ k]
        exact start _ _ _
      · have eq : j=2*k+1 := by dsimp [k]; omega
        rw [eq,show 2*k+1+1=2*(k+1) by omega,show walk (2*(k+1)) = _ from d.alternating_even M _ _ _ _,
          show walk (2*k+1) = _ from d.alternating_odd M _ _ _ k]
        have out := (steps k).choose_spec
        have edge := finish (w.val k) (r k) (xs k)
        change M.outcome _ (respond (r k) _ (xs k)) = w.val (k+1) at out
        rw [out] at edge
        simpa only [r,M.track_next] using edge
    have neg := (spec false).wins walk ((partition _).mpr (show ¬region true (.world (w.val 0) i) from loss)) valid
    have both := Game.parity_unique neg ((d.parity_alternating M _ _ _ true).mpr accepts)
    contradiction

end ATLstar.WitnessData

