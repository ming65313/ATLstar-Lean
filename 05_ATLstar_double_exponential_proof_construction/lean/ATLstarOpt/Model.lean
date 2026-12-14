import ATLstarOpt.Objective
import ATLstarUniverseLift
namespace ATLstar.Opt.Problem
open Formula
universe u
variable {n m : Nat} (T : Problem n m) (D : Machine T.X (Y n m)) (f : D.Q → T.X)
local notation "F" => Formula n

def model : CGS.{0} n where
  State := D.Q
  inhabitedState := ⟨D.init⟩
  Action := fun _ _ => Vote m
  inhabitedAction := fun _ _ => ⟨default⟩
  outcome := fun s d => D.step s (f s) d
  value := fun p s => T.read (f s) (atom p)
local notation "G" => T.model D f

def view (v : (G).Path) := T.report (fun k => f (v.val k))

theorem extend (v : (G).Path) (k) (root : v.val 0=D.init)
    (w : (G).Path) (start : w.val 0=v.val k) (d : Nat → Joint n m)
    (moves : ∀ j, (G).outcome (w.val j) (d j)=w.val (j+1)) :
    ∃ (z : (G).Path) (y : Nat → Joint n m), z.val 0=D.init ∧ (G).suffix z k=w ∧
      D.Run z.val (fun j => f (z.val j)) y ∧ (∀ j, y (k+j)=d j) := by
  classical
  let r : Nat → (G).State := fun t => if t<k then v.val t else w.val (t-k)
  let y : Nat → Joint n m := fun t => if t<k then ((v.property t).choose : Joint n m) else d (t-k)
  have before (t) (h : t≤k) : r t=v.val t := by
    by_cases lt : t<k
    · simp [r,lt]
    · rw [show t=k by omega]; simp [r,start]
  have after (t) : r (k+t)=w.val t := by simp [r,show ¬ k+t<k by omega]
  have step (t) : (G).outcome (r t) (y t)=r (t+1) := by
    by_cases lt : t<k
    · change D.step (r t) (f (r t)) (y t) = _
      rw [before t (by omega),before (t+1) (by omega)]
      have yy : y t = (v.property t).choose := ite_eq_left lt
      rw [yy]
      exact (v.property t).choose_spec
    · obtain ⟨j,rfl⟩ : ∃ j,t=k+j := ⟨t-k,by omega⟩
      rw [after,Nat.add_assoc,after]
      simpa [y,lt] using moves j
  have init : r 0=D.init := (before 0 (by omega)).trans root
  exact ⟨⟨r,fun t => ⟨y t,step t⟩⟩,y,init,Subtype.ext (funext after),
    ⟨init,fun t => (step t).symm⟩,fun j => by simp [y,show ¬ k+j<k by omega]⟩

variable (win : ∀ r y, D.Run r (fun k => f (r k)) y → T.goal (fun k => f (r k)) y)
include win

theorem enforce (v : (G).Path) (k) (root : v.val 0=D.init) (i : Fin m)
    (trig : lin (T.view D f v) (T.R i).trigger k)
    (w : (G).Path) (start : w.val 0=v.val k) (d : Nat → Joint n m)
    (moves : ∀ j, (G).outcome (w.val j) (d j)=w.val (j+1))
    (marks : ((T.R i).pos=true → (T.R i).C≠0) →
      ((T.R i).pos=false → (T.R i).C≠ ~~~0) → ∀ j, mark T.R (d j) i (decide (j=0))) :
    ∃ z : (G).Path, z.val 0=D.init ∧ (G).suffix z k=w ∧
      lin (T.view D f z) ((T.R i).signed (T.R i).goal) k := by
  obtain ⟨z,y,hz,eq,run,agree⟩ := T.extend D f v k root w start d moves
  obtain ⟨_,laws,ob⟩ := win _ _ run
  have same : z.val k=v.val k := (congrArg (fun p : (G).Path => p.val 0) eq).trans start
  have h : lin (T.view D f z) (T.R i).trigger k := by
    unfold Request.trigger Request.signed at trig ⊢
    split <;> rename_i e <;> simp only [e,↓reduceIte,lin,view,report,same] at trig ⊢ <;> exact trig
  refine ⟨z,hz,eq,?_⟩
  have law := (lin_and ..).mp (laws k) _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
  have univ : lin (T.view D f z) (universal (T.R i)) k := law
  by_cases p : (T.R i).pos=true ∧ (T.R i).C=0
  · simp only [universal,p.1,p.2,↓reduceIte,lin_imp] at univ
    simp only [Request.trigger,Request.signed,p.1,p.2,↓reduceIte] at h ⊢
    exact univ h
  by_cases q : (T.R i).pos=false ∧ (T.R i).C= ~~~0
  · simp only [universal,q.1,q.2,Bool.false_eq_true,↓reduceIte,lin_imp] at univ
    simp only [Request.trigger,Request.signed,q.1,q.2,Bool.false_eq_true,↓reduceIte] at h ⊢
    exact univ h
  have active := marks (fun a b => p ⟨a,b⟩) (fun a b => q ⟨a,b⟩)
  apply ob k i h
  · rw [show y k=d 0 from agree 0]; exact active 0
  · intro j hj
    obtain ⟨l,rfl⟩ : ∃ l, j=k+l := ⟨j-k,by omega⟩
    rw [agree]
    simpa [show l≠0 by omega] using active l

theorem truth (a : F) (incl : ∀ r ∈ slots a, ∃ i, T.R i=r)
    (v : (G).Path) (root : v.val 0=D.init) (k : Nat) :
    lin (T.view D f v) a k ↔ (G).Holds a v k := by
  classical
  induction a generalizing v k with
  | atom | bot => rfl
  | neg a ih => exact not_congr (ih incl v root k)
  | nextTime a ih => exact ih incl v root _
  | conj a b ia ib | untilF a b ia ib =>
    have ha := ia (fun r h => incl r (List.mem_append_left _ h)) v root
    have hb := ib (fun r h => incl r (List.mem_append_right _ h)) v root
    simp only [lin,CGS.Holds,ha,hb]
  | can c a ih =>
    have sub := ih (fun r h => incl r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
    constructor
    · intro h
      obtain ⟨i,hi⟩ := incl ⟨c,true,a,bot,bot⟩ (by simp [slots])
      let σ : (G).Strategy c := fun l _ _ _ => (some (i,decide (l.length=0)),0)
      refine ⟨σ,fun w out => ?_⟩
      let d : Nat → Joint n m := fun j => (out.2 j).choose
      have marks : ((T.R i).pos=true → (T.R i).C≠0) →
          ((T.R i).pos=false → (T.R i).C≠ ~~~0) → ∀ j, mark T.R (d j) i (decide (j=0)) := by
        intro ne _ j
        left
        have yes : (T.R i).pos=true := by rw [hi]
        refine ⟨yes,ne yes,?_⟩
        intro u hu
        rw [hi] at hu
        have eq := (out.2 j).choose_spec.1 u hu
        have e := congrArg Prod.fst eq
        simp only [σ,List.length_map,List.length_range] at e
        exact e
      obtain ⟨z,hz,eq,goal⟩ := T.enforce D f win v k root i (by rw [hi]; exact h)
        w out.1 d (fun j => (out.2 j).choose_spec.2) marks
      rw [hi] at goal
      rw [← eq]
      exact ((G).holds_suffix a z k 0).mpr ((sub z hz k).mp goal)
    · rintro ⟨σ,all⟩
      apply Classical.byContradiction
      intro no
      obtain ⟨i,hi⟩ := incl ⟨c,false,a,bot,bot⟩ (by simp [slots])
      have pick (l : List (G).State) (s : (G).State) : ∃ d : Joint n m, (G).Agrees d (σ l s) ∧
          (c≠ ~~~0 → mark T.R d i (decide (l.length=0))) := by
        let d := (G).completeMove (σ l s)
        by_cases ng : c≠ ~~~0
        · obtain ⟨e,same,ok⟩ := respond T.R d i (decide (l.length=0)) (by rw [hi]) (by rw [hi]; exact ng)
          exact ⟨e,fun u hu => (same u (by rw [hi]; exact hu)).trans
            ((G).completeMove_agrees (σ l s) u hu),fun _ => ok⟩
        · exact ⟨d,(G).completeMove_agrees _,fun x => (ng x).elim⟩
      let act := fun l s => (pick l s).choose
      let w := (G).play act (v.val k)
      have yes := all w ((G).play_outcome σ act (fun l s => (pick l s).choose_spec.1) _)
      let d := fun j => act ((G).history act (v.val k) j).1 (w.val j)
      have marks : ((T.R i).pos=true → (T.R i).C≠0) →
          ((T.R i).pos=false → (T.R i).C≠ ~~~0) → ∀ j, mark T.R (d j) i (decide (j=0)) := by
        intro _ ng j
        rw [hi] at ng
        have r := (pick ((G).history act (v.val k) j).1 (w.val j)).choose_spec.2 (ng rfl)
        have len : ((G).history act (v.val k) j).1.length=j := by
          rw [(G).history_before act (v.val k) j,List.length_map,List.length_range]
        change mark T.R (d j) i (decide (((G).history act (v.val k) j).1.length=0)) at r
        rw [len] at r
        exact r
      obtain ⟨z,hz,eq,goal⟩ := T.enforce D f win v k root i (by rw [hi]; exact no)
        w rfl d (fun _ => rfl) marks
      rw [hi] at goal
      rw [← eq] at yes
      exact goal ((sub z hz k).mpr (((G).holds_suffix a z k 0).mp yes))

theorem counter : ¬ FiniteValid.{u} T.target := by
  intro valid
  let v := (G).fromState D.init
  have run : D.Run v.val (fun k => f (v.val k)) (fun k => (v.property k).choose) :=
    ⟨rfl,fun k => (v.property k).choose_spec.symm⟩
  have fin : (G).IsFinite := ⟨⟨D.size,id,fun q => ⟨q,rfl⟩⟩,fun _ _ => finite_vote⟩
  have yes := valid (G).raised (CGS.Raise.finite G fin) (CGS.Raise.pathUp G v) 0
  exact (win _ _ run).1 ((T.truth D f win T.target T.cover v rfl 0).mpr
    ((CGS.Raise.truth G _ _ _).mp yes))

end ATLstar.Opt.Problem
