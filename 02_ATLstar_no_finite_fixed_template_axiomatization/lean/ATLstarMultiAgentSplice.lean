import ATLstarNonfiniteSupport.ATLStrategy
import ATLstarNonfiniteSupport.CTLAdmissible

/-! Finite-prefix and suffix operations for perfect-recall strategies. -/
namespace ATLstarMultiAgent

open ATLstarNonfinite.ATL ATLstarNonfinite.CTL

def past {S : Type} (w : Path S) (k : Nat) : List S := (List.range k).map w

@[simp] theorem past_length {S : Type} (w : Path S) (k : Nat) : (past w k).length = k := by
  simp [past]

theorem past_congr {S : Type} {w v : Path S} {k : Nat}
    (h : ∀ t < k, w t=v t) : past w k=past v k := by
  apply List.map_congr_left
  intro t ht
  exact h t (List.mem_range.1 ht)

theorem past_suffix {S : Type} (w : Path S) (k j : Nat) :
    past w (k+j)=past w k ++ past (tail w k) j := by
  induction j with
  | zero => simp [past]
  | succ j ih =>
    rw [show k+(j+1)=(k+j)+1 by omega]
    simp only [past,List.range_succ,List.map_append,List.map_singleton] at ih ⊢
    rw [ih,List.append_assoc]
    rfl

end ATLstarMultiAgent

namespace ATLstarNonfinite.ATL.CGS
open ATLstarMultiAgent ATLstarNonfinite.CTL

variable {n : Nat} (M : ATLstarNonfinite.ATL.CGS.{0} n)

def follows {c : Coalition n} (σ : M.Strategy c) (w : M.Path) (k : Nat) : Prop :=
  ∃ joint : M.Joint (w.val k), M.Agrees joint (σ (past w.val k) (w.val k)) ∧
    M.outcome (w.val k) joint = w.val (k+1)

def continueStrategy {c : Coalition n} (σ : M.Strategy c)
    (prior : List M.State) : M.Strategy c :=
  fun before s => σ (prior ++ before) s

theorem follows_suffix {c : Coalition n} (σ : M.Strategy c) (w : M.Path)
    (l k : Nat) :
    M.follows (M.continueStrategy σ (past w.val l)) (M.suffix w l) k ↔
      M.follows σ w (l+k) := by
  unfold follows continueStrategy
  change (∃ j : M.Joint (w.val (l+k)),
      M.Agrees j (σ (past w.val l ++ past (tail w.val l) k) (w.val (l+k))) ∧
      M.outcome _ j=w.val (l+(k+1))) ↔ _
  rw [← past_suffix, Nat.add_assoc]

def joinPath (w : M.Path) (l : Nat) (v : M.Path) (h : w.val l=v.val 0) : M.Path :=
  ⟨fun k => if k < l then w.val k else v.val (k-l), by
    intro k
    by_cases h₁ : k+1 < l
    · have h₂ : k < l := by omega
      simpa only [ite_eq_left h₁, ite_eq_left h₂] using w.property k
    · by_cases h₂ : k < l
      · have he : k+1=l := by omega
        have left : (if k < l then w.val k else v.val (k-l))=w.val k :=
          ite_eq_left h₂
        have right : (if k+1 < l then w.val (k+1) else v.val (k+1-l))=w.val (k+1) := by
          rw [ite_eq_right h₁,show k+1-l=0 by omega,← h,← he]
        change M.Successor (if k < l then w.val k else v.val (k-l)) (if k+1 < l then w.val (k+1) else v.val (k+1-l))
        rw [left,right]
        exact w.property k
      · have he : k+1-l=(k-l)+1 := by omega
        simpa only [ite_eq_right h₁, ite_eq_right h₂, he] using v.property (k-l)⟩

theorem joinPath_prefix (w : M.Path) (l : Nat) (v : M.Path) (h : w.val l=v.val 0)
    {k : Nat} (hk : k ≤ l) : (M.joinPath w l v h).val k=w.val k := by
  by_cases hn : k < l
  · simp [joinPath, hn]
  · have he : k=l := by omega
    subst k
    simpa [joinPath] using h.symm

theorem joinPath_suffix (w : M.Path) (l : Nat) (v : M.Path) (h : w.val l=v.val 0) :
    M.suffix (M.joinPath w l v h) l=v := by
  apply Subtype.ext
  funext k
  change (if l+k < l then w.val (l+k) else v.val (l+k-l))=v.val k
  simp [show ¬ l+k < l by omega]

/-- Transport one compatible round through paths with the same history and
next state. The equality of action types uses the common current state. -/
theorem follows_congr {c : Coalition n} {σ τ : M.Strategy c} {w v : M.Path} {k : Nat}
    (hpre : past w.val k=past v.val k) (hcur : w.val k=v.val k)
    (hnext : w.val (k+1)=v.val (k+1))
    (hσ : σ (past v.val k) (v.val k) = τ (past v.val k) (v.val k)) :
    M.follows σ w k ↔ M.follows τ v k := by
  unfold follows
  generalize w.val k = a at hcur ⊢
  generalize v.val k = b at hcur hσ ⊢
  subst a
  rw [hpre,hnext]
  rw [hσ]

theorem joinPath_outcome {c : Coalition n} (σ : M.Strategy c) (s : M.State)
    (w : M.Path) (l : Nat) (v : M.Path) (h : w.val l=v.val 0)
    (h0 : w.val 0=s) (hpre : ∀ k < l, M.follows σ w k)
    (hv : M.Outcome (w.val l) c (M.continueStrategy σ (past w.val l)) v) :
    M.Outcome s c σ (M.joinPath w l v h) := by
  let u := M.joinPath w l v h
  have hprefix : past u.val l=past w.val l := past_congr (fun k hk => M.joinPath_prefix w l v h (Nat.le_of_lt hk))
  refine ⟨(M.joinPath_prefix w l v h (Nat.zero_le _)).trans h0,?_⟩
  intro k
  change M.follows σ u k
  by_cases hk : k < l
  · exact (M.follows_congr (past_congr (fun t ht => M.joinPath_prefix w l v h (by omega)))
        (M.joinPath_prefix w l v h (by omega))
        (M.joinPath_prefix w l v h (by omega)) rfl).2 (hpre k hk)
  · have he : k=l+(k-l) := by omega
    rw [he, ← M.follows_suffix σ u l (k-l), hprefix, M.joinPath_suffix]
    exact hv.2 (k-l)

end ATLstarNonfinite.ATL.CGS

namespace ATLstarMultiAgent
open ATLstarNonfinite.ATL ATLstarNonfinite.CTL

section Strategies

variable {S : Type} (test : S → Bool)

/-- Split a history immediately before the first marked state. -/
def splitPast : List S → List S × List S
  | [] => ([], [])
  | a :: as =>
    if test a then ([], a :: as)
    else let (pre, rest) := splitPast as
         (a :: pre, rest)

theorem splitPast_clear (pre : List S) (h : ∀ s ∈ pre, test s=false) :
    splitPast test pre=(pre,[]) := by
  induction pre with
  | nil => rfl
  | cons a pre ih =>
    have ha := h a (by simp)
    simp only [splitPast, ha, Bool.false_eq_true, ite_false]
    rw [ih (fun s hs => h s (by simp [hs]))]

theorem splitPast_entry (pre rest : List S) (s : S)
    (hpre : ∀ t ∈ pre, test t=false) (hs : test s=true) :
    splitPast test (pre ++ s :: rest)=(pre,s :: rest) := by
  induction pre with
  | nil => simp [splitPast,hs]
  | cons a pre ih =>
    have ha := hpre a (by simp)
    have hh := ih (fun t ht => hpre t (by simp [ht]))
    simp [splitPast,ha,hh]

variable {A : S → Type}

/-- At the first marked state, switch from the common outer strategy to the
continuation selected using that complete entry history. -/
def paste (outer : List S → (s : S) → A s)
    (pick : List S → S → List S → (s : S) → A s) :
    List S → (s : S) → A s :=
  fun history s =>
    match splitPast test history with
    | (pre, []) => if test s then pick pre s [] s else outer pre s
    | (pre, t :: rest) => pick pre t (t :: rest) s

theorem paste_outside (outer : List S → (s : S) → A s)
    (pick : List S → S → List S → (s : S) → A s)
    (pre : List S) (s : S) (hpre : ∀ t ∈ pre, test t=false) (hs : test s=false) :
    paste test outer pick pre s=outer pre s := by
  simp [paste, splitPast_clear test pre hpre, hs]

theorem paste_at_entry (outer : List S → (s : S) → A s)
    (pick : List S → S → List S → (s : S) → A s)
    (pre : List S) (s : S) (hpre : ∀ t ∈ pre, test t=false) (hs : test s=true) :
    paste test outer pick pre s=pick pre s [] s := by
  simp [paste, splitPast_clear test pre hpre, hs]

theorem paste_after_entry (outer : List S → (s : S) → A s)
    (pick : List S → S → List S → (s : S) → A s)
    (pre rest : List S) (entry s : S) (hpre : ∀ t ∈ pre, test t=false) (hs : test entry=true) :
    paste test outer pick (pre ++ entry :: rest) s=pick pre entry (entry :: rest) s := by
  simp [paste, splitPast_entry test pre rest entry hpre hs]

end Strategies

#print axioms CGS.joinPath_outcome
#print axioms paste_after_entry

end ATLstarMultiAgent


namespace ATLstarMultiAgent

open ATLstarNonfinite.ATL ATLstarNonfinite.CTL

theorem past_head {S : Type} (w : Path S) (k : Nat) :
    past w (k+1)=w 0 :: past (tail w 1) k := by
  rw [Nat.add_comm k 1,past_suffix w 1 k]
  rfl

theorem mem_past {S : Type} {w : Path S} {k : Nat} {s : S} :
    s ∈ past w k ↔ ∃ j < k, w j=s := by
  simp [past,List.mem_map,List.mem_range]

/-- A word whose first positions are prescribed by a finite history. -/
def joinWord {S : Type} (prior : List S) (v : Path S) : Path S :=
  fun j => if h : j < prior.length then prior[j] else v (j-prior.length)

theorem joinWord_past {S : Type} (w v : Path S) (k j : Nat) :
    joinWord (past w k) v j = if j < k then w j else v (j-k) := by
  by_cases h : j < k
  · simp [joinWord, h, past]
  · simp [joinWord, h]

end ATLstarMultiAgent

namespace ATLstarNonfinite.ATL.CGS
open ATLstarMultiAgent ATLstarNonfinite.CTL
variable {n : Nat} (M : CGS.{0} n)

theorem joinPath_val (w : M.Path) (l : Nat) (v : M.Path) (h : w.val l=v.val 0) :
    (M.joinPath w l v h).val = joinWord (past w.val l) v.val := by
  funext j
  exact (joinWord_past w.val v.val l j).symm

theorem joinWord_suffix (w : M.Path) (k : Nat) :
    joinWord (past w.val k) (M.suffix w k).val = w.val := by
  funext t
  rw [joinWord_past]
  by_cases h : t < k
  · exact ite_eq_left h
  · rw [ite_eq_right h]
    change w.val (k+(t-k))=w.val t
    rw [show k+(t-k)=t by omega]

def Forces (c : Coalition n) (s : M.State) (P : ATLstarNonfinite.CTL.Path M.State → Prop) : Prop :=
  ∃ σ : M.Strategy c, ∀ w : M.Path, M.Outcome s c σ w → P w.val

/-- A standard strategy is equivalent to an outer strategy, the payoff
on plays staying outside, and one continuation per first-entry history.
All moves before entry have exactly the original simultaneous semantics. -/
theorem forces_split (test : M.State → Bool) (c : Coalition n) (s : M.State)
    (P : ATLstarNonfinite.CTL.Path M.State → Prop) :
    M.Forces c s P ↔
      ∃ σ : M.Strategy c,
        (∀ w : M.Path, w.val 0=s → (∀ k, test (w.val k)=false) →
          (∀ k, M.follows σ w k) → P w.val) ∧
        (∀ (w : M.Path) (l : Nat), w.val 0=s →
          (∀ k < l, test (w.val k)=false) → test (w.val l)=true →
          (∀ k < l, M.follows σ w k) →
          M.Forces c (w.val l) (fun v => P (joinWord (past w.val l) v))) := by
  classical
  constructor
  · rintro ⟨σ,h⟩
    refine ⟨σ,fun w h0 _ hf => h w ⟨h0,hf⟩,?_⟩
    intro w l h0 _ _ hp
    refine ⟨M.continueStrategy σ (past w.val l),fun v hv => ?_⟩
    have he := hv.1.symm
    change P (joinWord (past w.val l) v.val)
    rw [← M.joinPath_val w l v he]
    exact h _ (M.joinPath_outcome σ s w l v he h0 hp hv)
  · rintro ⟨σ,hinf,hfin⟩
    let P' (hist : List M.State) (entry : M.State) :=
      M.Forces c entry (fun v => P (joinWord hist v))
    let pick (hist : List M.State) (entry : M.State) : M.Strategy c :=
      if hc : P' hist entry then Classical.choose hc else
        fun _ t i _ => M.defaultJoint t i
    have pick_spec {hist : List M.State} {entry : M.State} (hp : P' hist entry)
        (w : M.Path) (hw : M.Outcome entry c (pick hist entry) w) :
        P (joinWord hist w.val) := by
      apply Classical.choose_spec hp w
      simpa [pick,hp] using hw
    let τ : M.Strategy c :=
      paste test σ (fun hist entry => pick hist entry)
    have outside {w : M.Path} {k : Nat} (h : ∀ j ≤ k, test (w.val j)=false) :
        M.follows τ w k ↔ M.follows σ w k := by
      apply M.follows_congr rfl rfl rfl
      apply paste_outside test
      · intro t ht
        obtain ⟨j,hj,rfl⟩ := mem_past.1 ht
        exact h j (Nat.le_of_lt hj)
      · exact h k (Nat.le_refl _)
    refine ⟨τ,fun w hw => ?_⟩
    by_cases he : ∃ l, test (w.val l)=true
    · obtain ⟨l,hg,hclear⟩ : ∃ l, test (w.val l)=true ∧
          ∀ k < l, test (w.val k)=false := by
        obtain ⟨x,hx⟩ := he
        induction x using Nat.strongRecOn with
        | ind x ih =>
          by_cases h : ∃ j < x, test (w.val j)=true
          · obtain ⟨j,hj,ht⟩ := h
            exact ih j hj ht
          · refine ⟨x,hx,fun j hj => ?_⟩
            cases ht : test (w.val j)
            · rfl
            · exact False.elim (h ⟨j,hj,ht⟩)
      have hf : ∀ k < l, M.follows σ w k := fun k hk =>
        (outside (fun j hj => hclear j (by omega))).1 (hw.2 k)
      have hp : P' (past w.val l) (w.val l) :=
        hfin w l hw.1 hclear hg hf
      have hprior : ∀ t ∈ past w.val l, test t=false := by
        intro t ht
        obtain ⟨j,hj,rfl⟩ := mem_past.1 ht
        exact hclear j hj
      have htail : M.Outcome (w.val l) c (pick (past w.val l) (w.val l)) (M.suffix w l) := by
        refine ⟨rfl,fun j => ?_⟩
        change M.follows (pick (past w.val l) (w.val l)) (M.suffix w l) j
        have hu := (M.follows_suffix τ w l j).2 (hw.2 (l+j))
        apply (M.follows_congr rfl rfl rfl ?_).1 hu
        change τ (past w.val l ++ past (tail w.val l) j) (w.val (l+j)) =
          pick (past w.val l) (w.val l) (past (tail w.val l) j) (w.val (l+j))
        cases j with
        | zero =>
          simpa only [past,List.range_zero,List.map_nil,List.append_nil,Nat.add_zero] using
            (paste_at_entry test σ (fun hist entry => pick hist entry) _ _ hprior hg)
        | succ j =>
          rw [past_head]
          exact paste_after_entry test σ (fun hist entry => pick hist entry) _ _ _ _ hprior hg
      simpa only [M.joinWord_suffix] using pick_spec hp _ htail
    · have hc (k : Nat) : test (w.val k)=false := by
        cases ht : test (w.val k)
        · rfl
        · exact False.elim (he ⟨k,ht⟩)
      exact hinf w hw.1 hc (fun k => (outside (fun j _ => hc j)).1 (hw.2 k))

#print axioms forces_split

end ATLstarNonfinite.ATL.CGS

