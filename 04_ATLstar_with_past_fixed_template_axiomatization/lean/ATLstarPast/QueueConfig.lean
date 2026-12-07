import ATLstarPast.RelativeLayering
import ATLstarPast.JointAction

/-! Section 8 of the paper: Compatible queue configurations, extending a good-layer
    prefix (Lemma 8.1), and recursive exit decomposition (Section 8.2). -/
namespace ATLstarPast.QueueConfig
open Expr Calculus BooleanReasoning TemporalDerivations OneStep
open LinearCompleteness CanonicalTypes OriginAndPastState QueueProgress RelativeLayering

/-! ### BitVec coalition algebra helpers -/

theorem disjoint_symm {n : Nat} {a b : Coalition n} (h : a &&& b = 0) : b &&& a = 0 := by
  simpa [BitVec.and_comm] using h

theorem sub_of_disjoint_sub {n : Nat} {a b d : Coalition n} (hd : (a &&& d) = a) (hdisj : a &&& b = 0) :
    (a &&& (d &&& ~~~b)) = a := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have h1 := congrArg (fun x : Coalition n => x[i]) hd
  have h2 := congrArg (fun x : Coalition n => x[i]) hdisj
  simp only [BitVec.getElem_and, BitVec.getElem_not] at h1 h2 ⊢
  cases ha : a[i] <;> cases hb : b[i] <;> cases hdi : d[i] <;> simp_all

theorem sub_or_left {n : Nat} {a b d : Coalition n} (ha : (a &&& d) = a) (hb : (b &&& d) = b) :
    ((a ||| b) &&& d) = (a ||| b) := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have h1 := congrArg (fun x : Coalition n => x[i]) ha
  have h2 := congrArg (fun x : Coalition n => x[i]) hb
  simp only [BitVec.getElem_and, BitVec.getElem_or] at h1 h2 ⊢
  cases ha' : a[i] <;> cases hb' : b[i] <;> cases hd' : d[i] <;> simp_all

theorem sub_and_not_eq {n : Nat} {a b d : Coalition n} :
    ((d &&& ~~~b) &&& ~~~a) = (d &&& ~~~(a ||| b)) := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_or]
  cases a[i] <;> cases b[i] <;> cases d[i] <;> rfl

/-! ### Linear persist-merge lemma -/

/-- Merging two `𝒫` objectives:
    `𝒫(J, T, Θ) ∧ 𝒫(W ∧ ¬d, W ∧ d, Π) → 𝒫(J ∧ W ∧ ¬d, (T ∧ W) ∨ (J ∧ W ∧ d), Θ ∧ Π)`. -/
theorem persist_merge {n : Nat} (J T Theta W d Pi : Formula n) :
    Proves (imp
      (conj (persist J T Theta) (persist (conj W (neg d)) (conj W d) Pi))
      (persist (conj J (conj W (neg d)))
        (disj (conj T W) (conj J (conj W d))) (conj Theta Pi))) := by
  let f : Formula n := imp
    (conj (persist (.atom 0) (.atom 1) (.atom 2))
          (persist (conj (.atom 3) (neg (.atom 4))) (conj (.atom 3) (.atom 4)) (.atom 5)))
    (persist (conj (.atom 0) (conj (.atom 3) (neg (.atom 4))))
      (disj (conj (.atom 1) (.atom 3)) (conj (.atom 0) (conj (.atom 3) (.atom 4))))
      (conj (.atom 2) (.atom 5)))
  have lin : Linear f :=
    linearImp
      (.conj (linearDisj (.untilCase (.atom 0) (.atom 1)) (.conj (linearAlways (.atom 0)) (.atom 2)))
        (linearDisj (.untilCase (.conj (.atom 3) (.neg (.atom 4))) (.conj (.atom 3) (.atom 4)))
          (.conj (linearAlways (.conj (.atom 3) (.neg (.atom 4)))) (.atom 5))))
      (linearDisj
        (.untilCase (.conj (.atom 0) (.conj (.atom 3) (.neg (.atom 4))))
          (linearDisj (.conj (.atom 1) (.atom 3)) (.conj (.atom 0) (.conj (.atom 3) (.atom 4)))))
        (.conj (linearAlways (.conj (.atom 0) (.conj (.atom 3) (.neg (.atom 4)))))
          (.conj (.atom 2) (.atom 5))))
  apply proves_subst_of_word_valid lin _
    (fun i => match i with | 0 => J | 1 => T | 2 => Theta | 3 => W | 4 => d | _ => Pi)
  intro w k
  simp only [f, persist, holds_imp, holds_disj, holds_always, LinearWords.holds]
  rintro ⟨h1, h2⟩
  rcases h1 with ⟨m1, hkm1, hTm1, hJ⟩ | ⟨hGJ, hTh⟩
  · rcases h2 with ⟨m2, hkm2, hWdm2, hWnd⟩ | ⟨hGWnd, _⟩
    · left
      by_cases hle : m1 ≤ m2
      · refine ⟨m1, hkm1, Or.inl ⟨hTm1, ?_⟩, fun i hki him1 => ⟨hJ i hki him1, hWnd i hki (by omega)⟩⟩
        by_cases heq : m1 = m2
        · exact (heq ▸ hWdm2).1
        · exact (hWnd m1 hkm1 (by omega)).1
      · refine ⟨m2, hkm2, Or.inr ⟨hJ m2 hkm2 (by omega), hWdm2⟩,
          fun i hki him2 => ⟨hJ i hki (by omega), hWnd i hki him2⟩⟩
    · left
      exact ⟨m1, hkm1, Or.inl ⟨hTm1, (hGWnd m1 hkm1).1⟩,
        fun i hki him1 => ⟨hJ i hki him1, hGWnd i hki⟩⟩
  · rcases h2 with ⟨m2, hkm2, hWdm2, hWnd⟩ | ⟨hGWnd, hPi⟩
    · left
      exact ⟨m2, hkm2, Or.inr ⟨hGJ m2 hkm2, hWdm2⟩,
        fun i hki him2 => ⟨hGJ i hki, hWnd i hki him2⟩⟩
    · right
      exact ⟨fun i hki => ⟨hGJ i hki, hGWnd i hki⟩, hTh, hPi⟩

/-! ### Normalized Request System (Section 6.3 + Section 8.1) -/

/-- A normalized strategic request (after converting `D_∅ → C_N` and `D_N → C_∅`). -/
structure RequestSpec (n : Nat) where
  pol : Polarity
  coal : Coalition n
  /-- Dual requests have proper coalitions (`D ⊂neq N`). -/
  proper : pol = .dual → coal ≠ Calculus.grand n
  /-- Request state formula `W_j = M_j α_j`. -/
  W : Formula.State n
  /-- Rank-drop trigger `d_j`. -/
  d : Formula.State n
  /-- Shift-invariant parity tail `Π_j`. -/
  Pi : Formula n
  /-- Provable shift-invariance `X Π_j ↔ Π_j`. -/
  shift : Proves (iffF (nextTime Pi) Pi)
  /-- Conditional progress certificate (Equation 6.4). -/
  progress : Proves (imp W.val (op pol coal (persist (conj W.val (neg d.val)) (conj W.val d.val) Pi)))
  /-- Nonempty list of Streett pairs `(p, q)` implied by `Π_j`. -/
  streett : List (Formula.State n × Formula.State n)
  streett_nonempty : streett ≠ []
  streett_valid : ∀ pq ∈ streett,
    Proves (imp Pi (imp (always (eventually pq.1.val)) (always (eventually pq.2.val))))

/-- A finite system of normalized positive and negative requests over a fixed base formula list. -/
structure RequestSystem (n : Nat) where
  base : List (Formula n)
  baseState : ∀ f ∈ base, Formula.isState f = true
  numPos : Nat
  numNeg : Nat
  posReq : Fin numPos → RequestSpec n
  negReq : Fin numNeg → RequestSpec n
  pos_pol : ∀ i, (posReq i).pol = .direct
  neg_pol : ∀ j, (negReq j).pol = .dual

namespace RequestSystem

variable {n : Nat}
local notation "F" => Formula n

abbrev ReqId (sys : RequestSystem n) := Sum (Fin sys.numPos) (Fin sys.numNeg)

def spec (sys : RequestSystem n) : sys.ReqId → RequestSpec n
  | .inl i => sys.posReq i
  | .inr j => sys.negReq j

/-- A progress item is a request together with one of its Streett pairs `(p, q)`. -/
abbrev Item (sys : RequestSystem n) := Σ r : sys.ReqId, Fin (sys.spec r).streett.length

def itemP (sys : RequestSystem n) (it : sys.Item) : Formula.State n :=
  ((sys.spec it.1).streett[it.2]).1

def itemQ (sys : RequestSystem n) (it : sys.Item) : Formula.State n :=
  ((sys.spec it.1).streett[it.2]).2

theorem item_streett (sys : RequestSystem n) (it : sys.Item) :
    Proves (imp (sys.spec it.1).Pi
      (imp (always (eventually (sys.itemP it).val)) (always (eventually (sys.itemQ it).val)))) :=
  (sys.spec it.1).streett_valid _ (List.getElem_mem _)

/-- Combined positive coalition and optional negative request of a prefix. -/
structure Modality (sys : RequestSystem n) where
  posIds : List (Fin sys.numPos)
  posCoal : Coalition n
  negId : Option (Fin sys.numNeg)

def Modality.empty (sys : RequestSystem n) : sys.Modality := ⟨[], 0, none⟩

def Modality.pol {sys : RequestSystem n} (m : sys.Modality) : Polarity :=
  match m.negId with
  | none => .direct
  | some _ => .dual

def Modality.coal {sys : RequestSystem n} (m : sys.Modality) : Coalition n :=
  match m.negId with
  | none => m.posCoal
  | some j => (sys.negReq j).coal &&& ~~~m.posCoal

def Modality.mem {sys : RequestSystem n} (m : sys.Modality) : sys.ReqId → Prop
  | .inl i => i ∈ m.posIds
  | .inr j => m.negId = some j

/-- Whether a request `r` can be compatibly added to modality `m`. -/
def Modality.compatible {sys : RequestSystem n} (m : sys.Modality) (r : sys.ReqId) : Prop :=
  m.mem r ∨
  match r with
  | .inl i =>
      (m.posCoal &&& (sys.posReq i).coal) = 0 ∧
      (∀ j, m.negId = some j → ((sys.posReq i).coal &&& (sys.negReq j).coal) = (sys.posReq i).coal)
  | .inr j =>
      m.negId = none ∧ ((m.posCoal &&& (sys.negReq j).coal) = m.posCoal)

def Modality.add {sys : RequestSystem n} (m : sys.Modality) (r : sys.ReqId) : sys.Modality :=
  match r with
  | .inl i =>
      if i ∈ m.posIds then m
      else { posIds := i :: m.posIds, posCoal := m.posCoal ||| (sys.posReq i).coal, negId := m.negId }
  | .inr j =>
      match m.negId with
      | some _ => m
      | none => { posIds := m.posIds, posCoal := m.posCoal, negId := some j }

theorem Modality.add_eq_self {sys : RequestSystem n} {m : sys.Modality} {r : sys.ReqId}
    (hMem : m.mem r) : m.add r = m := by
  cases r with
  | inl i =>
    have hi : i ∈ m.posIds := hMem
    simp [Modality.add, hi]
  | inr j =>
    have hj : m.negId = some j := hMem
    simp [Modality.add, hj]

theorem Modality.mem_add_self {sys : RequestSystem n} {m : sys.Modality} {r : sys.ReqId}
    (hCompat : m.compatible r) : (m.add r).mem r := by
  by_cases hMem : m.mem r
  · rw [Modality.add_eq_self hMem]; exact hMem
  · cases r with
    | inl i =>
      have hi : i ∉ m.posIds := hMem
      simp [Modality.add, Modality.mem, hi]
    | inr j =>
      have hNone : m.negId = none := (hCompat.resolve_left hMem).1
      simp [Modality.add, Modality.mem, hNone]

theorem Modality.mem_add_iff {sys : RequestSystem n} {m : sys.Modality} {r r' : sys.ReqId}
    (hCompat : m.compatible r) : (m.add r).mem r' ↔ r' = r ∨ m.mem r' := by
  by_cases hMem : m.mem r
  · rw [Modality.add_eq_self hMem]
    exact ⟨Or.inr, fun h => h.elim (fun eq => eq ▸ hMem) id⟩
  · cases r with
    | inl i =>
      have hi : i ∉ m.posIds := hMem
      cases r' with
      | inl i' => simp [Modality.add, Modality.mem, hi]
      | inr j' => simp [Modality.add, Modality.mem, hi]
    | inr j =>
      have hNone : m.negId = none := (hCompat.resolve_left hMem).1
      cases r' with
      | inl i' => simp [Modality.add, Modality.mem, hNone]
      | inr j' =>
        simp only [Modality.add, Modality.mem, hNone, Option.some.injEq, Sum.inr.injEq,
          reduceCtorEq, or_false]
        exact eq_comm

/-- Strategic merge lemma for adding a new compatible request `r` to modality `m`. -/
theorem modality_merge (sys : RequestSystem n) (m : sys.Modality) (r : sys.ReqId)
    (hCompat : m.compatible r) (hNew : ¬ m.mem r) (α β : F) :
    Proves (imp (conj (op m.pol m.coal α) (op (sys.spec r).pol (sys.spec r).coal β))
      (op (m.add r).pol (m.add r).coal (conj α β))) := by
  have hFresh := hCompat.resolve_left hNew
  cases r with
  | inl i =>
    have hNotIn : i ∉ m.posIds := hNew
    have hDisj : (m.posCoal &&& (sys.posReq i).coal) = 0 := hFresh.1
    have hPolR : (sys.posReq i).pol = .direct := sys.pos_pol i
    cases hNeg : m.negId with
    | none =>
      have hAdd : m.add (.inl i) =
          { posIds := i :: m.posIds, posCoal := m.posCoal ||| (sys.posReq i).coal, negId := none } := by
        simp [Modality.add, hNotIn, hNeg]
      rw [hAdd]
      simp only [Modality.pol, Modality.coal, hNeg, spec, hPolR, op]
      exact mergeCan m.posCoal (sys.posReq i).coal hDisj α β
    | some j =>
      have hSub : ((sys.posReq i).coal &&& (sys.negReq j).coal) = (sys.posReq i).coal := hFresh.2 j hNeg
      have hAdd : m.add (.inl i) =
          { posIds := i :: m.posIds, posCoal := m.posCoal ||| (sys.posReq i).coal, negId := some j } := by
        simp [Modality.add, hNotIn, hNeg]
      rw [hAdd]
      simp only [Modality.pol, Modality.coal, hNeg, spec, hPolR, op]
      have hSubEff : ((sys.posReq i).coal &&& ((sys.negReq j).coal &&& ~~~m.posCoal)) = (sys.posReq i).coal :=
        sub_of_disjoint_sub hSub (disjoint_symm hDisj)
      have hSubRule := subtractionCan hSubEff β α
      have hCoalEq : (((sys.negReq j).coal &&& ~~~m.posCoal) &&& ~~~(sys.posReq i).coal) =
          ((sys.negReq j).coal &&& ~~~(m.posCoal ||| (sys.posReq i).coal)) := by
        rw [sub_and_not_eq, BitVec.or_comm]
      rw [hCoalEq] at hSubRule
      have hSwap := mapOp .dual ((sys.negReq j).coal &&& ~~~(m.posCoal ||| (sys.posReq i).coal))
        (tautology (imp (conj β α) (conj α β)) (by simp; grind))
      exact imp_trans (tautology _ (by simp; grind)) (imp_trans hSubRule hSwap)
  | inr j =>
    obtain ⟨hNone, hSub⟩ := hFresh
    have hPolR : (sys.negReq j).pol = .dual := sys.neg_pol j
    have hAdd : m.add (.inr j) =
        { posIds := m.posIds, posCoal := m.posCoal, negId := some j } := by
      simp [Modality.add, hNone]
    rw [hAdd]
    simp only [Modality.pol, Modality.coal, hNone, spec, hPolR, op]
    exact subtractionCan hSub α β

/-- A packaged good-layer certificate for a prefix with modality `m` (Equation 8.1). -/
structure PrefixCert (sys : RequestSystem n) (m : sys.Modality) where
  J : Formula.State n
  T : Formula.State n
  Theta : F
  disj : Proves (neg (conj J.val T.val))
  cert : Proves (imp J.val (op m.pol m.coal (persist J.val T.val Theta)))
  shift : Proves (iffF (nextTime Theta) Theta)
  J_implies_W : ∀ r, m.mem r → Proves (imp J.val (conj (sys.spec r).W.val (neg (sys.spec r).d.val)))
  T_implies_W : ∀ r, m.mem r → Proves (imp T.val (sys.spec r).W.val)
  Theta_implies_Pi : ∀ r, m.mem r → Proves (imp Theta (sys.spec r).Pi)

def emptyCert (sys : RequestSystem n) : sys.PrefixCert (Modality.empty sys) where
  J := ⟨top, rfl⟩
  T := ⟨bot, rfl⟩
  Theta := top
  disj := tautology _ (by simp)
  cert := by
    have hTop := canTop (n := n) 0
    have hLin : Proves (imp (top : F) (persist top bot top)) := by
      let f : F := imp top (persist top bot top)
      have lin : Linear f := linearImp linearTop
        (linearDisj (.untilCase linearTop .bot) (.conj (linearAlways linearTop) linearTop))
      exact proves_of_word_valid lin (fun w k => by
        refine (holds_imp ..).mpr (fun _ => (holds_disj ..).mpr (Or.inr ⟨?_, holds_top w k⟩))
        exact (holds_always ..).mpr (fun _ _ => holds_top w _))
    exact fromTwo hTop (mapCan 0 hLin)
      (by simp [op, Modality.empty, Modality.pol, Modality.coal]; grind)
  shift := proves_of_word_valid (linearIff (.next linearTop) linearTop)
    (fun w k => by simp [LinearWords.holds])
  J_implies_W := fun r hr => by cases r <;> simp [Modality.empty, Modality.mem] at hr
  T_implies_W := fun r hr => by cases r <;> simp [Modality.empty, Modality.mem] at hr
  Theta_implies_Pi := fun r hr => by cases r <;> simp [Modality.empty, Modality.mem] at hr

/-- Merging a compatible request `r` into a parent `PrefixCert` (first step of Lemma 8.1). -/
noncomputable def mergeCert (sys : RequestSystem n) {m : sys.Modality} (P : sys.PrefixCert m)
    (r : sys.ReqId) (hCompat : m.compatible r) : sys.PrefixCert (m.add r) := by
  classical
  exact if hMem : m.mem r then
    (Modality.add_eq_self hMem).symm ▸ P
  else
    let sp := sys.spec r
    let J0 : Formula.State n := ⟨conj P.J.val (conj sp.W.val (neg sp.d.val)),
      conj_isState P.J.property (conj_isState sp.W.property sp.d.property)⟩
    let T0 : Formula.State n := ⟨disj (conj P.T.val sp.W.val) (conj P.J.val (conj sp.W.val sp.d.val)),
      disj_isState (conj_isState P.T.property sp.W.property)
        (conj_isState P.J.property (conj_isState sp.W.property sp.d.property))⟩
    let Theta0 : F := conj P.Theta sp.Pi
    { J := J0
      T := T0
      Theta := Theta0
      disj := fromOne P.disj (by simp [J0, T0]; grind)
      cert := by
        have hBoth : Proves (imp J0.val
            (conj (op m.pol m.coal (persist P.J.val P.T.val P.Theta))
                  (op sp.pol sp.coal (persist (conj sp.W.val (neg sp.d.val)) (conj sp.W.val sp.d.val) sp.Pi)))) :=
          fromTwo P.cert sp.progress (by simp [J0]; grind)
        have hMerge := sys.modality_merge m r hCompat hMem
          (persist P.J.val P.T.val P.Theta)
          (persist (conj sp.W.val (neg sp.d.val)) (conj sp.W.val sp.d.val) sp.Pi)
        have hLin := mapOp (m.add r).pol (m.add r).coal
          (persist_merge P.J.val P.T.val P.Theta sp.W.val sp.d.val sp.Pi)
        exact imp_trans hBoth (imp_trans hMerge hLin)
      shift := by
        have h1 := P.shift
        have h2 := sp.shift
        have hXConj : Proves (iffF (nextTime (conj P.Theta sp.Pi)) (conj (nextTime P.Theta) (nextTime sp.Pi))) :=
          iff_intro
            (fromTwo (mapX (tautology (imp (conj P.Theta sp.Pi) P.Theta) (by simp; grind)))
              (mapX (tautology (imp (conj P.Theta sp.Pi) sp.Pi) (by simp))) (by simp; grind))
            (nextConj P.Theta sp.Pi)
        have hPair : Proves (conj (iffF (nextTime P.Theta) P.Theta) (iffF (nextTime sp.Pi) sp.Pi)) :=
          fromTwo h1 h2 (fun _ x y => ⟨x, y⟩)
        exact fromTwo hXConj hPair (by simp [Theta0]; grind)
      J_implies_W := fun r' hr' => by
        rcases (Modality.mem_add_iff hCompat).mp hr' with rfl | hOld
        · exact tautology _ (by simp [J0, sp])
        · exact imp_trans (tautology _ (by simp [J0]; grind)) (P.J_implies_W r' hOld)
      T_implies_W := fun r' hr' => by
        rcases (Modality.mem_add_iff hCompat).mp hr' with rfl | hOld
        · exact tautology _ (by simp [T0, sp]; grind)
        · exact fromTwo (P.T_implies_W r' hOld) (P.J_implies_W r' hOld) (by simp [T0]; grind)
      Theta_implies_Pi := fun r' hr' => by
        rcases (Modality.mem_add_iff hCompat).mp hr' with rfl | hOld
        · exact tautology _ (by simp [Theta0, sp])
        · exact imp_trans (tautology _ (by simp [Theta0]; grind)) (P.Theta_implies_Pi r' hOld) }

private theorem cast_cert_J {sys : RequestSystem n} {m1 m2 : sys.Modality} (hEq : m1 = m2)
    (P : sys.PrefixCert m1) : (hEq ▸ P).J = P.J := by
  cases hEq; rfl

private theorem cast_cert_T {sys : RequestSystem n} {m1 m2 : sys.Modality} (hEq : m1 = m2)
    (P : sys.PrefixCert m1) : (hEq ▸ P).T = P.T := by
  cases hEq; rfl

theorem mergeCert_J_implies_parent (sys : RequestSystem n) {m : sys.Modality} (P : sys.PrefixCert m)
    (r : sys.ReqId) (hCompat : m.compatible r) :
    Proves (imp (sys.mergeCert P r hCompat).J.val P.J.val) := by
  classical
  unfold mergeCert
  by_cases hMem : m.mem r
  · rw [dite_eq_left hMem, cast_cert_J]
    exact tautology _ (by simp)
  · rw [dite_eq_right hMem]
    exact tautology _ (by simp; grind)

theorem mergeCert_T_def (sys : RequestSystem n) {m : sys.Modality} (P : sys.PrefixCert m)
    (r : sys.ReqId) (hCompat : m.compatible r) :
    Proves (imp (sys.mergeCert P r hCompat).T.val
      (disj P.T.val (conj P.J.val (sys.spec r).d.val))) := by
  classical
  unfold mergeCert
  by_cases hMem : m.mem r
  · rw [dite_eq_left hMem, cast_cert_T]
    exact tautology _ (by simp; grind)
  · rw [dite_eq_right hMem]
    exact tautology _ (by simp; grind)

/-- Relative layering of a progress item `it` on top of a merged `PrefixCert`. -/
noncomputable def itemLayers (sys : RequestSystem n) {m : sys.Modality} (P : sys.PrefixCert m)
    (it : sys.Item) (hCompat : m.compatible it.1) :
    let M := sys.mergeCert P it.1 hCompat
    LayerDecomposition sys.base (m.add it.1).pol (m.add it.1).coal M.J M.T
      (sys.itemP it) (sys.itemQ it) M.Theta :=
  let M := sys.mergeCert P it.1 hCompat
  buildLayers sys.base sys.baseState (m.add it.1).pol (m.add it.1).coal M.J M.T
    (sys.itemP it) (sys.itemQ it) M.Theta M.disj M.cert M.shift
    (imp_trans (M.Theta_implies_Pi it.1 (Modality.mem_add_self hCompat)) (sys.item_streett it))

/-- Good-layer prefix certificate after adding `it` at good round `r` (Lemma 8.1, good case). -/
noncomputable def goodChildCert (sys : RequestSystem n) {m : sys.Modality} (P : sys.PrefixCert m)
    (it : sys.Item) (hCompat : m.compatible it.1) (round : Nat) : sys.PrefixCert (m.add it.1) :=
  let M := sys.mergeCert P it.1 hCompat
  let L := sys.itemLayers P it hCompat
  let bef := L.before round
  let jb := JB (m.add it.1).pol (m.add it.1).coal M.J M.T (sys.itemP it) (sys.itemQ it) M.Theta bef.covered bef.isState
  let lb := LB M.J M.T (sys.itemQ it) bef.covered bef.isState
  let gc := L.good_cert round
  { J := jb
    T := lb
    Theta := M.Theta
    disj := gc.2.2.2
    cert := gc.1
    shift := M.shift
    J_implies_W := fun r hr =>
      imp_trans (tautology _ (by simp [jb, JB, F0]; grind)) (M.J_implies_W r hr)
    T_implies_W := fun r hr =>
      fromTwo (M.T_implies_W r hr) (M.J_implies_W r hr) (by simp [lb, LB, Tstar, F0]; grind)
    Theta_implies_Pi := M.Theta_implies_Pi }

/-! ### Indexed GoodPrefix and ConfiguredPrefix -/

/-- A configured prefix of good-layer items, indexed by its combined modality `m`. -/
inductive GoodPrefix (sys : RequestSystem n) : sys.Modality → Type where
  | empty : GoodPrefix sys (Modality.empty sys)
  | cons {m : sys.Modality} (parent : GoodPrefix sys m) (item : sys.Item)
      (compat : m.compatible item.1) (round : Nat) : GoodPrefix sys (m.add item.1)

noncomputable def GoodPrefix.cert {sys : RequestSystem n} :
    {m : sys.Modality} → GoodPrefix sys m → sys.PrefixCert m
  | _, .empty => sys.emptyCert
  | _, .cons parent item hCompat r => sys.goodChildCert parent.cert item hCompat r

def GoodPrefix.items {sys : RequestSystem n} : {m : sys.Modality} → GoodPrefix sys m → List sys.Item
  | _, .empty => []
  | _, .cons parent item _ _ => parent.items ++ [item]

noncomputable def GoodPrefix.stepTarget {sys : RequestSystem n} :
    {m : sys.Modality} → GoodPrefix sys m → Formula.State n
  | _, .empty => ⟨top, rfl⟩
  | _, .cons parent item hCompat r =>
    let C := sys.goodChildCert parent.cert item hCompat r
    ⟨disj C.J.val C.T.val, disj_isState C.J.property C.T.property⟩

theorem GoodPrefix.stepCert {sys : RequestSystem n} {m : sys.Modality} (P : GoodPrefix sys m) :
    Proves (imp P.cert.J.val (op m.pol m.coal (nextTime P.stepTarget.val))) := by
  cases P with
  | empty =>
    exact fromOne (live 0) (by simp [GoodPrefix.cert, emptyCert, GoodPrefix.stepTarget, Modality.empty,
      Modality.pol, Modality.coal, op, step])
  | cons parent item hCompat r =>
    exact ((sys.itemLayers parent.cert item hCompat).good_cert r).2.1

theorem GoodPrefix.stepTarget_implies_W {sys : RequestSystem n} {m : sys.Modality}
    (P : GoodPrefix sys m) (r : sys.ReqId) (hr : m.mem r) :
    Proves (imp P.stepTarget.val (sys.spec r).W.val) := by
  cases P with
  | empty =>
    cases r <;> simp [Modality.empty, Modality.mem] at hr
  | cons parent item hCompat round =>
    let C := sys.goodChildCert parent.cert item hCompat round
    exact fromTwo (C.J_implies_W r hr) (C.T_implies_W r hr)
      (by simp [GoodPrefix.stepTarget, C]; grind)

def GoodPrefix.levelOf {sys : RequestSystem n} (it : sys.Item) :
    {m : sys.Modality} → GoodPrefix sys m → Option Level
  | _, .empty => none
  | _, .cons parent item _ r =>
    if item = it then some (.good r) else parent.levelOf it

theorem GoodPrefix.mem_items_of_levelOf_some {sys : RequestSystem n} {m : sys.Modality}
    {P : GoodPrefix sys m} {it : sys.Item} {lvl : Level} (h : P.levelOf it = some lvl) :
    it ∈ P.items := by
  induction P with
  | empty => cases h
  | cons parent item _ r ih =>
    simp only [GoodPrefix.levelOf] at h
    by_cases hEq : item = it
    · subst hEq; simp [GoodPrefix.items]
    · simp only [hEq, ↓reduceIte] at h
      simp [GoodPrefix.items, ih h]

theorem GoodPrefix.J_implies_parent {sys : RequestSystem n} {m : sys.Modality}
    (parent : GoodPrefix sys m) (item : sys.Item)
    (hCompat : m.compatible item.1) (r : Nat) :
    Proves (imp (GoodPrefix.cons parent item hCompat r).cert.J.val parent.cert.J.val) := by
  have h1 : Proves (imp (sys.goodChildCert parent.cert item hCompat r).J.val
      (sys.mergeCert parent.cert item.1 hCompat).J.val) :=
    tautology _ (by simp [goodChildCert, JB, F0]; grind)
  exact imp_trans h1 (sys.mergeCert_J_implies_parent parent.cert item.1 hCompat)

theorem GoodPrefix.J_implies_neg_p {sys : RequestSystem n} {m : sys.Modality}
    (P : GoodPrefix sys m) (it : sys.Item) (hMem : it ∈ P.items) :
    Proves (imp P.cert.J.val (neg (sys.itemP it).val)) := by
  induction P with
  | empty => cases hMem
  | cons parent item hCompat r ih =>
    simp only [GoodPrefix.items, List.mem_append, List.mem_singleton] at hMem
    rcases hMem with hOld | rfl
    · exact imp_trans (GoodPrefix.J_implies_parent parent item hCompat r) (ih hOld)
    · exact tautology _ (by simp [GoodPrefix.cert, goodChildCert, JB]; grind)

theorem GoodPrefix.items_nodup_cons {sys : RequestSystem n} {m : sys.Modality}
    {parent : GoodPrefix sys m} {item : sys.Item}
    {hCompat : m.compatible item.1} {r : Nat}
    (hNodup : (GoodPrefix.cons parent item hCompat r).items.Nodup) :
    parent.items.Nodup ∧ item ∉ parent.items := by
  simp only [GoodPrefix.items] at hNodup
  exact ⟨(List.nodup_append.mp hNodup).1, fun hmem =>
    (List.nodup_append.mp hNodup).2.2 item hmem item List.mem_cons_self rfl⟩

/-- A fully configured prefix: either a `GoodPrefix` or a `GoodPrefix` capped by
    one transition layer (Section 8.1). -/
inductive ConfiguredPrefix (sys : RequestSystem n) : Type where
  | good {m : sys.Modality} (P : GoodPrefix sys m)
  | trans {m : sys.Modality} (parent : GoodPrefix sys m) (item : sys.Item)
      (compat : m.compatible item.1) (round : Nat)

def ConfiguredPrefix.mod {sys : RequestSystem n} : ConfiguredPrefix sys → sys.Modality
  | .good (m := m) _ => m
  | .trans (m := m) _ item _ _ => m.add item.1

noncomputable def ConfiguredPrefix.current {sys : RequestSystem n} :
    ConfiguredPrefix sys → Formula.State n
  | .good P => P.cert.J
  | .trans (m := m) parent item hCompat r =>
    let M := sys.mergeCert parent.cert item.1 hCompat
    let L := sys.itemLayers parent.cert item hCompat
    transFormula (m.add item.1).pol (m.add item.1).coal M.J M.T (sys.itemQ item)
      (L.mid r).covered (L.mid r).isState

noncomputable def ConfiguredPrefix.stepTarget {sys : RequestSystem n} :
    ConfiguredPrefix sys → Formula.State n
  | .good P => P.stepTarget
  | .trans parent item hCompat r =>
    let M := sys.mergeCert parent.cert item.1 hCompat
    let L := sys.itemLayers parent.cert item hCompat
    LB M.J M.T (sys.itemQ item) (L.mid r).covered (L.mid r).isState

def ConfiguredPrefix.items {sys : RequestSystem n} : ConfiguredPrefix sys → List sys.Item
  | .good P => P.items
  | .trans parent item _ _ => parent.items ++ [item]

def ConfiguredPrefix.levelOf {sys : RequestSystem n} (it : sys.Item) :
    ConfiguredPrefix sys → Option Level
  | .good P => P.levelOf it
  | .trans parent item _ r =>
    if item = it then some (.transition r) else parent.levelOf it

theorem ConfiguredPrefix.trans_implies_parent {sys : RequestSystem n} {m : sys.Modality}
    (parent : GoodPrefix sys m) (item : sys.Item)
    (hCompat : m.compatible item.1) (r : Nat) :
    Proves (imp (ConfiguredPrefix.trans parent item hCompat r).current.val parent.cert.J.val) := by
  have h1 : Proves (imp (ConfiguredPrefix.trans parent item hCompat r).current.val
      (sys.mergeCert parent.cert item.1 hCompat).J.val) :=
    tautology _ (by simp [ConfiguredPrefix.current, transFormula, F0]; grind)
  exact imp_trans h1 (sys.mergeCert_J_implies_parent parent.cert item.1 hCompat)

theorem ConfiguredPrefix.stepCert {sys : RequestSystem n} (C : ConfiguredPrefix sys) :
    Proves (imp C.current.val (op C.mod.pol C.mod.coal (nextTime C.stepTarget.val))) := by
  cases C with
  | good P => exact P.stepCert
  | trans parent item hCompat r =>
    exact tautology _ (by simp [ConfiguredPrefix.current, ConfiguredPrefix.stepTarget,
      ConfiguredPrefix.mod, transFormula])

theorem ConfiguredPrefix.stepTarget_implies_W {sys : RequestSystem n} (C : ConfiguredPrefix sys)
    (r : sys.ReqId) (hr : C.mod.mem r) :
    Proves (imp C.stepTarget.val (sys.spec r).W.val) := by
  cases C with
  | good P => exact P.stepTarget_implies_W r hr
  | trans parent item hCompat round =>
    let M := sys.mergeCert parent.cert item.1 hCompat
    exact fromTwo (M.T_implies_W r hr) (M.J_implies_W r hr)
      (by simp [ConfiguredPrefix.stepTarget, LB, Tstar, F0]; grind)

/-! ### Lemma 8.1: Extending a good-layer prefix for a consistent base cube -/

noncomputable def extendPrefix (sys : RequestSystem n) {m : sys.Modality}
    (P : GoodPrefix sys m) (item : sys.Item) (hCompat : m.compatible item.1)
    {t : F} (ht : t ∈ cubes sys.base)
    (hCons : Consistent (conj t (conj P.cert.J.val
      (conj (conj (sys.spec item.1).W.val (neg (sys.spec item.1).d.val))
            (neg (sys.itemQ item).val))))) :
    { C : ConfiguredPrefix sys //
      Consistent (conj t C.current.val) ∧
      C.items = P.items ++ [item] ∧
      (∀ it, it ≠ item → C.levelOf it = P.levelOf it) ∧
      C.levelOf item = some ((sys.itemLayers P.cert item hCompat).level t) } := by
  let M := sys.mergeCert P.cert item.1 hCompat
  let L := sys.itemLayers P.cert item hCompat
  have hF0Cons : Consistent (conj t (F0 M.J (sys.itemQ item)).val) := by
    classical
    apply hCons.consequence
    dsimp only [M]
    unfold mergeCert
    by_cases hMem : m.mem item.1
    · rw [dite_eq_left hMem, cast_cert_J]
      exact tautology _ (by simp [F0]; grind)
    · rw [dite_eq_right hMem]
      exact tautology _ (by simp [F0]; grind)
  have hAssigned := L.assigned t ht hF0Cons
  cases hLvl : L.level t with
  | good r =>
    rw [hLvl] at hAssigned
    refine ⟨.good (.cons P item hCompat r), hAssigned.2, rfl, ?_, ?_⟩
    · intro it hne
      simp [ConfiguredPrefix.levelOf, GoodPrefix.levelOf, Ne.symm hne]
    · simp [ConfiguredPrefix.levelOf, GoodPrefix.levelOf]
  | transition r =>
    rw [hLvl] at hAssigned
    refine ⟨.trans P item hCompat r, hAssigned.2, rfl, ?_, ?_⟩
    · intro it hne
      simp [ConfiguredPrefix.levelOf, Ne.symm hne]
    · simp [ConfiguredPrefix.levelOf]

/-! ### Section 8.2: Recursive Exit Decomposition -/

inductive DecompOutcome (sys : RequestSystem n) (t : F) (orig : ConfiguredPrefix sys) where
  | kept {m : sys.Modality} (P : GoodPrefix sys m) (heq : orig = .good P)
      (cons : Consistent (conj t P.cert.J.val))
  | dropped {m : sys.Modality} (parent : GoodPrefix sys m) (item : sys.Item)
      (hCompat : m.compatible item.1) (oldLvl : Level) (nextCfg : ConfiguredPrefix sys)
      (orig_has : orig.levelOf item = some oldLvl)
      (prefix_sub : ∀ it, it ∈ parent.items → orig.levelOf it = parent.levelOf it)
      (prefix_eq : ∃ tail, orig.items = parent.items ++ item :: tail)
      (next_items : nextCfg.items = parent.items ++ [item])
      (next_parent : ∀ it, it ≠ item → nextCfg.levelOf it = parent.levelOf it)
      (next_lvl : ∃ newLvl, nextCfg.levelOf item = some newLvl ∧ newLvl.index < oldLvl.index)
      (next_implies_par : Proves (imp nextCfg.current.val parent.cert.J.val))
      (cons : Consistent (conj t nextCfg.current.val))
  | reset {m : sys.Modality} (parent : GoodPrefix sys m) (item : sys.Item)
      (prefix_sub : ∀ it, it ∈ parent.items → orig.levelOf it = parent.levelOf it)
      (prefix_eq : ∃ tail, orig.items = parent.items ++ item :: tail)
      (hit : Member t (disj (sys.itemQ item).val (sys.spec item.1).d.val))
      (cons : Consistent (conj t parent.cert.J.val))

private theorem consistent_disj_split {xi a b : F} (hCons : Consistent xi)
    (hImp : Proves (imp xi (disj a b))) :
    Consistent (conj xi a) ∨ Consistent (conj xi b) := by
  classical
  apply Classical.byContradiction
  intro hNone
  have hna : Proves (neg (conj xi a)) := Classical.byContradiction (fun h => hNone (Or.inl h))
  have hnb : Proves (neg (conj xi b)) := Classical.byContradiction (fun h => hNone (Or.inr h))
  exact hCons (consequence [imp xi (disj a b), neg (conj xi a), neg (conj xi b)] (neg xi)
    (by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact hImp
      · exact hna
      · exact hnb)
    (by simp; grind))

private theorem mem_of_consistent_orList (sys : RequestSystem n) {xi t : F} {B : List F}
    (hCons : Consistent xi) (ht : t ∈ cubes sys.base)
    (hBSub : ∀ s ∈ B, s ∈ cubes sys.base)
    (hXiT : Proves (imp xi t)) (hXiB : Proves (imp xi (orList B))) : t ∈ B := by
  obtain ⟨v, hv, hRules⟩ := assignment hCons [imp xi t, imp xi (orList B)] (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact hXiT
    · exact hXiB)
  have htv : eval v t := (eval_imp ..).mp (hRules _ List.mem_cons_self) hv
  have hBv : eval v (orList B) := (eval_imp ..).mp (hRules _ (by simp)) hv
  obtain ⟨t', ht'B, ht'v⟩ := (eval_orList v B).mp hBv
  have hEq : t = t' := cube_unique ht (hBSub t' ht'B) v htv ht'v
  exact hEq ▸ ht'B

private theorem member_disj_of_consistent (sys : RequestSystem n) {t a b : F}
    (ht : t ∈ cubes sys.base) (ha : a ∈ sys.base) (hb : b ∈ sys.base)
    (hCons : Consistent (conj t (disj a b))) : Member t (disj a b) := by
  obtain ⟨v, ⟨htv, habv⟩, _⟩ := assignment hCons [] (by simp)
  intro w htw
  rcases (eval_disj v a b).mp habv with hav | hbv
  · exact (eval_disj w a b).mpr (Or.inl ((decides ht ha w htw).mp ((decides ht ha v htv).mpr hav)))
  · exact (eval_disj w a b).mpr (Or.inr ((decides ht hb w htw).mp ((decides ht hb v htv).mpr hbv)))

/-- Exit-only outcome (no `.kept` case) returned when `P.T` holds. -/
inductive ExitOutcome (sys : RequestSystem n) (t : F) (orig : ConfiguredPrefix sys) where
  | dropped {m : sys.Modality} (parent : GoodPrefix sys m) (item : sys.Item)
      (hCompat : m.compatible item.1) (oldLvl : Level) (nextCfg : ConfiguredPrefix sys)
      (orig_has : orig.levelOf item = some oldLvl)
      (prefix_sub : ∀ it, it ∈ parent.items → orig.levelOf it = parent.levelOf it)
      (prefix_eq : ∃ tail, orig.items = parent.items ++ item :: tail)
      (next_items : nextCfg.items = parent.items ++ [item])
      (next_parent : ∀ it, it ≠ item → nextCfg.levelOf it = parent.levelOf it)
      (next_lvl : ∃ newLvl, nextCfg.levelOf item = some newLvl ∧ newLvl.index < oldLvl.index)
      (next_implies_par : Proves (imp nextCfg.current.val parent.cert.J.val))
      (cons : Consistent (conj t nextCfg.current.val))
  | reset {m : sys.Modality} (parent : GoodPrefix sys m) (item : sys.Item)
      (prefix_sub : ∀ it, it ∈ parent.items → orig.levelOf it = parent.levelOf it)
      (prefix_eq : ∃ tail, orig.items = parent.items ++ item :: tail)
      (hit : Member t (disj (sys.itemQ item).val (sys.spec item.1).d.val))
      (cons : Consistent (conj t parent.cert.J.val))

def ExitOutcome.toDecomp {sys : RequestSystem n} {t : F} {orig : ConfiguredPrefix sys} :
    ExitOutcome sys t orig → DecompOutcome sys t orig
  | .dropped par it hc old next oh ps pe ni np nl nip c =>
      .dropped par it hc old next oh ps pe ni np nl nip c
  | .reset par it ps pe hit c => .reset par it ps pe hit c

/-- Section 8.2: Recursive exit decomposition of a `GoodPrefix` when `ξ` entails `P.T`. -/
noncomputable def decomposeGoodT (sys : RequestSystem n)
    (hBaseQD : ∀ (it : sys.Item), (sys.itemQ it).val ∈ sys.base ∧ (sys.spec it.1).d.val ∈ sys.base)
    {m : sys.Modality} (P : GoodPrefix sys m) (hNodup : P.items.Nodup)
    {xi t : F} (ht : t ∈ cubes sys.base)
    (hCons : Consistent xi) (hXiT : Proves (imp xi t))
    (hXiExit : Proves (imp xi P.cert.T.val)) :
    ExitOutcome sys t (.good P) := by
  classical
  induction P generalizing xi with
  | empty =>
    exfalso
    exact hCons (fromOne hXiExit (by simp [GoodPrefix.cert, emptyCert]))
  | cons parent item hCompat r ih =>
    have hNodupSplit := GoodPrefix.items_nodup_cons hNodup
    let M := sys.mergeCert parent.cert item.1 hCompat
    let L := sys.itemLayers parent.cert item hCompat
    let bef := L.before r
    have hSplit1 := consistent_disj_split hCons hXiExit
    by_cases hDrop : Consistent (conj xi (conj (F0 M.J (sys.itemQ item)).val
        (tauState bef.covered bef.isState).val))
    · have htInBef : t ∈ bef.covered :=
        mem_of_consistent_orList sys hDrop ht bef.sub
          (imp_trans (tautology _ (by simp; grind)) hXiT)
          (tautology _ (by simp [tauState]))
      obtain ⟨hLt, hF0Cons⟩ := L.before_lt r t htInBef
      have hAssigned := L.assigned t ht hF0Cons
      cases hNew : L.level t with
      | good r' =>
        rw [hNew] at hAssigned hLt
        refine .dropped parent item hCompat (.good r) (.good (.cons parent item hCompat r'))
          (by simp [ConfiguredPrefix.levelOf, GoodPrefix.levelOf])
          (fun it hit => by
            have hne : item ≠ it := fun h => hNodupSplit.2 (h ▸ hit)
            simp [ConfiguredPrefix.levelOf, GoodPrefix.levelOf, hne])
          ⟨[], rfl⟩
          rfl
          (fun it hne => by simp [ConfiguredPrefix.levelOf, GoodPrefix.levelOf, Ne.symm hne])
          ⟨.good r', by simp [ConfiguredPrefix.levelOf, GoodPrefix.levelOf], hLt⟩
          (GoodPrefix.J_implies_parent parent item hCompat r')
          hAssigned.2
      | transition r' =>
        rw [hNew] at hAssigned hLt
        refine .dropped parent item hCompat (.good r) (.trans parent item hCompat r')
          (by simp [ConfiguredPrefix.levelOf, GoodPrefix.levelOf])
          (fun it hit => by
            have hne : item ≠ it := fun h => hNodupSplit.2 (h ▸ hit)
            simp [ConfiguredPrefix.levelOf, GoodPrefix.levelOf, hne])
          ⟨[], rfl⟩
          rfl
          (fun it hne => by simp [ConfiguredPrefix.levelOf, Ne.symm hne])
          ⟨.transition r', by simp [ConfiguredPrefix.levelOf], hLt⟩
          (ConfiguredPrefix.trans_implies_parent parent item hCompat r')
          hAssigned.2
    · have hTstar : Consistent (conj xi (Tstar M.J M.T (sys.itemQ item)).val) :=
        hSplit1.resolve_right hDrop
      have hSplit2 := consistent_disj_split hTstar
        (tautology (imp (conj xi (Tstar M.J M.T (sys.itemQ item)).val)
          (disj M.T.val (conj M.J.val (sys.itemQ item).val))) (by simp [Tstar]))
      by_cases hHitQ : Consistent (conj (conj xi (Tstar M.J M.T (sys.itemQ item)).val)
          (conj M.J.val (sys.itemQ item).val))
      · have hParJ : Consistent (conj t parent.cert.J.val) :=
          hHitQ.consequence (fromTwo hXiT (sys.mergeCert_J_implies_parent parent.cert item.1 hCompat)
            (by simp [M]; grind))
        have hMemQD : Member t (disj (sys.itemQ item).val (sys.spec item.1).d.val) :=
          member_disj_of_consistent sys ht (hBaseQD item).1 (hBaseQD item).2
            (hHitQ.consequence (fromOne hXiT (by simp; grind)))
        exact .reset parent item
          (fun it hit => by
            have hne : item ≠ it := fun h => hNodupSplit.2 (h ▸ hit)
            simp [ConfiguredPrefix.levelOf, GoodPrefix.levelOf, hne])
          ⟨[], rfl⟩
          hMemQD hParJ
      · have hMT : Consistent (conj (conj xi (Tstar M.J M.T (sys.itemQ item)).val) M.T.val) :=
          hSplit2.resolve_right hHitQ
        let xi' := conj (conj xi (Tstar M.J M.T (sys.itemQ item)).val) M.T.val
        have hXi'T : Proves (imp xi' t) := imp_trans (tautology _ (by simp [xi']; grind)) hXiT
        have hSplit3 := consistent_disj_split hMT
          (imp_trans (tautology (imp xi' M.T.val) (by simp [xi']))
            (sys.mergeCert_T_def parent.cert item.1 hCompat))
        by_cases hHitD : Consistent (conj xi' (conj parent.cert.J.val (sys.spec item.1).d.val))
        · have hParJ : Consistent (conj t parent.cert.J.val) :=
            hHitD.consequence (fromOne hXi'T (by simp; grind))
          have hMemQD : Member t (disj (sys.itemQ item).val (sys.spec item.1).d.val) :=
            member_disj_of_consistent sys ht (hBaseQD item).1 (hBaseQD item).2
              (hHitD.consequence (fromOne hXi'T (by simp; grind)))
          exact .reset parent item
            (fun it hit => by
              have hne : item ≠ it := fun h => hNodupSplit.2 (h ▸ hit)
              simp [ConfiguredPrefix.levelOf, GoodPrefix.levelOf, hne])
            ⟨[], rfl⟩
            hMemQD hParJ
        · have hParT := hSplit3.resolve_right hHitD
          match ih hNodupSplit.1 hParT (imp_trans (tautology _ (by simp [xi']; grind)) hXi'T)
              (tautology _ (by simp)) with
          | .dropped par' it' hC' oldL nextC origH prefSub hpe nextIt nextPar nextL nip cons' =>
            have hParIn : ∀ it ∈ par'.items, it ∈ parent.items := fun it hit => by
              obtain ⟨tl, htl⟩ := hpe
              simp only [ConfiguredPrefix.items] at htl
              exact htl ▸ List.mem_append_left _ hit
            exact .dropped par' it' hC' oldL nextC
              (by
                have hne : item ≠ it' := fun heq =>
                  hNodupSplit.2 (heq ▸ GoodPrefix.mem_items_of_levelOf_some origH)
                simpa [ConfiguredPrefix.levelOf, GoodPrefix.levelOf, hne] using origH)
              (fun it hit => by
                have hne : item ≠ it := fun h => hNodupSplit.2 (h ▸ (hParIn it hit))
                simpa [ConfiguredPrefix.levelOf, GoodPrefix.levelOf, hne] using prefSub it hit)
              (by obtain ⟨tl, htl⟩ := hpe
                  simp only [ConfiguredPrefix.items] at htl
                  exact ⟨tl ++ [item], by simp [ConfiguredPrefix.items, GoodPrefix.items, htl, List.append_assoc]⟩)
              nextIt nextPar nextL nip cons'
          | .reset par' it' prefSub hpe hit' cons' =>
            have hParIn : ∀ it ∈ par'.items, it ∈ parent.items := fun it hit => by
              obtain ⟨tl, htl⟩ := hpe
              simp only [ConfiguredPrefix.items] at htl
              exact htl ▸ List.mem_append_left _ hit
            exact .reset par' it'
              (fun it hit => by
                have hne : item ≠ it := fun h => hNodupSplit.2 (h ▸ (hParIn it hit))
                simpa [ConfiguredPrefix.levelOf, GoodPrefix.levelOf, hne] using prefSub it hit)
              (by obtain ⟨tl, htl⟩ := hpe
                  simp only [ConfiguredPrefix.items] at htl
                  exact ⟨tl ++ [item], by simp [ConfiguredPrefix.items, GoodPrefix.items, htl, List.append_assoc]⟩)
              hit' cons'

/-- Section 8.2: Full step-target decomposition for any `ConfiguredPrefix` (good or transition). -/
noncomputable def decomposeStep (sys : RequestSystem n)
    (hBaseQD : ∀ (it : sys.Item), (sys.itemQ it).val ∈ sys.base ∧ (sys.spec it.1).d.val ∈ sys.base)
    (C : ConfiguredPrefix sys) (hNodup : C.items.Nodup)
    {xi t : F} (ht : t ∈ cubes sys.base)
    (hCons : Consistent xi) (hXiT : Proves (imp xi t))
    (hXiStep : Proves (imp xi C.stepTarget.val)) :
    DecompOutcome sys t C := by
  classical
  cases C with
  | good P =>
    cases P with
    | empty =>
      exact .kept .empty rfl
        (hCons.consequence (fromOne hXiT (by simp [GoodPrefix.cert, emptyCert])))
    | cons parent item hCompat r =>
      have hSplit := consistent_disj_split hCons hXiStep
      by_cases hStay : Consistent (conj xi (GoodPrefix.cons parent item hCompat r).cert.J.val)
      · exact .kept (.cons parent item hCompat r) rfl
          (hStay.consequence (fromOne hXiT (by simp; grind)))
      · have hExit := hSplit.resolve_left hStay
        exact (sys.decomposeGoodT hBaseQD (.cons parent item hCompat r) hNodup ht hExit
          (imp_trans (tautology _ (by simp; grind)) hXiT) (tautology _ (by simp [GoodPrefix.cert]))).toDecomp
  | trans parent item hCompat r =>
    have hNodupSplit : parent.items.Nodup ∧ item ∉ parent.items := by
      simp only [ConfiguredPrefix.items] at hNodup
      exact ⟨(List.nodup_append.mp hNodup).1, fun hmem =>
        (List.nodup_append.mp hNodup).2.2 item hmem item List.mem_cons_self rfl⟩
    let M := sys.mergeCert parent.cert item.1 hCompat
    let L := sys.itemLayers parent.cert item hCompat
    let mid := L.mid r
    have hSplit1 := consistent_disj_split hCons hXiStep
    by_cases hDrop : Consistent (conj xi (conj (F0 M.J (sys.itemQ item)).val
        (tauState mid.covered mid.isState).val))
    · have htInMid : t ∈ mid.covered :=
        mem_of_consistent_orList sys hDrop ht mid.sub
          (imp_trans (tautology _ (by simp; grind)) hXiT)
          (tautology _ (by simp [tauState]))
      obtain ⟨hLt, hF0Cons⟩ := L.mid_lt r t htInMid
      have hAssigned := L.assigned t ht hF0Cons
      cases hNew : L.level t with
      | good r' =>
        rw [hNew] at hAssigned hLt
        refine .dropped parent item hCompat (.transition r) (.good (.cons parent item hCompat r'))
          (by simp [ConfiguredPrefix.levelOf])
          (fun it hit => by
            have hne : item ≠ it := fun h => hNodupSplit.2 (h ▸ hit)
            simp [ConfiguredPrefix.levelOf, hne])
          ⟨[], rfl⟩
          rfl
          (fun it hne => by simp [ConfiguredPrefix.levelOf, GoodPrefix.levelOf, Ne.symm hne])
          ⟨.good r', by simp [ConfiguredPrefix.levelOf, GoodPrefix.levelOf], hLt⟩
          (GoodPrefix.J_implies_parent parent item hCompat r')
          hAssigned.2
      | transition r' =>
        rw [hNew] at hAssigned hLt
        refine .dropped parent item hCompat (.transition r) (.trans parent item hCompat r')
          (by simp [ConfiguredPrefix.levelOf])
          (fun it hit => by
            have hne : item ≠ it := fun h => hNodupSplit.2 (h ▸ hit)
            simp [ConfiguredPrefix.levelOf, hne])
          ⟨[], rfl⟩
          rfl
          (fun it hne => by simp [ConfiguredPrefix.levelOf, Ne.symm hne])
          ⟨.transition r', by simp [ConfiguredPrefix.levelOf], hLt⟩
          (ConfiguredPrefix.trans_implies_parent parent item hCompat r')
          hAssigned.2
    · have hTstar : Consistent (conj xi (Tstar M.J M.T (sys.itemQ item)).val) :=
        hSplit1.resolve_right hDrop
      have hSplit2 := consistent_disj_split hTstar
        (tautology (imp (conj xi (Tstar M.J M.T (sys.itemQ item)).val)
          (disj M.T.val (conj M.J.val (sys.itemQ item).val))) (by simp [Tstar]))
      by_cases hHitQ : Consistent (conj (conj xi (Tstar M.J M.T (sys.itemQ item)).val)
          (conj M.J.val (sys.itemQ item).val))
      · have hParJ : Consistent (conj t parent.cert.J.val) :=
          hHitQ.consequence (fromTwo hXiT (sys.mergeCert_J_implies_parent parent.cert item.1 hCompat)
            (by simp [M]; grind))
        have hMemQD : Member t (disj (sys.itemQ item).val (sys.spec item.1).d.val) :=
          member_disj_of_consistent sys ht (hBaseQD item).1 (hBaseQD item).2
            (hHitQ.consequence (fromOne hXiT (by simp; grind)))
        exact .reset parent item
          (fun it hit => by
            have hne : item ≠ it := fun h => hNodupSplit.2 (h ▸ hit)
            simp [ConfiguredPrefix.levelOf, hne])
          ⟨[], rfl⟩
          hMemQD hParJ
      · have hMT : Consistent (conj (conj xi (Tstar M.J M.T (sys.itemQ item)).val) M.T.val) :=
          hSplit2.resolve_right hHitQ
        let xi' := conj (conj xi (Tstar M.J M.T (sys.itemQ item)).val) M.T.val
        have hXi'T : Proves (imp xi' t) := imp_trans (tautology _ (by simp [xi']; grind)) hXiT
        have hSplit3 := consistent_disj_split hMT
          (imp_trans (tautology (imp xi' M.T.val) (by simp [xi']))
            (sys.mergeCert_T_def parent.cert item.1 hCompat))
        by_cases hHitD : Consistent (conj xi' (conj parent.cert.J.val (sys.spec item.1).d.val))
        · have hParJ : Consistent (conj t parent.cert.J.val) :=
            hHitD.consequence (fromOne hXi'T (by simp; grind))
          have hMemQD : Member t (disj (sys.itemQ item).val (sys.spec item.1).d.val) :=
            member_disj_of_consistent sys ht (hBaseQD item).1 (hBaseQD item).2
              (hHitD.consequence (fromOne hXi'T (by simp; grind)))
          exact .reset parent item
            (fun it hit => by
              have hne : item ≠ it := fun h => hNodupSplit.2 (h ▸ hit)
              simp [ConfiguredPrefix.levelOf, hne])
            ⟨[], rfl⟩
            hMemQD hParJ
        · have hParT := hSplit3.resolve_right hHitD
          match sys.decomposeGoodT hBaseQD parent hNodupSplit.1 ht hParT
              (imp_trans (tautology _ (by simp [xi']; grind)) hXi'T) (tautology _ (by simp)) with
          | .dropped par' it' hC' oldL nextC origH prefSub hpe nextIt nextPar nextL nip cons' =>
            have hParIn : ∀ it ∈ par'.items, it ∈ parent.items := fun it hit => by
              obtain ⟨tl, htl⟩ := hpe
              simp only [ConfiguredPrefix.items] at htl
              exact htl ▸ List.mem_append_left _ hit
            exact .dropped par' it' hC' oldL nextC
              (by
                have hne : item ≠ it' := fun heq =>
                  hNodupSplit.2 (heq ▸ GoodPrefix.mem_items_of_levelOf_some origH)
                simpa [ConfiguredPrefix.levelOf, hne] using origH)
              (fun it hit => by
                have hne : item ≠ it := fun h => hNodupSplit.2 (h ▸ (hParIn it hit))
                simpa [ConfiguredPrefix.levelOf, hne] using prefSub it hit)
              (by obtain ⟨tl, htl⟩ := hpe
                  simp only [ConfiguredPrefix.items] at htl
                  exact ⟨tl ++ [item], by simp [ConfiguredPrefix.items, htl, List.append_assoc]⟩)
              nextIt nextPar nextL nip cons'
          | .reset par' it' prefSub hpe hit' cons' =>
            have hParIn : ∀ it ∈ par'.items, it ∈ parent.items := fun it hit => by
              obtain ⟨tl, htl⟩ := hpe
              simp only [ConfiguredPrefix.items] at htl
              exact htl ▸ List.mem_append_left _ hit
            exact .reset par' it'
              (fun it hit => by
                have hne : item ≠ it := fun h => hNodupSplit.2 (h ▸ (hParIn it hit))
                simpa [ConfiguredPrefix.levelOf, hne] using prefSub it hit)
              (by obtain ⟨tl, htl⟩ := hpe
                  simp only [ConfiguredPrefix.items] at htl
                  exact ⟨tl ++ [item], by simp [ConfiguredPrefix.items, htl, List.append_assoc]⟩)
              hit' cons'

/-! ### Longest active prefix of a ConfiguredPrefix (Section 9.3) -/

noncomputable def GoodPrefix.activePrefix {sys : RequestSystem n}
    (active : sys.ReqId → Prop) : {m : sys.Modality} → GoodPrefix sys m → ConfiguredPrefix sys
  | _, .empty => .good .empty
  | _, .cons parent item hCompat r => by
    classical
    exact if (∀ it ∈ (GoodPrefix.cons parent item hCompat r).items, active it.1)
      then .good (.cons parent item hCompat r)
      else parent.activePrefix active

noncomputable def ConfiguredPrefix.activePrefix {sys : RequestSystem n}
    (active : sys.ReqId → Prop) : ConfiguredPrefix sys → ConfiguredPrefix sys
  | .good P => P.activePrefix active
  | .trans parent item hCompat r => by
    classical
    exact if (∀ it ∈ (ConfiguredPrefix.trans parent item hCompat r).items, active it.1)
      then .trans parent item hCompat r
      else parent.activePrefix active

theorem GoodPrefix.activePrefix_current {sys : RequestSystem n}
    (active : sys.ReqId → Prop) {m : sys.Modality} (P : GoodPrefix sys m) :
    Proves (imp P.cert.J.val (P.activePrefix active).current.val) := by
  induction P with
  | empty => exact tautology _ (by simp [GoodPrefix.activePrefix, ConfiguredPrefix.current])
  | cons parent item hCompat r ih =>
    unfold GoodPrefix.activePrefix
    split
    · exact tautology _ (by simp [ConfiguredPrefix.current])
    · exact imp_trans (GoodPrefix.J_implies_parent parent item hCompat r) ih

theorem ConfiguredPrefix.activePrefix_current {sys : RequestSystem n}
    (active : sys.ReqId → Prop) (C : ConfiguredPrefix sys) :
    Proves (imp C.current.val (C.activePrefix active).current.val) := by
  classical
  cases C with
  | good P => exact P.activePrefix_current active
  | trans parent item hCompat r =>
    simp only [ConfiguredPrefix.activePrefix]
    by_cases hAll : ∀ it ∈ (ConfiguredPrefix.trans parent item hCompat r).items, active it.1
    · rw [ite_eq_left hAll]
      exact tautology _ (by simp)
    · rw [ite_eq_right hAll]
      exact imp_trans (ConfiguredPrefix.trans_implies_parent parent item hCompat r)
        (parent.activePrefix_current active)

theorem GoodPrefix.mod_mem_iff {sys : RequestSystem n} {m : sys.Modality}
    (P : GoodPrefix sys m) (r : sys.ReqId) :
    m.mem r ↔ ∃ it ∈ P.items, it.1 = r := by
  induction P with
  | empty =>
    cases r <;> simp [Modality.empty, Modality.mem, GoodPrefix.items]
  | cons parent item hCompat round ih =>
    rw [Modality.mem_add_iff hCompat, ih]
    simp only [GoodPrefix.items, List.mem_append, List.mem_singleton]
    constructor
    · rintro (rfl | ⟨it, hit, rfl⟩)
      · exact ⟨item, Or.inr rfl, rfl⟩
      · exact ⟨it, Or.inl hit, rfl⟩
    · rintro ⟨it, hit | rfl, rfl⟩
      · exact Or.inr ⟨it, hit, rfl⟩
      · exact Or.inl rfl

theorem ConfiguredPrefix.mod_mem_iff {sys : RequestSystem n} (C : ConfiguredPrefix sys)
    (r : sys.ReqId) : C.mod.mem r ↔ ∃ it ∈ C.items, it.1 = r := by
  cases C with
  | good P => exact P.mod_mem_iff r
  | trans parent item hCompat _ =>
    rw [ConfiguredPrefix.mod, Modality.mem_add_iff hCompat, parent.mod_mem_iff]
    simp only [ConfiguredPrefix.items, List.mem_append, List.mem_singleton]
    constructor
    · rintro (rfl | ⟨it, hit, rfl⟩)
      · exact ⟨item, Or.inr rfl, rfl⟩
      · exact ⟨it, Or.inl hit, rfl⟩
    · rintro ⟨it, hit | rfl, rfl⟩
      · exact Or.inr ⟨it, hit, rfl⟩
      · exact Or.inl rfl

theorem GoodPrefix.activePrefix_all_active {sys : RequestSystem n}
    (active : sys.ReqId → Prop) {m : sys.Modality} (P : GoodPrefix sys m) :
    ∀ it ∈ (P.activePrefix active).items, active it.1 := by
  induction P with
  | empty => intro _ h; cases h
  | cons parent item hCompat r ih =>
    unfold GoodPrefix.activePrefix
    split
    · rename_i hAll; exact hAll
    · exact ih

theorem ConfiguredPrefix.activePrefix_all_active {sys : RequestSystem n}
    (active : sys.ReqId → Prop) (C : ConfiguredPrefix sys) :
    ∀ it ∈ (C.activePrefix active).items, active it.1 := by
  classical
  cases C with
  | good P => exact P.activePrefix_all_active active
  | trans parent item hCompat r =>
    simp only [ConfiguredPrefix.activePrefix]
    by_cases hAll : ∀ it ∈ (ConfiguredPrefix.trans parent item hCompat r).items, active it.1
    · rw [ite_eq_left hAll]; exact hAll
    · rw [ite_eq_right hAll]; exact parent.activePrefix_all_active active

theorem ConfiguredPrefix.activePrefix_mod_active {sys : RequestSystem n}
    (active : sys.ReqId → Prop) (C : ConfiguredPrefix sys) :
    ∀ r, (C.activePrefix active).mod.mem r → active r := by
  intro r hr
  obtain ⟨it, hit, rfl⟩ := (C.activePrefix active).mod_mem_iff r |>.mp hr
  exact C.activePrefix_all_active active it hit

theorem GoodPrefix.activePrefix_nodup {sys : RequestSystem n}
    (active : sys.ReqId → Prop) {m : sys.Modality} (P : GoodPrefix sys m)
    (hNodup : P.items.Nodup) : (P.activePrefix active).items.Nodup := by
  induction P with
  | empty => exact hNodup
  | cons parent item hCompat r ih =>
    unfold GoodPrefix.activePrefix
    split
    · exact hNodup
    · exact ih (GoodPrefix.items_nodup_cons hNodup).1

theorem ConfiguredPrefix.activePrefix_nodup {sys : RequestSystem n}
    (active : sys.ReqId → Prop) (C : ConfiguredPrefix sys)
    (hNodup : C.items.Nodup) : (C.activePrefix active).items.Nodup := by
  classical
  cases C with
  | good P => exact P.activePrefix_nodup active hNodup
  | trans parent item hCompat r =>
    simp only [ConfiguredPrefix.activePrefix]
    by_cases hAll : ∀ it ∈ (ConfiguredPrefix.trans parent item hCompat r).items, active it.1
    · rw [ite_eq_left hAll]; exact hNodup
    · rw [ite_eq_right hAll]
      simp only [ConfiguredPrefix.items] at hNodup
      exact parent.activePrefix_nodup active (List.nodup_append.mp hNodup).1

end RequestSystem
end ATLstarPast.QueueConfig
