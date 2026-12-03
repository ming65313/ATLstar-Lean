import ATLstarModal

/-! Pure LTL on infinite words, the truth lemma on fair sequences of types,
and translation into first-order logic over word positions (c3-2). -/
namespace ATLstar
universe u
inductive LTL where
  | atom (p : Nat)
  | bot
  | neg (a : LTL)
  | conj (a b : LTL)
  | nextTime (a : LTL)
  | untilF (a b : LTL)
  deriving DecidableEq

namespace LTL
abbrev Word := Nat → Nat → Prop

def holds (w : Word) : LTL → Nat → Prop
  | .atom p, k => w k p
  | .bot, _ => False
  | .neg a, k => ¬ a.holds w k
  | .conj a b, k => a.holds w k ∧ b.holds w k
  | .nextTime a, k => a.holds w (k+1)
  | .untilF a b, k => ∃ t, k ≤ t ∧ b.holds w t ∧ ∀ j, k ≤ j → j < t → a.holds w j

def embed {n} : LTL → Formula n
  | .atom p => .atom p
  | .bot => .bot
  | .neg a => .neg a.embed
  | .conj a b => .conj a.embed b.embed
  | .nextTime a => .nextTime a.embed
  | .untilF a b => .untilF a.embed b.embed

def parse {n} : Formula n → Option LTL
  | .atom p => some (.atom p)
  | .bot => some .bot
  | .neg a => .neg <$> parse a
  | .conj a b => return .conj (← parse a) (← parse b)
  | .can .. => none
  | .nextTime a => .nextTime <$> parse a
  | .untilF a b => return .untilF (← parse a) (← parse b)

theorem parse_embed (n) (a : LTL) : parse (a.embed (n := n)) = some a := by
  induction a <;> simp [embed, parse, *]

theorem of_ltlOver {n} (a : Formula n) (alphabet) (h : a.ltlOver alphabet = true) :
    ∃ f : LTL, f.embed = a := by
  induction a with
  | atom p => exact ⟨.atom p, rfl⟩
  | bot => exact ⟨.bot, rfl⟩
  | neg a ih =>
    obtain ⟨f, rfl⟩ := ih h
    exact ⟨.neg f, rfl⟩
  | conj a b ia ib =>
    obtain ⟨f, rfl⟩ := ia (Bool.and_eq_true_iff.mp h).1
    obtain ⟨g, rfl⟩ := ib (Bool.and_eq_true_iff.mp h).2
    exact ⟨.conj f g, rfl⟩
  | nextTime a ih =>
    obtain ⟨f, rfl⟩ := ih h
    exact ⟨.nextTime f, rfl⟩
  | untilF a b ia ib =>
    obtain ⟨f, rfl⟩ := ia (Bool.and_eq_true_iff.mp h).1
    obtain ⟨g, rfl⟩ := ib (Bool.and_eq_true_iff.mp h).2
    exact ⟨.untilF f g, rfl⟩
  | can c a ih => cases h

/-- Word substitution even for path-formula inputs, evaluated on the same path. -/
theorem holds_inst {n} (M : CGS.{u} n) (path : M.Path) (image : Nat → Formula n)
    (a : LTL) (k : Nat) :
    M.Holds (a.embed.subst image) path k ↔ a.holds (fun l p => M.Holds (image p) path l) k := by
  induction a generalizing k with
  | atom p => rfl
  | bot => rfl
  | neg a ih => exact not_congr (ih k)
  | conj a b ia ib => exact and_congr (ia k) (ib k)
  | nextTime a ih => exact ih (k+1)
  | untilF a b ia ib => simp only [embed, Formula.subst, CGS.Holds, holds, ia, ib]

/-- The deterministic chain realizing an arbitrary infinite word. Lifting the
states lets the result apply to validity at any specified model universe. -/
def chain (n : Nat) (w : Word) : CGS.{u} n where
  State := ULift.{u} Nat
  inhabitedState := ⟨⟨0⟩⟩
  Action := fun _ _ => PUnit
  inhabitedAction := fun _ _ => ⟨PUnit.unit⟩
  outcome := fun s _ => ⟨s.down + 1⟩
  value := fun p s => w s.down p

def chainPath (n : Nat) (w : Word) : (chain.{u} n w).Path :=
  ⟨fun k => ⟨k⟩, fun _ => ⟨fun _ => PUnit.unit, rfl⟩⟩

theorem valid_embed_iff (n : Nat) (a : LTL) :
    Valid.{u} (a.embed (n := n)) ↔ ∀ w k, a.holds w k := by
  constructor
  · intro h w k
    have eq := holds_inst (chain.{u} n w) (chainPath n w) Formula.atom a k
    rw [Formula.subst_id] at eq
    exact eq.mp (h _ _ _)
  · intro h M w k
    have eq := holds_inst M w Formula.atom a k
    rw [Formula.subst_id] at eq
    exact eq.mpr (h _ k)

def subformulas : LTL → List LTL
  | .atom p => [.atom p]
  | .bot => [.bot]
  | .neg a => .neg a :: a.subformulas
  | .conj a b => .conj a b :: (a.subformulas ++ b.subformulas)
  | .nextTime a => .nextTime a :: a.subformulas
  | .untilF a b => .untilF a b :: (a.subformulas ++ b.subformulas)

theorem self_mem (a : LTL) : a ∈ a.subformulas := by cases a <;> simp [subformulas]

/-- Local type constraints and eventual fulfillment along one infinite walk. -/
structure FairTypes (S : List LTL) where
  member : Nat → LTL → Prop
  bot : LTL.bot ∈ S → ∀ k, ¬ member k .bot
  neg : ∀ a, LTL.neg a ∈ S → ∀ k, member k (.neg a) ↔ ¬ member k a
  conj : ∀ a b, LTL.conj a b ∈ S → ∀ k, member k (.conj a b) ↔ member k a ∧ member k b
  nextTime : ∀ a, LTL.nextTime a ∈ S → ∀ k, member k (.nextTime a) ↔ member (k+1) a
  unfoldUntil : ∀ a b, LTL.untilF a b ∈ S → ∀ k, member k (.untilF a b) ↔
    member k b ∨ (member k a ∧ member (k+1) (.untilF a b))
  fulfill : ∀ a b, LTL.untilF a b ∈ S → ∀ k, member k (.untilF a b) →
    ∃ t, k ≤ t ∧ member t b

private theorem until_on_walk {A B U : Nat → Prop}
    (unroll : ∀ k, U k ↔ B k ∨ (A k ∧ U (k+1)))
    (fair : ∀ k, U k → ∃ t, k ≤ t ∧ B t) (k : Nat) :
    U k ↔ ∃ t, k ≤ t ∧ B t ∧ ∀ j, k ≤ j → j < t → A j := by
  classical
  have forward (len : Nat) (k : Nat) (hu : U k) (hb : B (k+len)) :
      ∃ t, k ≤ t ∧ B t ∧ ∀ j, k ≤ j → j < t → A j := by
    induction len generalizing k with
    | zero => exact ⟨k, Nat.le_refl _, hb, fun _ _ _ => by omega⟩
    | succ l ih =>
      rcases (unroll k).mp hu with now | ⟨ha, next⟩
      · exact ⟨k, Nat.le_refl _, now, fun _ _ _ => by omega⟩
      · have eq : k + (l+1) = (k+1)+l := by omega
        obtain ⟨t, ht, bt, mid⟩ := ih (k+1) next (eq ▸ hb)
        refine ⟨t, by omega, bt, fun j lo hi => ?_⟩
        by_cases same : j = k
        · exact same ▸ ha
        · exact mid _ (by omega) hi
  constructor
  · intro h
    obtain ⟨t, ht, hb⟩ := fair k h
    exact forward (t-k) k h (by simpa [Nat.add_sub_of_le ht] using hb)
  · rintro ⟨t, ht, hb, mid⟩
    have back (d : Nat) (j : Nat) (endEq : j+d=t) (lo : k ≤ j) : U j := by
      induction d generalizing j with
      | zero =>
        have eq : j=t := by omega
        exact (unroll j).mpr (Or.inl (eq ▸ hb))
      | succ d ih =>
        exact (unroll j).mpr (Or.inr ⟨mid _ lo (by omega), ih (j+1) (by omega) (by omega)⟩)
    exact back (t-k) k (by omega) (Nat.le_refl _)

theorem FairTypes.truth {S : List LTL} (T : FairTypes S) (a : LTL)
    (closed : ∀ f ∈ a.subformulas, f ∈ S) (k : Nat) :
    T.member k a ↔ a.holds (fun j p => T.member j (.atom p)) k := by
  induction a generalizing k with
  | atom => rfl
  | bot => exact ⟨T.bot (closed _ LTL.bot.self_mem) k, False.elim⟩
  | neg a ih =>
    exact (T.neg a (closed _ (LTL.neg a).self_mem) k).trans (not_congr (ih (fun f hf => closed f (by simp [subformulas, hf])) k))
  | conj a b ia ib =>
    exact (T.conj a b (closed _ (LTL.conj a b).self_mem) k).trans (and_congr
      (ia (fun f hf => closed f (by simp [subformulas, hf])) k)
      (ib (fun f hf => closed f (by simp [subformulas, hf])) k))
  | nextTime a ih =>
    exact (T.nextTime a (closed _ (LTL.nextTime a).self_mem) k).trans (ih (fun f hf => closed f (by simp [subformulas, hf])) (k+1))
  | untilF a b ia ib =>
    have ha := ia (fun f hf => closed f (by simp [subformulas, hf]))
    have hb := ib (fun f hf => closed f (by simp [subformulas, hf]))
    have mem := closed _ (untilF a b).self_mem
    have eq := until_on_walk (T.unfoldUntil a b mem) (T.fulfill a b mem) k
    simpa only [holds, ha, hb] using eq

/-- Ordinary first-order formulas with de Bruijn indices for position variables. -/
inductive FO where
  | pred (p x : Nat)
  | lt (x y : Nat)
  | eq (x y : Nat)
  | bot
  | neg (a : FO)
  | conj (a b : FO)
  | ex (a : FO)

namespace FO
def sat (w : Word) (env : Nat → Nat) : FO → Prop
  | .pred p x => w (env x) p
  | .lt x y => env x < env y
  | .eq x y => env x = env y
  | .bot => False
  | .neg a => ¬ a.sat w env
  | .conj a b => a.sat w env ∧ b.sat w env
  | .ex a => ∃ t, a.sat w (fun i => match i with | 0 => t | j+1 => env j)
def le (x y : Nat) := neg (lt y x)
def all (a : FO) := neg (ex (neg a))
def imp (a b : FO) := neg (conj a (neg b))
end FO

def translate (x : Nat) : LTL → FO
  | .atom p => .pred p x
  | .bot => .bot
  | .neg a => .neg (a.translate x)
  | .conj a b => .conj (a.translate x) (b.translate x)
  | .nextTime a => .ex (.conj (.lt (x+1) 0) (.conj
      (.neg (.ex (.conj (.lt (x+2) 0) (.lt 0 1)))) (a.translate 0)))
  | .untilF a b => .ex (.conj (.le (x+1) 0) (.conj (b.translate 0)
      (.all (.imp (.conj (.le (x+2) 0) (.lt 0 1)) (a.translate 0)))))

theorem translate_correct (w : Word) (a : LTL) (env : Nat → Nat) (x : Nat) :
    (a.translate x).sat w env ↔ a.holds w (env x) := by
  classical
  induction a generalizing env x with
  | atom p => rfl
  | bot => rfl
  | neg a ih => exact not_congr (ih env x)
  | conj a b ia ib => exact and_congr (ia env x) (ib env x)
  | nextTime a ih =>
    simp only [translate, FO.sat, ih, holds]
    constructor
    · rintro ⟨t, lt, gap, ht⟩
      have eq : t = env x + 1 := by
        apply Classical.byContradiction
        intro neq
        exact gap ⟨env x + 1, by omega, by omega⟩
      exact eq ▸ ht
    · intro h
      exact ⟨env x+1, by omega, fun ⟨_, _, _⟩ => by omega, h⟩
  | untilF a b ia ib =>
    simp [translate, FO.all, FO.imp, FO.le, FO.sat, ia, ib, holds]

def sentence (a : LTL) : FO := .ex (.conj (.neg (.ex (.lt 0 1))) (a.translate 0))

theorem sentence_correct (w : Word) (a : LTL) (env : Nat → Nat) :
    a.sentence.sat w env ↔ a.holds w 0 := by
  simp only [sentence, FO.sat, translate_correct]
  constructor
  · rintro ⟨t, h, ht⟩
    have eq : t = 0 := by
      apply Classical.byContradiction
      intro neq
      exact h ⟨0, by omega⟩
    exact eq ▸ ht
  · exact fun h => ⟨0, fun ⟨_, lt⟩ => (Nat.not_lt_zero _ lt), h⟩

end LTL
end ATLstar
