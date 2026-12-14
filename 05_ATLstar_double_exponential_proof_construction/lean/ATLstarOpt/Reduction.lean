import ATLstarOpt.Deletion
import ATLstarOpt.Lines

namespace ATLstar.Opt
open Formula
universe u
variable {n : Nat} (a : Formula n)

abbrev ArenaFor := Machine (task a).X (Joint n (slots (allPaths a)).length)
variable (D : ArenaFor a) (g : D.Q → (task a).X → Joint n (slots (allPaths a)).length)

/-- This finite test checks a proposed controller without using a
semantic winning oracle. Every successful test entails a normal proof. -/
def validate : Bool :=
  Types.valid (comp ((task a).requests D g)) && Types.valid ((task a).Xi D g)

theorem validate_sound (ok : validate a D g=true) : NormalLines a := by
  let T := task a
  obtain ⟨cp,xi⟩ := Bool.and_eq_true_iff.mp ok
  have normal := assemble a (T.requests D g) (T.updates D g) (T.wf D g) (T.checked D g rfl)
    (Types.proves _ cp) (discharge rfl _ (Types.proves _ xi) (universal_all T))
  obtain ⟨p,h,s⟩ := normal
  obtain ⟨e,eq⟩ := export_ok _ _ h
  exact ⟨_,e,by rw [eq,s]⟩

theorem validates_winner (win : ∀ r x, D.Run r x (fun k => g (r k) (x k)) →
    ¬ (task a).goal x (fun k => g (r k) (x k))) : validate a D g=true :=
  Bool.and_eq_true_iff.mpr ⟨(Types.valid_iff _).mpr ((task a).comp_lin D g),
    (Types.valid_iff _).mpr ((task a).xi_lin D g win)⟩

theorem controller_iff : Valid.{u} a ↔ ∃ (M : ArenaFor a), ∃ g, validate a M g=true := by
  constructor
  · intro h
    obtain ⟨M,⟨f,win⟩|⟨r,win⟩⟩ := (task a).determined
    · exact ((task a).counter M f win ((finiteValid_allPaths a).mpr (valid_to_finiteValid h))).elim
    · exact ⟨M,r,validates_winner a M r win⟩
  · rintro ⟨M,r,ok⟩
    exact (lines_iff a).mpr (validate_sound a M r ok)

def BoundedTest (e : Nat) (f : Formula n) :=
  Cap e (nodes f) ∧ Cap e (Types.states f).length ∧
  Cap e (pruneRounds f) ∧ ∀ xs : List (Types.State f), xs.length ≤ (Types.states f).length →
    ∀ t, Cap e (Types.prune (Types.block f xs t) xs).2
where pruneRounds (f : Formula n) := (Types.prune (Types.live f) (Types.states f)).2

theorem test_bounds (b : Nat) (size : Cap b D.size) :
    let e := exponent (nodes (allPaths a)) b + 24
    BoundedTest e ((task a).Xi D g) ∧ BoundedTest e (comp ((task a).requests D g)) := by
  have test (e) (f : Formula n) (h : Cap e (nodes f)) (k : Cap e (2^rank f)) : BoundedTest e f := by
    obtain ⟨outer,inner⟩ := Types.rounds f
    exact ⟨h,by rwa [Types.count],Nat.le_trans outer k,fun xs hx t =>
      Nat.le_trans (inner xs (by rwa [Types.count] at hx) t) k⟩
  obtain ⟨i,c,ri,rc⟩ := double_bound a D g b size
  exact ⟨test _ _ i ri,test _ _ c rc⟩
end ATLstar.Opt
