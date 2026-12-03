import ATLstarLocalDivisor
import ATLstarSampling
import ATLstarRecurringFormula

/-! Finite segments with a prescribed product, allowing positions with no
letter. A segment containing a delimiter factors into its first prefix,
a sequence of complete gaps, and its final suffix, as in (c-4.3). -/
namespace ATLstar.Automata.MonoidTable
variable (M : MonoidTable)

inductive Segment (letters : Nat → M.Elem → Prop) : Nat → Nat → M.Elem → Prop
  | empty (i) : Segment letters i i M.one
  | snoc {i j m a} : Segment letters i j m → letters j a → Segment letters i (j+1) (M.mul m a)

variable {M} {S T : Nat → M.Elem → Prop}
theorem Segment.bound {i j m} (h : M.Segment S i j m) : i≤j := by
  induction h with | empty => omega | snoc _ _ ih => omega

theorem Segment.cover {i j m} (h : M.Segment S i j m) {k} (lo : i≤k) (hi : k<j) :
    ∃ a, S k a := by
  induction h with
  | empty => omega
  | @snoc j m a _ ha ih =>
    by_cases eq : k=j
    · exact ⟨a,eq ▸ ha⟩
    · exact ih (by omega)

theorem Segment.weaken {i j m} (h : M.Segment S i j m) (up : ∀ k a, S k a → T k a) :
    M.Segment T i j m := by
  induction h with | empty => exact .empty _ | snoc _ ha ih => exact .snoc ih (up _ _ ha)

theorem Segment.append {i j k m n} (h : M.Segment S i j m) (g : M.Segment S j k n) :
    M.Segment S i k (M.mul m n) := by
  induction g with
  | empty => simpa only [M.mul_one] using h
  | snoc _ ha ih => simpa only [M.assoc] using Segment.snoc ih ha

theorem Segment.unique {i j m n} (det : ∀ k a b, S k a → S k b → a=b)
    (h : M.Segment S i j m) (g : M.Segment S i j n) : m=n := by
  induction h generalizing n with
  | empty =>
    cases g with
    | empty => rfl
    | snoc prev _ => have := prev.bound; omega
  | snoc prev ha ih =>
    cases g with
    | empty => have := prev.bound; omega
    | snoc other hb => rw [ih other,det _ _ _ ha hb]

variable (M)
inductive Gaps (S : Nat → M.Elem → Prop) (C : Nat → Prop) (d : M.Elem) :
    Nat → Nat → M.Local d → Prop
  | start (i) : C i → Gaps S C d i i (M.center d)
  | extend {i j k g b} : Gaps S C d i j g → M.Segment S (j+1) k b → C k →
      Gaps S C d i k (M.localMul g (M.gap d b))

theorem Gaps.first_mark {S C d i j g} (h : M.Gaps S C d i j g) : C i := by
  induction h with | start hit => exact hit | extend _ _ _ ih => exact ih

def options (S : Nat → M.Elem → Prop) (C : Nat → Prop) (d : M.Elem) (k : Nat) (a : M.Elem) :=
  S k a ∨ C k ∧ a=d

theorem Gaps.expand {S C d i j g} (h : M.Gaps S C d i j g) :
    M.Segment (M.options S C d) i (j+1) g.val := by
  induction h with
  | start c =>
    simpa [center,M.one_mul] using
      (Segment.snoc (M:=M) (letters:=M.options S C d) (.empty _) (a:=d) (Or.inr ⟨c,rfl⟩))
  | @extend j k g b _ gap endMark ih =>
    have joined := ih.append (gap.weaken (fun _ _ h => Or.inl h))
    rw [M.combine_gap]
    exact .snoc joined (Or.inr ⟨endMark,rfl⟩)

theorem cut_at_marks (S : Nat → M.Elem → Prop) (C : Nat → Prop) (d : M.Elem) (i j m) :
    M.Segment (M.options S C d) i j m ↔ M.Segment S i j m ∨
      ∃ f l s, ∃ g : M.Local d, ∃ v, M.Segment S i f s ∧ M.Gaps S C d f l g ∧
        M.Segment S (l+1) j v ∧ M.mul (M.mul s g.val) v=m := by
  constructor
  · intro path
    induction path with
    | empty => exact Or.inl (.empty _)
    | @snoc j m a _ ha ih =>
      rcases ha with hs | ⟨hc,heq⟩
      · rcases ih with prev | ⟨f,l,s,g,v,pre,mid,last,rfl⟩
        · exact Or.inl (.snoc prev hs)
        · exact Or.inr ⟨f,l,s,g,M.mul v a,pre,mid,.snoc last hs,(M.assoc ..).symm⟩
      · subst a
        rcases ih with prev | ⟨f,l,s,g,v,pre,mid,last,rfl⟩
        · exact Or.inr ⟨j,j,m,M.center d,M.one,prev,.start j hc,.empty _,M.mul_one _⟩
        · refine Or.inr ⟨f,j,s,M.localMul g (M.gap d v),M.one,pre,.extend mid last hc,.empty _,?_⟩
          rw [M.mul_one,M.combine_gap]
          simp only [M.assoc]
  · rintro (h | ⟨_,_,_,_,_,pre,mid,last,rfl⟩)
    · exact h.weaken (fun _ _ h => Or.inl h)
    · exact ((pre.weaken (fun _ _ h => Or.inl h)).append (mid.expand M)).append
        (last.weaken (fun _ _ h => Or.inl h))


section
open LTL.Sampling
variable {C : Nat → Prop} (clock : Clock C) (S : Nat → M.Elem → Prop)
variable (separate : ∀ n b, S n b → ¬ C n)

def gapLetter (d : M.Elem) (k : Nat) (g : M.Local d) :=
  ∃ b l, M.Segment S (clock.time k+1) l b ∧ C l ∧ M.gap d b=g

include separate

theorem gap_end {k b l} (seg : M.Segment S (clock.time k+1) l b) (hc : C l) :
    clock.time (k+1)=l := by
  have bound := seg.bound
  rcases clock.advance k with ⟨_,never⟩ | ⟨lt,noMark⟩
  · exact (never l (by omega) hc).elim
  · have notEarly : ¬ l<clock.time (k+1) := fun early => noMark l (by omega) early hc
    have notLate : ¬ clock.time (k+1)<l := by
      intro late
      obtain ⟨x,hx⟩ := seg.cover (Nat.succ_le_of_lt lt) late
      exact separate _ x hx (clock.marked _)
    omega

theorem from_sample {d i j g} (seg : (M.divisor d).Segment (M.gapLetter clock S d) i j g) :
    M.Gaps S C d (clock.time i) (clock.time j) g := by
  induction seg with
  | empty => exact .start _ (clock.marked _)
  | @snoc j m a _ step ih =>
    obtain ⟨b,l,gap,hc,rfl⟩ := step
    rw [M.gap_end clock S separate gap hc]
    exact .extend ih gap hc

theorem to_sample {d i l g} (gaps : M.Gaps S C d (clock.time i) l g) :
    ∃ j, clock.time j=l ∧ (M.divisor d).Segment (M.gapLetter clock S d) i j g := by
  generalize startEq : clock.time i=f at gaps
  induction gaps with
  | start => exact ⟨i,startEq,.empty _⟩
  | extend _ seg hc ih =>
    obtain ⟨j,eq,prev⟩ := ih
    rw [← eq] at seg
    exact ⟨j+1,M.gap_end clock S separate seg hc,.snoc prev ⟨_,_,seg,hc,rfl⟩⟩

end

end ATLstar.Automata.MonoidTable
