import ATLstarPrefixSegments

/-! Equation (c-4.1), by induction on the size of the monoid and alphabet.
In the sampled word a missing next delimiter has no gap letter. The local
empty segment already permits stopping at the last delimiter, so identity
steps on the constant tail can be omitted. -/
namespace ATLstar.Automata.MonoidTable
open LTL Linear.Connective
variable (M : MonoidTable)

def Exclusive (D : List Nat) (test : Nat → LTL) (w : Word) :=
  ∀ a ∈ D, ∀ b ∈ D, ∀ k, (test a).holds w k → (test b).holds w k → a=b

def Letters (D : List Nat) (weight : Nat → M.Elem) (test : Nat → LTL) (w : Word) (k : Nat) (x : M.Elem) :=
  ∃ a ∈ D, weight a=x ∧ (test a).holds w k

def Describes (D : List Nat) (weight : Nat → M.Elem) (test : Nat → LTL)
    (R : M.Elem → LTL → LTL) := ∀ w, Exclusive D test w → ∀ m t i,
  (R m t).holds w i ↔ ∃ j, M.Segment (M.Letters D weight test w) i j m ∧ t.holds w j

private theorem identity_case (D : List Nat) (weight : Nat → M.Elem) (test : Nat → LTL)
    (unit : ∀ a ∈ D, weight a=M.one) : ∃ R, M.Describes D weight test R := by
  classical
  refine ⟨fun m t => if m=M.one then .untilF (someTest D test) t else .bot,?_⟩
  intro w _ m t i
  let S := M.Letters D weight test w
  have product {i j m} (h : M.Segment S i j m) : m=M.one := by
    induction h with
    | empty => rfl
    | snoc _ ha ih =>
      obtain ⟨a,mem,rfl,_⟩ := ha
      rw [ih,unit a mem,M.mul_one]
  by_cases eq : m=M.one
  · subst m
    simp only [↓reduceIte,holds]
    constructor
    · rintro ⟨j,hj,ht,tests⟩
      refine ⟨j,?_,ht⟩
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hj
      clear hj ht
      induction d with
      | zero => exact .empty _
      | succ d ih =>
        obtain ⟨a,mem,ha⟩ := (someTest_holds D test w (i+d)).mp (tests _ (by omega) (by omega))
        have last : S (i+d) M.one := ⟨a,mem,unit a mem,ha⟩
        exact M.mul_one M.one ▸ Segment.snoc (ih (fun k hk lt => tests k hk (by omega))) last
    · rintro ⟨j,path,ht⟩
      refine ⟨j,path.bound,ht,fun k lo hi => ?_⟩
      obtain ⟨_,a,mem,_,ha⟩ := path.cover lo hi
      exact (someTest_holds ..).mpr ⟨a,mem,ha⟩
  · simp only [eq,↓reduceIte,holds,false_iff]
    exact fun ⟨_,seg,_⟩ => eq (product seg)

private def without (D : List Nat) (c : Nat) := D.filter (· != c)
private theorem mem_without {D c a} : a ∈ without D c ↔ a∈D ∧ a≠c := by simp [without]

private noncomputable def code (x : M.Elem) : Nat := by classical exact M.elems.idxOf x
private def decode (i : Nat) : M.Elem := (M.elems[i]?).getD M.one
private noncomputable def codes := M.elems.map M.code
private theorem decode_code (x) : M.decode (M.code x)=x := by
  classical
  unfold decode code
  rw [List.getElem?_eq_some_iff.mpr ⟨List.idxOf_lt_length_of_mem (M.full x),List.getElem_idxOf _⟩]
  rfl

private theorem in_codes (b) : M.code b ∈ M.codes := List.mem_map.mpr ⟨b,M.full b,rfl⟩
private theorem code_decode {n} (h : n∈M.codes) : M.code (M.decode n)=n := by
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
  rw [M.decode_code]

private def gapWeight (d : M.Elem) (n : Nat) := M.gap d (M.decode n)
private def gapTest (n : Nat) : LTL := .atom (n+1)
private def atoms (c : LTL) (R : M.Elem → LTL → LTL) (v : M.Elem) (t : LTL) : Nat → LTL
  | 0 => .nextTime (R v t)
  | n+1 => .nextTime (R (M.decode n) c)

private theorem lift_gaps {D : List Nat} {weight : Nat → M.Elem} {test : Nat → LTL}
    {c : Nat} (hc : c∈D) {small : M.Elem → LTL → LTL} (hs : M.Describes (without D c) weight test small)
    {aux : M.Local (weight c) → LTL → LTL}
    (ha : (M.divisor (weight c)).Describes M.codes (M.gapWeight (weight c)) gapTest aux)
    (w : Word) (exclusive : Exclusive D test w) (v : M.Elem) (g : M.Local (weight c)) (t : LTL)
    (i : Nat) (marked : (test c).holds w i) :
    (Sampling.translate (test c) (M.atoms (test c) small v t) (aux g (.atom 0))).holds w i ↔
      ∃ l, M.Gaps (M.Letters (without D c) weight test w) ((test c).holds w) (weight c) i l g ∧
        ∃ j, M.Segment (M.Letters (without D c) weight test w) (l+1) j v ∧ t.holds w j := by
  let clock := Sampling.ofStart ((test c).holds w) i marked
  let S := M.Letters (without D c) weight test w
  let sampled := fun k n => (M.atoms (test c) small v t n).holds w (clock.time k)
  have smallEx : Exclusive (without D c) test w := fun a h b hb => exclusive a (mem_without.mp h).1 b (mem_without.mp hb).1
  have sep (k b) (h : S k b) : ¬ (test c).holds w k := by
    obtain ⟨a,mem,_,hp⟩ := h
    exact fun hit => (mem_without.mp mem).2 (exclusive a (mem_without.mp mem).1 c hc k hp hit)
  have det (k a b) (h : S k a) (h' : S k b) : a=b := by
    obtain ⟨x,hx,rfl,px⟩ := h
    obtain ⟨y,hy,rfl,py⟩ := h'
    exact congrArg weight (smallEx x hx y hy k px py)
  have gap (n k) : (gapTest n).holds sampled k ↔
      ∃ l, M.Segment S (clock.time k+1) l (M.decode n) ∧ (test c).holds w l := hs w smallEx _ _ _
  have valid : Exclusive M.codes gapTest sampled := by
    intro a ma b mb k h1 h2
    obtain ⟨l,p,hl⟩ := (gap a k).mp h1
    obtain ⟨l',q,hl'⟩ := (gap b k).mp h2
    have same := (M.gap_end clock S sep p hl).symm.trans (M.gap_end clock S sep q hl')
    subst l'
    exact (M.code_decode ma).symm.trans ((congrArg M.code (p.unique det q)).trans (M.code_decode mb))
  have relation : (M.divisor (weight c)).Letters M.codes (M.gapWeight (weight c)) gapTest sampled =
      M.gapLetter clock S (weight c) := by
    funext k x
    apply propext
    constructor
    · rintro ⟨a,_,eq,hit⟩
      obtain ⟨l,seg,hl⟩ := (gap a k).mp hit
      exact ⟨_,l,seg,hl,eq⟩
    · rintro ⟨b,l,seg,hl,rfl⟩
      refine ⟨M.code b,M.in_codes b,?_,(gap _ _).mpr ⟨l,?_,hl⟩⟩
      · simp [gapWeight,M.decode_code] <;> rfl
      · simpa only [M.decode_code] using seg
  change (Sampling.translate _ _ _).holds w (clock.time 0) ↔ _
  rw [Sampling.translate_correct w _ _ clock _ 0]
  change (aux g (.atom 0)).holds sampled 0 ↔ _
  refine (ha sampled valid g (.atom 0) 0).trans ?_
  rw [relation]
  constructor
  · rintro ⟨k,path,last⟩
    exact ⟨clock.time k,M.from_sample clock S sep path,(hs w smallEx v t _).mp last⟩
  · rintro ⟨l,mid,j,endSeg,ht⟩
    obtain ⟨k,eq,path⟩ := M.to_sample clock S sep (i:=0) mid
    exact ⟨k,path,(hs w smallEx v t _).mpr ⟨j,eq.symm ▸ endSeg,ht⟩⟩


private theorem extend_alphabet {D : List Nat} {weight : Nat → M.Elem} {test : Nat → LTL}
    {c : Nat} (hc : c∈D) {small : M.Elem → LTL → LTL} (hs : M.Describes (without D c) weight test small)
    {aux : M.Local (weight c) → LTL → LTL}
    (ha : (M.divisor (weight c)).Describes M.codes (M.gapWeight (weight c)) gapTest aux) :
    ∃ R, M.Describes D weight test R := by
  classical
  let d := weight c
  let cond := fun v g t => Sampling.translate (test c) (M.atoms (test c) small v t) (aux g (.atom 0))
  let second := fun m t => someTest M.elems (fun s => someTest M.elems (fun v =>
    someTest (M.divisor d).elems (fun g => if M.mul (M.mul s g.val) v=m
      then small s (.conj (test c) (cond v g t)) else .bot)))
  refine ⟨fun m t => disj (small m t) (second m t),?_⟩
  intro w exclusive m t i
  let S := M.Letters (without D c) weight test w
  let C := (test c).holds w
  have smallEx : Exclusive (without D c) test w := fun a h b hb => exclusive a (mem_without.mp h).1 b (mem_without.mp hb).1
  have letters : M.Letters D weight test w = M.options S C d := by
    funext k x
    apply propext
    constructor
    · rintro ⟨a,mem,rfl,hit⟩
      by_cases eq : a=c
      · exact Or.inr ⟨Eq.mp (congrArg (fun a => (test a).holds w k) eq) hit,congrArg weight eq⟩
      · exact Or.inl ⟨a,mem_without.mpr ⟨mem,eq⟩,rfl,hit⟩
    · rintro (⟨a,mem,rfl,hit⟩ | ⟨hit,rfl⟩)
      · exact ⟨a,(mem_without.mp mem).1,rfl,hit⟩
      · exact ⟨c,hc,rfl,hit⟩
  have splitOr : (disj (small m t) (second m t)).holds w i ↔
      (small m t).holds w i ∨ (second m t).holds w i := by
    change (¬ (¬ _ ∧ ¬ _)) ↔ _
    grind
  rw [splitOr,hs w smallEx m t i,letters]
  have alt : (second m t).holds w i ↔ ∃ s v, ∃ g : M.Local d, M.mul (M.mul s g.val) v=m ∧
      ∃ f l j, M.Segment S i f s ∧ M.Gaps S C d f l g ∧ M.Segment S (l+1) j v ∧ t.holds w j := by
    unfold second
    simp only [someTest_holds,M.full,(M.divisor d).full,true_and]
    constructor
    · rintro ⟨s,v,g,h⟩
      split at h
      · rename_i prod
        obtain ⟨f,pre,hc',hmid⟩ := (hs w smallEx s _ i).mp h
        obtain ⟨l,mid,j,last,ht⟩ := (M.lift_gaps hc hs ha w exclusive v g t f hc').mp hmid
        exact ⟨s,v,g,prod,f,l,j,pre,mid,last,ht⟩
      · exact False.elim h
    · rintro ⟨s,v,g,prod,f,l,j,pre,mid,last,ht⟩
      refine ⟨s,v,g,?_⟩
      simp only [prod,↓reduceIte]
      have hit := mid.first_mark M
      exact (hs w smallEx s _ i).mpr ⟨f,pre,hit,(M.lift_gaps hc hs ha w exclusive v g t f hit).mpr
        ⟨l,mid,j,last,ht⟩⟩
  rw [alt]
  constructor
  · rintro (⟨j,pre,ht⟩ | ⟨s,v,g,prod,f,l,j,pre,mid,last,ht⟩)
    · exact ⟨j,(M.cut_at_marks S C d i j m).mpr (Or.inl pre),ht⟩
    · exact ⟨j,(M.cut_at_marks S C d i j m).mpr (Or.inr ⟨f,l,s,g,v,pre,mid,last,prod⟩),ht⟩
  · rintro ⟨j,path,ht⟩
    rcases (M.cut_at_marks S C d i j m).mp path with h | ⟨f,l,s,g,v,pre,mid,last,prod⟩
    · exact Or.inl ⟨j,h,ht⟩
    · exact Or.inr ⟨s,v,g,prod,f,l,j,pre,mid,last,ht⟩

/-- The general finite-prefix theorem (c-4.1). The test at the end is
arbitrary, and the segment may be empty or contain no delimiter. -/
theorem prefix_formulas (M : MonoidTable) (D : List Nat) (weight : Nat → M.Elem) (test : Nat → LTL) :
    ∃ R, M.Describes D weight test R := by
  classical
  by_cases unit : ∀ a∈D, weight a=M.one
  · exact M.identity_case D weight test unit
  · have nonunit : ∃ c∈D, weight c≠M.one := Classical.byContradiction (fun no =>
        unit (fun c hc => Classical.byContradiction (fun bad => no ⟨c,hc,bad⟩)))
    obtain ⟨c,hc,diff⟩ := nonunit
    obtain ⟨small,hs⟩ := prefix_formulas M (without D c) weight test
    obtain ⟨aux,ha⟩ := prefix_formulas (M.divisor (weight c)) M.codes (M.gapWeight (weight c)) gapTest
    exact M.extend_alphabet hc hs ha
termination_by (M.elems.length,D.length)
decreasing_by
  · apply Prod.Lex.right
    apply List.length_filter_lt_length_iff_exists.mpr
    exact ⟨c,hc,by simp⟩
  · exact Prod.Lex.left _ _ (M.divisor_smaller diff)

end ATLstar.Automata.MonoidTable
