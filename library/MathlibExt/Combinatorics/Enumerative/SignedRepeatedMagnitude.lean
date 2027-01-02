/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2
import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2LastBars

/-! # Marking repeated magnitudes in signed inversion sequences

All four pairs forbid unequal barred magnitudes. For the first three, mark either every
copy of one magnitude or only its first (or last) copy. For the last pair the ordinary
magnitudes are distinct: exchange a single ordinary endpoint among copies of the barred
magnitude. These bijections leave every magnitude, and hence every positional bound, intact.
The fourth retagging and its endpoint facts are reused from the proof for Class 87.
Mansour and Safadi give the first bijection explicitly and indicate the others by analogy in
[Theorem 12, p. 41](https://math.colgate.edu/~integers/aa74/aa74.pdf#page=41).
-/

namespace MetaMathlibExt
namespace BarEndpoints

private abbrev Entry := ℕ × Bool
private abbrev W (n : ℕ) := Fin n → Entry
private abbrev Bounded {n} (w : W n) := ∀ i, (w i).1 ≤ i.val
private abbrev Bar {n} (w : W n) (i : Fin n) := (w i).2 = true
private abbrev Mag {n} (w : W n) (i : Fin n) := (w i).1
-- Read the word from the right if the required distinguished copy is the last one.
private def Before {n : ℕ} (rev : Bool) (i j : Fin n) := if rev then j < i else i < j
private def First {n} (rev : Bool) (w : W n) (i : Fin n) :=
  ∀ j, Before rev j i → Mag w j ≠ Mag w i

private lemma first_copy {n} (rev : Bool) (w : W n) (i : Fin n) :
    ∃ j, Mag w j = Mag w i ∧ First rev w j ∧ (j = i ∨ Before rev j i) := by
  let F := Finset.univ.filter fun j ↦ Mag w j = Mag w i
  have hi : i ∈ F := by simp [F]
  have he : F.Nonempty := ⟨i, hi⟩
  cases rev with
  | false =>
    let j := F.min' he
    have hj := F.min'_mem he
    have hji : Mag w j = Mag w i := (Finset.mem_filter.mp hj).2
    refine ⟨j, hji, fun k hk h ↦ ?_, (F.min'_le i hi).eq_or_lt⟩
    exact hk.not_ge (F.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.trans hji⟩))
  | true =>
    let j := F.max' he
    have hj := F.max'_mem he
    have hji : Mag w j = Mag w i := (Finset.mem_filter.mp hj).2
    refine ⟨j, hji, fun k hk h ↦ ?_, (F.le_max' i hi).eq_or_lt.imp Eq.symm id⟩
    exact hk.not_ge (F.le_max' k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.trans hji⟩))

private lemma before_trans {n} {rev : Bool} {i j k : Fin n}
    (h : Before rev i j) (h' : Before rev j k) : Before rev i k := by
  cases rev <;> simp_all only [Before, Bool.false_eq_true, ite_false, ite_true] <;> omega

private abbrev Uniform {n} (w : W n) := ∀ i j, Bar w i → Bar w j → Mag w i = Mag w j
private abbrev AllCopies {n} (w : W n) := ∀ i j, Bar w i → Mag w i = Mag w j → Bar w j
private abbrev Extreme {n} (rev : Bool) (w : W n) := ∀ i, Bar w i → First rev w i
private abbrev Outside {n} (rev : Bool) (R : ℕ → ℕ → Prop) (w : W n) :=
  ∀ i j, Before rev i j → Bar w i → Mag w i ≠ Mag w j → R (Mag w i) (Mag w j)

private def Allowed {n} (rev single : Bool) (R : ℕ → ℕ → Prop) (w : W n) :=
  Bounded w ∧ Uniform w ∧ Outside rev R w ∧ (if single then Extreme rev w else AllCopies w)

private noncomputable def thin {n} (rev : Bool) (w : W n) : W n := fun i ↦ by
  classical
  exact (Mag w i, decide (Bar w i ∧ First rev w i))

private noncomputable def fill {n} (w : W n) : W n := fun i ↦ by
  classical
  exact (Mag w i, decide (∃ j, Bar w j ∧ Mag w j = Mag w i))

private lemma thin_ok {n rev R} {w : W n} (h : Allowed rev false R w) :
    Allowed rev true R (thin rev w) := by
  classical
  obtain ⟨hb, hu, hc, _⟩ := h
  refine ⟨hb, ?_, ?_, ?_⟩
  · intro i j hi hj; exact hu i j (of_decide_eq_true hi).1 (of_decide_eq_true hj).1
  · intro i j hj hi; exact hc i j hj (of_decide_eq_true hi).1
  · intro i hi; exact (of_decide_eq_true hi).2

private lemma fill_ok {n rev R} {w : W n} (h : Allowed rev true R w) :
    Allowed rev false R (fill w) := by
  classical
  obtain ⟨hb, hu, hc, he⟩ := h
  refine ⟨hb, ?_, ?_, ?_⟩
  · intro i j hi hj
    obtain ⟨a, ha, ea⟩ := of_decide_eq_true hi; obtain ⟨b, hb, eb⟩ := of_decide_eq_true hj
    exact ea.symm.trans ((hu a b ha hb).trans eb)
  · intro i j hij hi hne
    obtain ⟨a, ha, ea⟩ := of_decide_eq_true hi
    have haj : Before rev a j := by
      by_cases h : a = i
      · exact h ▸ hij
      have hn : ¬ Before rev i a := fun hia ↦ he a ha i hia ea.symm
      apply before_trans (j := i) _ hij
      cases rev <;> simp_all [Before] <;> omega
    exact ea ▸ hc a j haj ha (fun h ↦ hne (ea.symm.trans h))
  · intro i j hi hij
    obtain ⟨a, ha, ea⟩ := of_decide_eq_true hi
    exact decide_eq_true ⟨a, ha, ea.trans hij⟩

private lemma fill_thin {n rev R} {w : W n} (h : Allowed rev false R w) :
    fill (thin rev w) = w := by
  classical
  funext i; refine Prod.ext rfl ?_; apply Bool.eq_iff_iff.mpr
  change decide _ = true ↔ Bar w i
  rw [decide_eq_true_eq]; constructor
  · rintro ⟨j, hj, he⟩; exact h.2.2.2 j i (of_decide_eq_true hj).1 he
  · intro hi
    obtain ⟨j, he, hh, _⟩ := first_copy rev w i
    exact ⟨j, decide_eq_true ⟨h.2.2.2 i j hi he.symm, hh⟩, he⟩

private lemma thin_fill {n rev R} {w : W n} (h : Allowed rev true R w) :
    thin rev (fill w) = w := by
  classical
  funext i; refine Prod.ext rfl ?_; apply Bool.eq_iff_iff.mpr
  change decide _ = true ↔ Bar w i
  rw [decide_eq_true_eq]; constructor
  · rintro ⟨hi, he⟩; obtain ⟨j, hj, ej⟩ := of_decide_eq_true hi
    by_cases hji : j = i
    · simpa only [← hji] using hj
    have hn₁ := fun (hh : Before rev j i) ↦ he j hh ej
    have hn₂ := fun (hh : Before rev i j) ↦ h.2.2.2 j hj i hh ej.symm
    cases rev <;> simp_all [Before] <;> omega
  · intro hi; exact ⟨decide_eq_true ⟨i, hi, rfl⟩, h.2.2.2 i hi⟩

private noncomputable def wordsEquiv (n : ℕ) (rev : Bool) (R : ℕ → ℕ → Prop) :
    {w : W n // Allowed rev false R w} ≃ {w : W n // Allowed rev true R w} :=
  { toFun := fun w ↦ ⟨thin rev w.1, thin_ok w.2⟩
    invFun := fun w ↦ ⟨fill w.1, fill_ok w.2⟩
    left_inv := fun w ↦ Subtype.ext (fill_thin w.2)
    right_inv := fun w ↦ Subtype.ext (thin_fill w.2) }

private def pairOK (rev single : Bool) (R : ℕ → ℕ → Prop) (x y : Entry) : Prop :=
  (x.2 = true → y.2 = true → x.1 = y.1) ∧
  (if rev then y.2 = true → y.1 ≠ x.1 → R y.1 x.1
   else x.2 = true → x.1 ≠ y.1 → R x.1 y.1) ∧
  (if single then (if rev then x.2 = true else y.2 = true) → x.1 ≠ y.1
   else x.1 = y.1 → (x.2 = true ↔ y.2 = true))

private lemma allowed_pairs {n} (rev single : Bool) (R : ℕ → ℕ → Prop) (w : W n) :
    Allowed rev single R w ↔ Bounded w ∧ ∀ i j, i < j → pairOK rev single R (w i) (w j) := by
  cases rev <;> cases single <;>
    simp only [Allowed, Extreme, First, Before, Outside, AllCopies, Uniform, pairOK,
      Bool.false_eq_true, ite_false, ite_true, Bar, Mag] <;>
    constructor <;> rintro ⟨hb, h⟩ <;> refine ⟨hb, ?_⟩ <;> grind (splits := 12)

private abbrev tag (x y : Entry) : SignedPattern2 := ⟨compare x.1 y.1, x.2, y.2⟩

private lemma avoided {n} (w : W n) (P : Finset SignedPattern2) :
    (∀ p ∈ P, ¬ SignedInvSeqContains w p) ↔ ∀ i j, i < j → tag (w i) (w j) ∉ P := by
  constructor
  · intro h i j hij hm
    exact h _ hm ((signedInvSeqContains_iff _ _).mpr ⟨i, j, hij, rfl, rfl, rfl⟩)
  · intro h p hp hc
    obtain ⟨i, j, hij, h₁, h₂, h₃⟩ := (signedInvSeqContains_iff _ _).mp hc
    exact h i j hij (by simpa only [tag, h₁, h₂, h₃] using hp)

private lemma count_pair (P Q : Finset SignedPattern2) (rev : Bool) (R : ℕ → ℕ → Prop)
    (hP : ∀ x y, tag x y ∉ P ↔ pairOK rev false R x y)
    (hQ : ∀ x y, tag x y ∉ Q ↔ pairOK rev true R x y) :
    signedInvAvoidCount P = signedInvAvoidCount Q := by
  funext n; rw [signedInvAvoidCount_eq_card, signedInvAvoidCount_eq_card]
  have translate (single : Bool) (F : Finset SignedPattern2)
      (hF : ∀ x y, tag x y ∉ F ↔ pairOK rev single R x y) :
      {w : W n // Bounded w ∧ ∀ p ∈ F, ¬ SignedInvSeqContains w p} ≃
        {w : W n // Allowed rev single R w} := Equiv.subtypeEquivRight fun w ↦ by
    simp only [avoided, allowed_pairs, hF]
  exact Nat.card_congr ((translate false P hP).trans
    ((wordsEquiv n rev R).trans (translate true Q hQ).symm))

-- The first two pairs retain the first bar; the third retains the last bar.
private lemma pair1 :
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, false⟩,
        ⟨.lt, true, false⟩, ⟨.eq, false, true⟩} =
      signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, true⟩,
          ⟨.lt, true, false⟩, ⟨.eq, false, true⟩} := by
  apply count_pair _ _ false GE.ge <;> rintro ⟨a, b⟩ ⟨c, d⟩ <;>
    cases b <;> cases d <;>
    simp [tag, pairOK, SignedPattern2.mk.injEq, compare_lt_iff_lt, compare_gt_iff_gt] <;> omega

private lemma pair2 :
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.gt, true, false⟩, ⟨.lt, true, true⟩,
        ⟨.eq, true, false⟩, ⟨.eq, false, true⟩} =
      signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.gt, true, false⟩, ⟨.lt, true, true⟩,
          ⟨.eq, true, true⟩, ⟨.eq, false, true⟩} := by
  apply count_pair _ _ false LE.le <;> rintro ⟨a, b⟩ ⟨c, d⟩ <;>
    cases b <;> cases d <;>
    simp [tag, pairOK, SignedPattern2.mk.injEq, compare_lt_iff_lt, compare_gt_iff_gt] <;> omega

private lemma pair3 :
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, true⟩,
        ⟨.eq, true, false⟩, ⟨.gt, false, true⟩} =
      signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, false⟩,
          ⟨.eq, false, true⟩, ⟨.gt, false, true⟩} := by
  symm
  apply count_pair _ _ true GE.ge <;> rintro ⟨a, b⟩ ⟨c, d⟩ <;>
    cases b <;> cases d <;>
    simp [tag, pairOK, SignedPattern2.mk.injEq, compare_lt_iff_lt, compare_gt_iff_gt] <;> omega

private abbrev Marked {n} (w : W n) (i : Fin n) := ∃ j, Mag w j = Mag w i ∧ Bar w j
open UnbarredEndpointBijection (AtEnd HasPlain retag retag_plain eq_of_atEnd hasPlain_retag
  retag_bar_has_old_bar)

private abbrev PlainEnds {n} (rev : Bool) (w : W n) := ∀ i, (w i).2 = false → AtEnd rev w i

private lemma only_plain {n rev} {w : W n} (hp : PlainEnds rev w) {i j : Fin n}
    (hi : ¬ Bar w i) (hj : ¬ Bar w j) (he : Mag w i = Mag w j) : i = j :=
  eq_of_atEnd (hp i (Bool.eq_false_iff.mpr hi)) (hp j (Bool.eq_false_iff.mpr hj)) he

-- An injective bounded initial segment must be 0, 1, ... in order.
private lemma plain_prefix {n rev} {w : W n} (hb : Bounded w) (hp : PlainEnds rev w)
    (j : Fin n) (hj : ∀ i ≤ j, ¬ Bar w i) : Mag w j = j.val := by
  by_contra h
  let i : Fin n := ⟨Mag w j, lt_of_le_of_lt (hb j) j.isLt⟩
  have hij : i < j := Nat.lt_of_le_of_ne (hb j) h
  have he := plain_prefix hb hp i (fun k hk ↦ hj k (hk.trans hij.le))
  exact hij.ne (only_plain hp (hj i hij.le) (hj j le_rfl) he)
termination_by j.val

private abbrev Rising {n} (w : W n) := ∀ i j, i < j → Bar w i → Mag w i ≤ Mag w j
private abbrev RisingGroup {n} (w : W n) := ∀ i j, i < j → Marked w i → Mag w i ≤ Mag w j

-- Moving a bar earlier cannot introduce a descent: a smaller later entry would
-- have to end an entirely ordinary prefix, whose magnitudes are the indices.
private lemma group_rises {n rev} {w : W n} (hb : Bounded w) (hu : Uniform w)
    (hr : Rising w) (hp : PlainEnds rev w) : RisingGroup w := by
  rintro i j hij ⟨a, ha, ba⟩
  by_contra! h
  have init (k : Fin n) (hk : k ≤ j) : ¬ Bar w k := by
    intro bk
    have he := (hu k a bk ba).trans ha
    rcases hk.eq_or_lt with rfl | hkj
    · omega
    · have := hr k j hkj bk; omega
  have h₁ := plain_prefix hb hp j init
  have h₂ : Mag w i ≤ i.val := hb i
  omega

private def tagged {n} (rev : Bool) (w : W n) :=
  Bounded w ∧ Uniform w ∧ RisingGroup w ∧ PlainEnds rev w

-- The main endpoint map preserves which magnitudes have a plain copy and cannot
-- introduce a new barred magnitude. The rising condition is specific to this pair.
private lemma place_ok {n v rev} {w : W n} (hw : tagged v w) : tagged rev (retag rev w) := by
  obtain ⟨hb, hu, hr, hp⟩ := hw
  refine ⟨hb, ?_, ?_, fun i hi ↦ ((retag_plain rev w i).mp hi).2⟩
  · intro i j hi hj
    obtain ⟨a, ha, ba⟩ := retag_bar_has_old_bar hp i hi
    obtain ⟨b, hb, bb⟩ := retag_bar_has_old_bar hp j hj
    exact ha.symm.trans ((hu a b ba bb).trans hb)
  · rintro i j hij ⟨a, ha, ba⟩
    obtain ⟨k, hk, bk⟩ := retag_bar_has_old_bar hp a ba
    exact hr i j hij ⟨k, hk.trans ha, bk⟩

private lemma place_back {n v rev} {w : W n} (hp : PlainEnds v w) : retag v (retag rev w) = w := by
  funext i; refine Prod.ext rfl (Bool.eq_iff_iff.mpr ?_)
  rw [← Bool.not_eq_false, ← Bool.not_eq_false, retag_plain, hasPlain_retag, not_iff_not]
  change (HasPlain w (w i).1 ∧ AtEnd v w i) ↔ (w i).2 = false
  constructor
  · rintro ⟨⟨j, hj, plain⟩, hi⟩
    rw [← eq_of_atEnd (hp j plain) hi hj]; exact plain
  · exact fun hi ↦ ⟨⟨i, rfl, hi⟩, hp i hi⟩

private noncomputable def placeEquiv (n : ℕ) :
    {w : W n // tagged false w} ≃ {w : W n // tagged true w} where
  toFun w := ⟨retag true w.val, place_ok w.property⟩
  invFun w := ⟨retag false w.val, place_ok w.property⟩
  left_inv w := Subtype.ext (place_back w.property.2.2.2)
  right_inv w := Subtype.ext (place_back w.property.2.2.2)

private def lastPair (rev : Bool) (x y : Entry) :=
  (x.2 = true → y.2 = true → x.1 = y.1) ∧ (x.2 = true → x.1 ≤ y.1) ∧
  (x.1 = y.1 → (if rev then x.2 else y.2) = true)

private lemma tagged_pairs {n} (rev : Bool) (w : W n) :
    tagged rev w ↔ Bounded w ∧ ∀ i j, i < j → lastPair rev (w i) (w j) := by
  have weak : (Uniform w ∧ Rising w ∧ PlainEnds rev w) ↔
      ∀ i j, i < j → lastPair rev (w i) (w j) := by
    cases rev <;> simp only [PlainEnds, AtEnd, Rising, Uniform, lastPair, Bar, Mag,
      Bool.false_eq_true, ite_false, ite_true] <;> grind
  rw [← weak]; constructor
  · rintro ⟨hb, hu, hr, hp⟩; exact ⟨hb, hu, fun i j hij h ↦ hr i j hij ⟨i, rfl, h⟩, hp⟩
  · rintro ⟨hb, hu, hr, hp⟩; exact ⟨hb, hu, group_rises hb hu hr hp, hp⟩

private lemma pair4 :
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.gt, true, false⟩, ⟨.lt, true, true⟩,
        ⟨.eq, true, false⟩, ⟨.eq, false, false⟩} =
      signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.gt, true, false⟩, ⟨.lt, true, true⟩,
          ⟨.eq, false, true⟩, ⟨.eq, false, false⟩} := by
  funext n; rw [signedInvAvoidCount_eq_card, signedInvAvoidCount_eq_card]
  have conv (rev : Bool) (F : Finset SignedPattern2)
      (h : ∀ x y, tag x y ∉ F ↔ lastPair rev x y) :
      {w : W n // Bounded w ∧ ∀ p ∈ F, ¬ SignedInvSeqContains w p} ≃
        {w : W n // tagged rev w} := Equiv.subtypeEquivRight fun w ↦ by
    simp only [avoided, tagged_pairs, h]
  apply Nat.card_congr ((conv false _ ?_).trans ((placeEquiv n).trans (conv true _ ?_).symm)) <;>
    rintro ⟨a, b⟩ ⟨c, d⟩ <;> cases b <;> cases d <;>
    simp [tag, lastPair, SignedPattern2.mk.injEq, compare_lt_iff_lt, compare_gt_iff_gt] <;> omega

end BarEndpoints

/-- **Mansour–Safadi Theorem 12: four Wilf-equivalences of five-pattern sets.** Length-2 signed
patterns are written as in the paper, a bar marking a barred letter, and $B \sim C$ means that
for every $n \ge 0$ the number $|\bar I_n(B)|$ of signed inversion sequences of length $n$
avoiding every pattern of $B$ equals $|\bar I_n(C)|$. Then
$\{\bar1\bar0, \bar0\bar1, \bar00, \bar01, 0\bar0\} \sim
\{\bar1\bar0, \bar0\bar1, \bar0\bar0, \bar01, 0\bar0\}$,
$\{\bar1\bar0, \bar10, \bar0\bar1, \bar00, 0\bar0\} \sim
\{\bar1\bar0, \bar10, \bar0\bar1, \bar0\bar0, 0\bar0\}$,
$\{\bar1\bar0, \bar0\bar1, \bar0\bar0, \bar00, 1\bar0\} \sim
\{\bar1\bar0, \bar0\bar1, \bar00, 0\bar0, 1\bar0\}$ and
$\{\bar1\bar0, \bar10, \bar0\bar1, \bar00, 00\} \sim
\{\bar1\bar0, \bar10, \bar0\bar1, 0\bar0, 00\}$.

The paper prints a third set in the first equivalence,
$\{\bar1\bar0, \bar0\bar1, \bar01, 0\bar0, 1\bar0\}$; it is left out here because it has
$|\bar I_2| = 5$, against $4$ for the first two sets.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 12 (`integers-2026-A74-thm-12`). -/
public theorem signedInvSeq_wilf_b1b0_b0b1_b00_b01_0b0 :
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, false⟩,
        ⟨.lt, true, false⟩, ⟨.eq, false, true⟩} =
      signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, true⟩,
          ⟨.lt, true, false⟩, ⟨.eq, false, true⟩} ∧
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.gt, true, false⟩, ⟨.lt, true, true⟩,
        ⟨.eq, true, false⟩, ⟨.eq, false, true⟩} =
      signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.gt, true, false⟩, ⟨.lt, true, true⟩,
          ⟨.eq, true, true⟩, ⟨.eq, false, true⟩} ∧
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, true⟩,
        ⟨.eq, true, false⟩, ⟨.gt, false, true⟩} =
      signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, false⟩,
          ⟨.eq, false, true⟩, ⟨.gt, false, true⟩} ∧
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.gt, true, false⟩, ⟨.lt, true, true⟩,
        ⟨.eq, true, false⟩, ⟨.eq, false, false⟩} =
      signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.gt, true, false⟩, ⟨.lt, true, true⟩,
          ⟨.eq, false, true⟩, ⟨.eq, false, false⟩} :=
  ⟨BarEndpoints.pair1, BarEndpoints.pair2, BarEndpoints.pair3, BarEndpoints.pair4⟩

end MetaMathlibExt
