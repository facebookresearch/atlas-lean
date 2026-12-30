/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.SumFreeFinset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import MathlibExt.Combinatorics.GreenProblem1LargeSumFree.DissociatedSets
import MathlibExt.Combinatorics.GreenProblem1LargeSumFree.PrimeProduct
import MathlibExt.Combinatorics.GreenProblem1LargeSumFree.SievedMiddleThird
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.Bertrand

/-!
# Green Problem 1: large sum-free subsets

The theorem `conjecture_holds` proves `conjecture`, which answers Green's Problem 1 affirmatively.

## Implementation notes

The definition, the theorem and the deprecated alias keep the full names that they had in the module
of wanted statements, so their namespace still reads `GreenProblem1LargeSumFreeWanted`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.GreenProblem1LargeSumFreeWanted

open MetaMathlibExt (IsSumFree)
open MathlibExt.Combinatorics.LargeSumFreeSubsets

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`GREEN-001`), CC BY 4.0. -/

/-- **Green's Problem 1 on large sum-free subsets.** The statement that there is a function
$\omega$ from the natural numbers to the real numbers with $\omega(n) \to \infty$ as
$n \to \infty$ such that every finite set $A$ of positive integers contains a sum-free subset
$B \subseteq A$ with $|B| \ge |A|/3 + \omega(|A|)$.

Source: Ben Green, Problem 1 [GREEN-001]. -/
def conjecture : Prop :=
  ∃ ω : ℕ → ℝ, Filter.Tendsto ω Filter.atTop Filter.atTop ∧
    ∀ (A : Finset ℕ), (∀ a ∈ A, 0 < a) →
      ∃ B : Finset ℕ, B ⊆ A ∧ IsSumFree B ∧
        (A.card : ℝ) / 3 + ω (A.card) ≤ (B.card : ℝ)

open Real Finset MeasureTheory AddCircle

attribute [local instance] factTwoPiPos

/-! ### Sets with large sum-free subsets -/

/-- The finite set `A` has a sum-free subset `B` with `|A| + k ≤ 3 * |B|`. -/
private def HasLargeSumFree (A : Finset ℕ) (k : ℕ) : Prop :=
  ∃ B : Finset ℕ, B ⊆ A ∧ IsSumFree B ∧ A.card + k ≤ 3 * B.card

/-- If `HasLargeSumFree A k` is false, then `3 * |B| < |A| + k` for every sum-free subset `B` of
`A`. -/
private lemma lt_of_not_hasLargeSumFree {A : Finset ℕ} {k : ℕ} (h : ¬ HasLargeSumFree A k) :
    ∀ B ⊆ A, IsSumFree B → 3 * B.card < A.card + k :=
  fun B hB hf => not_le.mp fun hc => h ⟨B, hB, hf, hc⟩

/-- The set `signedSet a` is closed under negation. -/
private lemma neg_mem_signedSet {a : Finset ℕ} {n : ℤ} (hn : n ∈ signedSet a) :
    -n ∈ signedSet a := by
  simp only [signedSet, mem_union, mem_image] at hn ⊢
  rcases hn with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact .inr ⟨i, hi, rfl⟩
  · exact .inl ⟨i, hi, (neg_neg _).symm⟩

/-- Let the function `|z i|` be injective on `a`, and let `z i + z j = z (i + j)` whenever `i`, `j`
and `i + j` are in `a`. If the set of the numbers `|z i|` for `i` in `a` satisfies
`HasLargeSumFree _ k`, then so does `a`. -/
private lemma HasLargeSumFree.of_image (a : Finset ℕ) (z : ℕ → ℤ) (k : ℕ)
    (hinj : Set.InjOn (fun i => (z i).natAbs) a)
    (hadd : ∀ i ∈ a, ∀ j ∈ a, i + j ∈ a → z i + z j = z (i + j))
    (hh : HasLargeSumFree (a.image fun i => (z i).natAbs) k) : HasLargeSumFree a k := by
  obtain ⟨B, hB, hf, hc⟩ := hh
  let C := a.filter (fun i => (z i).natAbs ∈ B)
  have he : C.image (fun i => (z i).natAbs) = B := by
    ext j; constructor
    · intro h; obtain ⟨i, hi, rfl⟩ := mem_image.mp h; exact (mem_filter.mp hi).2
    · intro h; obtain ⟨i, hi, rfl⟩ := mem_image.mp (hB h)
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, h⟩, rfl⟩
  refine ⟨C, filter_subset _ _, ?_, ?_⟩
  · intro i hi j hj hs
    obtain ⟨hia, hib⟩ := mem_filter.mp hi
    obtain ⟨hja, hjb⟩ := mem_filter.mp hj
    obtain ⟨hsa, hsb⟩ := mem_filter.mp hs
    have heq := hadd i hia j hja hsa
    have ht : (z i).natAbs + (z j).natAbs = (z (i + j)).natAbs ∨
        (z i).natAbs + (z (i + j)).natAbs = (z j).natAbs ∨
        (z j).natAbs + (z (i + j)).natAbs = (z i).natAbs := by omega
    rcases ht with h | h | h
    · exact hf _ hib _ hjb (h.symm ▸ hsb)
    · exact hf _ hib _ hsb (h.symm ▸ hjb)
    · exact hf _ hjb _ hsb (h.symm ▸ hib)
  · rw [card_image_of_injOn hinj] at hc
    have hle : B.card ≤ C.card := he ▸ card_image_le
    omega

/-! ### A model of small diameter -/

/-- Some set `a` of `n` positive integers, all at most `M`, does not satisfy `HasLargeSumFree a k`.
-/
private def ExistsWithout (k n M : ℕ) : Prop := ∃ a : Finset ℕ, (∀ i ∈ a, 0 < i) ∧
  a.card = n ∧ (∀ i ∈ a, i ≤ M) ∧ ¬ HasLargeSumFree a k

/-- Let `a` be a nonempty finite set of positive integers that does not satisfy
`HasLargeSumFree a k`. Then there are a set `b` of `|a|` positive integers that does not satisfy
`HasLargeSumFree b k` and a dissociated subset `B` of `signedSet b` such that any two elements of
`signedSet b` differ by at most `(32 * |a|) ^ |B|`. -/
private lemma exists_small_model (a : Finset ℕ) (ha : ∀ i ∈ a, 0 < i) (hn : 0 < a.card)
    {k : ℕ} (hh : ¬ HasLargeSumFree a k) :
    ∃ (b : Finset ℕ) (B : Finset ℤ), (∀ i ∈ b, 0 < i) ∧ b.card = a.card ∧ ¬ HasLargeSumFree b k ∧
      B ⊆ signedSet b ∧ AddDissociated (B : Set ℤ) ∧
      ∀ i ∈ signedSet b, ∀ j ∈ signedSet b, (j - i).natAbs ≤ (32 * a.card) ^ B.card := by
  classical
  have hex : ∃ M, ExistsWithout k a.card M :=
    ⟨a.sup id, a, ha, rfl, fun _ h => le_sup (f := id) h, hh⟩
  let M := Nat.find hex
  obtain ⟨b, hb, he, hM, hk⟩ := (show ExistsWithout k a.card M from Nat.find_spec hex)
  have hb0 : 0 < b.card := he.symm ▸ hn
  have hbc : (b.image (Nat.cast : ℕ → ℤ)).card = b.card :=
    card_image_of_injective _ Nat.cast_injective
  obtain ⟨B, hB, hi, hshort⟩ := exists_addDissociated_short_multiple
    (card_pos.mp (hbc.symm ▸ hb0) : (b.image (Nat.cast : ℕ → ℤ)).Nonempty)
  refine ⟨b, B, hb, he, hk, hB.trans subset_union_left, hi, ?_⟩
  suffices hbnd : 2 * M ≤ (32 * a.card) ^ B.card by
    have ha' (j : ℤ) (h : j ∈ signedSet b) : j.natAbs ≤ M := by
      rcases mem_union.mp h with h | h <;> obtain ⟨i, h', rfl⟩ := mem_image.mp h <;>
        simpa using hM i h'
    intro i hii j hjj
    have := ha' i hii; have := ha' j hjj; omega
  by_contra! hlarge
  have hm : 0 < M := by omega
  obtain ⟨q, hq, hq1, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * M) (by omega)
  have : Fact q.Prime := ⟨hq⟩
  rw [← he, ← hbc] at hlarge
  obtain ⟨m, y, hm0, hy⟩ := hshort q (by omega)
  let z (i : ℕ) : ℤ := y i
  have hz (i : ℕ) (hi : i ∈ b) : (z i : ZMod q) = m * i ∧ 16 * (z i).natAbs ≤ q := by
    simpa only [Int.cast_natCast] using hy i (mem_image_of_mem _ hi)
  have hne (i : ℕ) (hl : 0 < i) (ht : i < q) : (i : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun h => ht.not_ge (Nat.le_of_dvd hl h)
  have hj : Set.InjOn (fun i => (z i).natAbs) b := by
    intro i hii j hjj hij
    have h1 := hb i hii; have h2 := hb j hjj; have h3 := hM i hii; have h4 := hM j hjj
    rcases Int.natAbs_eq_natAbs_iff.mp hij with h | h
    · have h' := congrArg (fun x : ℤ => (x : ZMod q)) h
      rw [(hz i hii).1, (hz j hjj).1] at h'
      have hv := congrArg ZMod.val (mul_left_cancel₀ hm0 h')
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (show i < q by omega),
        Nat.mod_eq_of_lt (show j < q by omega)] using hv
    · have h' : m * ((i + j : ℕ) : ZMod q) = 0 := by
        rw [Nat.cast_add, mul_add, ← (hz i hii).1, ← (hz j hjj).1, h, Int.cast_neg, neg_add_cancel]
      exact (mul_ne_zero hm0 (hne (i + j) (by omega) (by omega)) h').elim
  have hadd (i : ℕ) (hii : i ∈ b) (j : ℕ) (hjj : j ∈ b) (hs : i + j ∈ b) :
      z i + z j = z (i + j) := by
    have h0 : ((z i + z j - z (i + j) : ℤ) : ZMod q) = 0 := by
      rw [Int.cast_sub, Int.cast_add, (hz i hii).1, (hz j hjj).1, (hz _ hs).1, Nat.cast_add]; ring
    have hd : q ∣ (z i + z j - z (i + j)).natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
    by_contra hbad
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hbad)) hd
    have := (hz i hii).2; have := (hz j hjj).2; have := (hz (i + j) hs).2; omega
  have hf : ExistsWithout k a.card (M - 1) := by
    refine ⟨b.image (fun i => (z i).natAbs), ?_, (card_image_of_injOn hj).trans he, ?_,
      fun h => hk (HasLargeSumFree.of_image b z k hj hadd h)⟩
    · intro v hv; obtain ⟨i, hii, rfl⟩ := mem_image.mp hv
      apply Int.natAbs_pos.mpr; intro h
      have h1 := (hz i hii).1
      rw [h, Int.cast_zero] at h1
      exact mul_ne_zero hm0 (hne i (hb i hii) (by have := hM i hii; omega)) h1.symm
    · intro v hv; obtain ⟨i, hii, rfl⟩ := mem_image.mp hv
      have := (hz i hii).2; omega
  exact Nat.find_min hex (show M - 1 < M by omega) hf

/-! ### Bounds at a given scale -/

/-- If `b ≥ 1` and `2 ^ (10 * b ^ 2) ≤ n`, then some `m ≥ b` satisfies
`64 ^ (m ^ 2) * (2 * (m ^ 2) ^ 4) ≤ 2 * n` and `n ≤ 2 ^ (40 * m ^ 2)`. -/
private lemma exists_scale {b n : ℕ} (hb : 1 ≤ b) (hn : 2 ^ (10 * b ^ 2) ≤ n) :
    ∃ m : ℕ, b ≤ m ∧ 64 ^ (m ^ 2) * (2 * (m ^ 2) ^ 4) ≤ 2 * n ∧ n ≤ 2 ^ (40 * m ^ 2) := by
  let Q (i : ℕ) := 2 ^ (10 * i ^ 2) ≤ n
  let m := Nat.findGreatest Q n
  have aux (i : ℕ) (h : Q i) : i ≤ n := by
    have ht : i ≤ 10 * i ^ 2 := by nlinarith
    exact (ht.trans Nat.lt_two_pow_self.le).trans h
  have hm : b ≤ m := Nat.le_findGreatest (P := Q) (aux b hn) hn
  have hl : 2 ^ (10 * m ^ 2) ≤ n := Nat.findGreatest_spec (P := Q) (aux b hn) hn
  have hu : ¬ Q (m + 1) := fun h =>
    Nat.not_succ_le_self m (Nat.le_findGreatest (P := Q) (aux _ h) h)
  refine ⟨m, hm, ?_, ?_⟩
  · calc
      _ ≤ 64 ^ (m ^ 2) * (2 * (2 ^ (m ^ 2)) ^ 4) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
      _ = 2 * 2 ^ (10 * m ^ 2) := by
        rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_mul, ← pow_mul,
          show 10 * m ^ 2 = 6 * m ^ 2 + m ^ 2 * 4 by ring, pow_add]; ring
      _ ≤ _ := by gcongr
  · refine (le_of_not_ge hu).trans (Nat.pow_le_pow_right (by decide) ?_)
    nlinarith [show 1 ≤ m by omega]

/-- If `m ≥ 1` and `n ≤ 2 ^ (40 * m ^ 2)`, then the product of `1 + 1 / p` over the primes `p` up to
`8 * n ^ 2` is at most `2000 * m ^ 2`. -/
private lemma prod_primesLE_le {m n : ℕ} (hm : 1 ≤ m) (hn : n ≤ 2 ^ (40 * m ^ 2)) :
    ∏ p ∈ Nat.primesLE (8 * n ^ 2), (1 + (p : ℝ)⁻¹) ≤ 2000 * (m : ℝ) ^ 2 := by
  have hcard : (Nat.primesLE (8 * n ^ 2)).card ≤ 8 * n ^ 2 := by
    rw [Nat.primesLE_eq_filter_Ioc_zero]
    exact (card_filter_le _ _).trans (by simp)
  have h1 : 1 ≤ (m : ℝ) ^ 2 := by exact_mod_cast (show 1 ≤ m ^ 2 by nlinarith)
  have hN : 8 * n ^ 2 ≤ 2 ^ (83 * m ^ 2) := by
    calc
      _ ≤ 8 * (2 ^ (40 * m ^ 2)) ^ 2 := by gcongr
      _ = 2 ^ (3 + 40 * m ^ 2 * 2) := by rw [pow_add, ← pow_mul]; norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)
  have hlog := log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  have h2 : 2 ≤ 2 ^ (83 * m ^ 2) := le_self_pow₀ (by decide) (by positivity)
  have hh := prod_one_add_inv_le _ (fun _ h => Nat.prime_of_mem_primesLE h) _ (hcard.trans hN) h2
  rw [Nat.cast_pow, log_pow] at hh
  push_cast at hh
  nlinarith [mul_le_mul_of_nonneg_left hlog (sq_nonneg (m : ℝ))]

/-- Let `a` be a nonempty finite set of positive integers that does not satisfy
`HasLargeSumFree a k`, and let `m ≥ 2 * 10 ^ 9`, `|a| ≤ 2 ^ (40 * m ^ 2)` and `4 * k ≤ m`. Then
every dissociated subset of `signedSet a` has at most `m ^ 9` elements. -/
private lemma card_le_pow_nine {a : Finset ℕ} {B : Finset ℤ} (ha : ∀ b ∈ a, 0 < b) (hn : 0 < a.card)
    {k : ℕ} (hh : ¬ HasLargeSumFree a k) (hs : B ⊆ signedSet a) (hi : AddDissociated (B : Set ℤ))
    {m : ℕ} (hm : 2000000000 ≤ m) (hu : a.card ≤ 2 ^ (40 * m ^ 2))
    (hc : 4 * (k : ℝ) ≤ m) : B.card ≤ m ^ 9 := by
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hm2 := one_le_pow₀ hm1 (n := 2)
  have hm3 := one_le_pow₀ hm1 (n := 3)
  have hmass : (∫ x, ‖expSum (signedSet a) x‖ ∂haarAddCircle) ≤ 2001 * (m : ℝ) ^ 3 := by
    refine (integral_norm_expSum_signedSet_le ha (card_pos.mp hn)
      (lt_of_not_hasLargeSumFree hh)).trans ?_
    have h3 := mul_le_mul (prod_primesLE_le (by omega : 1 ≤ m) hu) hc (by positivity)
      (by positivity)
    linarith
  have hsn : (signedSet a).Nonempty := card_pos.mp (by rw [card_signedSet ha]; omega)
  have h := card_le_of_addDissociated (fun _ => neg_mem_signedSet) hsn hs hi
    (by linarith : 1 ≤ 2001 * (m : ℝ) ^ 3) hmass
  rw [card_signedSet ha, Nat.cast_mul, Nat.cast_ofNat] at h
  have hlog : log (2 * (a.card : ℝ)) + 2 ≤ 43 * (m : ℝ) ^ 2 := by
    have hn' : 0 < (a.card : ℝ) := by positivity
    have hle : (a.card : ℝ) ≤ (2 : ℝ) ^ (40 * m ^ 2) := by exact_mod_cast hu
    have hh' := log_le_log hn' hle
    rw [log_pow] at hh'; push_cast at hh'
    rw [log_mul (by norm_num) hn'.ne']
    have h2 := log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (m : ℝ))]
  have hbig : (2000000000 : ℝ) ≤ m := by exact_mod_cast hm
  suffices (B.card : ℝ) ≤ (m : ℝ) ^ 9 by exact_mod_cast this
  calc
    _ ≤ 8 * (2001 * (m : ℝ) ^ 3) ^ 2 * (43 * (m : ℝ) ^ 2) :=
      h.trans (mul_le_mul_of_nonneg_left hlog (by positivity))
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hbig (show 0 ≤ (m : ℝ) ^ 8 by positivity),
      show 0 ≤ (m : ℝ) ^ 8 by positivity]

/-- No nonempty finite set `a` of positive integers, dissociated subset `B` of `signedSet a` and
natural numbers `k` and `m ≥ 2 * 10 ^ 9` satisfy all of the following: `HasLargeSumFree a k` is
false, `|a| ≤ 2 ^ (40 * m ^ 2)`, `64 ^ (m ^ 2) * (2 * (m ^ 2) ^ 4) ≤ 2 * |a|`, any two elements of
`signedSet a` differ by at most `(32 * |a|) ^ |B|`, and `20000 * (1 + 4 * k) < m`. -/
private lemma false_of_scale {a : Finset ℕ} {B : Finset ℤ} (ha : ∀ b ∈ a, 0 < b) (hn : 0 < a.card)
    {k : ℕ} (hh : ¬ HasLargeSumFree a k) (hs : B ⊆ signedSet a) (hi : AddDissociated (B : Set ℤ))
    {m : ℕ} (hm : 2000000000 ≤ m) (hu : a.card ≤ 2 ^ (40 * m ^ 2))
    (hl : 64 ^ (m ^ 2) * (2 * (m ^ 2) ^ 4) ≤ 2 * a.card)
    (hd : ∀ i ∈ signedSet a, ∀ j ∈ signedSet a, (j - i).natAbs ≤ (32 * a.card) ^ B.card)
    (hc : 20000 * (1 + 4 * (k : ℝ)) < m) : False := by
  let C : ℝ := 4 * (k : ℝ)
  change 20000 * (1 + C) < (m : ℝ) at hc
  have hC : 0 ≤ C := by unfold C; positivity
  have hm0 : 0 < m := by omega
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hB := card_le_pow_nine ha hn hh hs hi hm hu (by change C ≤ (m : ℝ); linarith)
  let D := 45 * m ^ 2 * B.card
  have hD : D ≤ m ^ 12 := by
    calc D ≤ m * m ^ 2 * m ^ 9 := by unfold D; gcongr; omega
         _ = _ := by ring
  have hd' : ∀ i ∈ signedSet a, ∀ j ∈ signedSet a, (j - i).natAbs ≤ 2 ^ D := by
    intro i hii j hjj
    refine (hd i hii j hjj).trans ?_
    unfold D; rw [pow_mul (2 : ℕ) (45 * m ^ 2) B.card]
    apply Nat.pow_le_pow_left
    calc 32 * a.card ≤ 32 * 2 ^ (40 * m ^ 2) := Nat.mul_le_mul_left _ hu
         _ = 2 ^ (5 + 40 * m ^ 2) := by rw [pow_add]; rfl
         _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)
  have hR : 2 * ((m : ℝ) ^ 4) ^ 2 ≤ ((2 * (m ^ 2) ^ 4 : ℕ) : ℝ) := by
    push_cast; exact le_of_eq (by ring)
  obtain ⟨T, ht, hT, hbound⟩ := exists_subset_primesLE_div_five_le ha (card_pos.mp hn)
    (lt_of_not_hasLargeSumFree hh) D hd' (by positivity : 0 < (m : ℝ) ^ 4) _ hR (m ^ 2) hl
  have hts : T.card ≤ m ^ 23 := by
    suffices (T.card : ℝ) ≤ (m : ℝ) ^ 23 by exact_mod_cast this
    push_cast at hT
    calc _ ≤ (m : ℝ) ^ 2 * (2 * ((m : ℝ) ^ 4) ^ 2 * D) := hT
         _ ≤ (m : ℝ) ^ 2 * ((m : ℝ) * ((m : ℝ) ^ 4) ^ 2 * (m : ℝ) ^ 12) := by
           have h2 : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
           have h3 : (D : ℝ) ≤ (m : ℝ) ^ 12 := by exact_mod_cast hD
           gcongr
         _ = _ := by ring
  have h2 : 2 ≤ m ^ 23 := le_trans (by omega : 2 ≤ m) (le_self_pow₀ (by omega) (by decide))
  have htc := prod_one_add_inv_le T (fun p h => Nat.prime_of_mem_primesLE (ht h)) _ hts h2
  rw [Nat.cast_pow, log_pow] at htc
  push_cast at htc
  set cT := ∏ p ∈ T, (1 + (p : ℝ)⁻¹)
  set cP := ∏ p ∈ Nat.primesLE (8 * a.card ^ 2), (1 + (p : ℝ)⁻¹)
  have htc' : cT ≤ 2 + 368 * (m : ℝ) := by
    linarith [log_le_sub_one_of_pos (show 0 < (m : ℝ) by positivity)]
  have hpc := prod_primesLE_le (by omega : 1 ≤ m) hu
  have he : cP * ((m : ℝ) ^ 2 / (m : ℝ) ^ 4) ≤ 2000 := by
    refine (mul_le_mul_of_nonneg_right hpc (by positivity)).trans_eq ?_
    field_simp
  push_cast at hbound
  change (m : ℝ) ^ 2 / 5 ≤ 1 + (cT + cP * ((m : ℝ) ^ 2 / (m : ℝ) ^ 4)) * C at hbound
  have hlt : cT + cP * ((m : ℝ) ^ 2 / (m : ℝ) ^ 4) ≤ 3000 * (m : ℝ) := by linarith
  linarith only [hbound, mul_le_mul_of_nonneg_right hlt hC,
    mul_lt_mul_of_pos_right hc (show 0 < (m : ℝ) by positivity), hm1,
    mul_nonneg (zero_le_one.trans hm1) hC]

/-! ### Large sets -/

/-- For every `k` there is a number `N` such that every finite set `A` of at least `N` positive
integers satisfies `HasLargeSumFree A k`. -/
private lemma exists_threshold (k : ℕ) : ∃ N : ℕ, ∀ A : Finset ℕ, (∀ a ∈ A, 0 < a) →
    N ≤ A.card → HasLargeSumFree A k := by
  let d := 20000 * (1 + 4 * k) + 1
  let b := max d 2000000000
  refine ⟨2 ^ (10 * b ^ 2), fun A hA hn => ?_⟩
  by_contra hh
  have hn' : 0 < A.card := lt_of_lt_of_le (by positivity) hn
  obtain ⟨m, hm, hl, hu⟩ := exists_scale (by unfold b; omega : 1 ≤ b) hn
  obtain ⟨a, B, ha, he, hk, hs, hi, hdia⟩ := exists_small_model A hA hn' hh
  have hm' : 2000000000 ≤ m := (le_max_right _ _).trans hm
  have hdm : 20000 * (1 + 4 * (k : ℝ)) < m := by
    exact_mod_cast (show 20000 * (1 + 4 * k) < m from (le_max_left _ _).trans hm)
  rw [← he] at hn' hu hl hdia
  exact false_of_scale ha hn' hk hs hi hm' hu hl hdia hdm

/-- If for every `k` there is a number `N` such that every finite set `A` of at least `N` positive
integers satisfies `HasLargeSumFree A k`, then `conjecture` is true. -/
private lemma conjecture_of_thresholds (h : ∀ k : ℕ, ∃ N : ℕ, ∀ A : Finset ℕ, (∀ a ∈ A, 0 < a) →
    N ≤ A.card → HasLargeSumFree A k) : conjecture := by
  choose N hN using h
  let t (n : ℕ) := Nat.findGreatest (fun k => N k ≤ n) n
  let w (n : ℕ) : ℝ := if N 0 ≤ n then (t n : ℝ) / 3 else -(n : ℝ) / 3
  refine ⟨w, Filter.tendsto_atTop.2 (fun b => ?_), fun A hA => ?_⟩
  · obtain ⟨k, hk⟩ := exists_nat_gt (3 * b)
    apply Filter.eventually_atTop.2
    refine ⟨max (N 0) (max (N k) k), fun n hn => ?_⟩
    have ht : k ≤ t n := Nat.le_findGreatest (P := fun i => N i ≤ n) (by omega) (by omega)
    rw [show w n = (t n : ℝ) / 3 from ite_eq_left (by omega)]
    linarith [show (k : ℝ) ≤ (t n : ℝ) by exact_mod_cast ht]
  · by_cases hn : N 0 ≤ A.card
    · have ht : N (t A.card) ≤ A.card :=
        Nat.findGreatest_spec (P := fun i => N i ≤ A.card) (Nat.zero_le _) hn
      obtain ⟨B, hB, hf, hc⟩ := hN _ A hA ht
      refine ⟨B, hB, hf, ?_⟩
      rw [show w A.card = (t A.card : ℝ) / 3 from ite_eq_left hn]
      linarith [show (A.card : ℝ) + (t A.card : ℝ) ≤ 3 * (B.card : ℝ) by exact_mod_cast hc]
    · refine ⟨∅, empty_subset _, fun x hx => by simp at hx, ?_⟩
      simp [w, hn, neg_div]

/--
**Bedert's theorem on large sum-free subsets.** There is a function $\omega$ from the natural
numbers to the real numbers with $\omega(n) \to \infty$ as $n \to \infty$ such that every finite
set $A$ of positive integers contains a subset $B \subseteq A$ with $x + y \notin B$ for all
$x, y \in B$ (a sum-free subset) and $|B| \ge |A|/3 + \omega(|A|)$.

Bedert proves more: every $n$-element set of integers contains a sum-free subset of size at least
$n/3 + c \log \log n$ for an absolute constant $c > 0$. This answers Green's Problem 1.

Source: Benjamin Bedert, Large sum-free subsets of sets of integers via L¹-estimates for
trigonometric series, arXiv:2502.08624v1, https://arxiv.org/abs/2502.08624v1. Moved from
`OpenConjectures/Combinatorics/GreenProblem1LargeSumFree`.
-/
theorem conjecture_holds : conjecture := by
  exact conjecture_of_thresholds exists_threshold

-- Keep this alias after the statements: inside this namespace it would take precedence over the
-- `open` above.
/-- Deprecated alias of `MetaMathlibExt.IsSumFree`, where the definition moved: the same predicate
by definition. -/
@[deprecated MetaMathlibExt.IsSumFree (since := "2026-12-01")]
alias IsSumFree := MetaMathlibExt.IsSumFree

end MathlibExt.Combinatorics.GreenProblem1LargeSumFreeWanted
