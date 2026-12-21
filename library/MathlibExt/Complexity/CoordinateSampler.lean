/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic

/-!
# Why sampling coordinates need not extract randomness

Fix all but $k$ input positions to zero and make the remaining positions fair independent bits.
Even with uniformly distributed query indices, scanning $r$ positions only sees $rk/N$ free
positions on average. Count the output atom at the all-zero string to turn this into an explicit
test distinguishing the output from uniform, without giving the test access to the seed.

This is the counterexample of the source preceding the encoded construction, not the extractor
theorem.

## References

* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach*
  (8 January 2007 draft, §16.6.5, p. 308)][arora2007complexity]
-/

public section

namespace ComplexityTheory.CoordinateSampler

open Finset

variable {I S : Type*} [DecidableEq I]

/-- **A source supported on a fixed set of free coordinates.**
A word on the positions in $A$ specifies their bits independently; every other bit of the full
word is false. Uniform labels therefore specify a uniform distribution on exactly $2^{|A|}$
full words, with no collisions in the encoding.

This is the cited text's source, with entropy localized on $k$ positions and all other bits fixed
to zero.

Source: [S. Arora and B. Barak, *Computational Complexity: A Modern Approach*
(8 January 2007 draft, §16.6.5, p. 308)][arora2007complexity]. -/
@[expose] def embed (A : Finset I) (bits : A → Bool) (i : I) : Bool :=
  if h : i ∈ A then bits ⟨i, h⟩ else false

/-- **The support size of the localized source.**
Two different free-bit assignments give different full words. Hence even under a small set of
free positions the source has exactly one seed for each supported word, including the single
all-zero word when that set is empty.

This verifies the bit-fixing source hypothesis by counting its support.

Source: [S. Arora and B. Barak, *Computational Complexity: A Modern Approach*
(8 January 2007 draft, §16.6.5, p. 308)][arora2007complexity]. -/
theorem support_size [Fintype I] (A : Finset I) :
    Function.Injective (embed A) ∧ (univ.image (embed A)).card = 2 ^ A.card := by
  have hi : Function.Injective (embed A) := by
    intro a b h; funext i; simpa [embed, i.property] using congrFun h i.val
  exact ⟨hi, by simp [card_image_of_injective _ hi]⟩

/-- **Coordinate reads that hit a free position.**
For seed $s$, count each read whose index lies in the free set $A$. Repeated reads of the same
free position count repeatedly; the number of independent source bits revealed is at most this
count. The indices may be correlated with one another, but do not depend on the source word.

This is the count used to analyze the source's direct coordinate sampler.

Source: [S. Arora and B. Barak, *Computational Complexity: A Modern Approach*
(8 January 2007 draft, §16.6.5, p. 308)][arora2007complexity]. -/
@[expose] def hits {r : ℕ} (A : Finset I) (read : S → Fin r → I) (s : S) : ℕ :=
  (univ.filter (fun j ↦ read s j ∈ A)).card

/-- **Uniform query marginals see only a small expected number of free bits.**
Let $N$ positions be sampled with a finite uniform seed. If each of the $r$ read indices is
marginally uniform over the positions, the sum of hit counts times $N$ is exactly the number
of seeds times $r|A|$. Thus for nonempty populations the expected count is $r|A|/N$. Taking
$r=|A|=k$ gives $k^2/N$, strictly below one when $k^2<N$. No independence between reads is needed.

The text uses pairwise-independent uniform indices; the expectation only uses their marginal laws.

Source: [S. Arora and B. Barak, *Computational Complexity: A Modern Approach*
(8 January 2007 draft, §16.6.5, p. 308)][arora2007complexity]. -/
theorem hit_total [Fintype I] [Fintype S] {r : ℕ} (A : Finset I) (read : S → Fin r → I)
    (uniform : ∀ j i, Fintype.card I * (univ.filter (fun s ↦ read s j = i)).card =
      Fintype.card S) :
    Fintype.card I * (∑ s, hits A read s) = Fintype.card S * (r * A.card) := by
  have one (j : Fin r) : Fintype.card I * (univ.filter (fun s ↦ read s j ∈ A)).card =
      A.card * Fintype.card S := by
    rw [← sum_card_fiberwise_eq_card_filter univ A (fun s ↦ read s j), mul_sum]
    simp_rw [uniform]; simp
  have swap : (∑ s, hits A read s) = ∑ j, (univ.filter (fun s ↦ read s j ∈ A)).card := by
    simp only [hits, card_filter]; rw [sum_comm]
  rw [swap, mul_sum]; simp_rw [one]; simp; ring

/-- **The all-zero observation distinguishes direct coordinate reads from uniform.**
For nonempty seed and position sets, choose a uniform seed and independent uniform free bits.
The probability of an all-zero $r$-bit output, minus its probability $2^{-r}$ for a uniform
word, is at least $1-r|A|/N-2^{-r}$. The distinguishing event examines only the output. This
lower bound is useful when $r|A|$ is small compared to $N$, and need not be positive otherwise.

The source counts sampled free positions to explain why the naive extractor fails. The explicit
output-only test and bound are local.

Source: [S. Arora and B. Barak, *Computational Complexity: A Modern Approach*
(8 January 2007 draft, §16.6.5, p. 308)][arora2007complexity]. -/
theorem zero_gap [Fintype I] [Fintype S] [Nonempty I] [Nonempty S] {r : ℕ}
    (A : Finset I) (read : S → Fin r → I)
    (uniform : ∀ j i, Fintype.card I * (univ.filter (fun s ↦ read s j = i)).card =
      Fintype.card S) :
    let Z := univ.filter (fun sb : S × (A → Bool) ↦ ∀ j, embed A sb.2 (read sb.1 j) = false)
    1 - (r * A.card : ℚ) / Fintype.card I - 1 / 2^r ≤
      (Z.card : ℚ) / (Fintype.card S * 2^A.card) - 1 / 2^r := by
  classical
  intro Z
  let miss := univ.filter (fun s ↦ hits A read s = 0)
  let touch := univ.filter (fun s ↦ hits A read s ≠ 0)
  have htouch : touch.card ≤ ∑ s, hits A read s := by
    rw [show touch.card = _ from card_filter _ _]
    apply sum_le_sum; intro s _; split <;> omega
  have split := card_filter_add_card_filter_not (s := (univ : Finset S)) (fun s ↦ hits A read s = 0)
  change miss.card + touch.card = _ at split
  rw [card_univ] at split
  have sub : miss ×ˢ (univ : Finset (A → Bool)) ⊆ Z := by
    rintro ⟨s, b⟩ h
    have hm : hits A read s = 0 := (mem_filter.mp (mem_product.mp h).1).2
    apply mem_filter.mpr; refine ⟨mem_univ _, fun j ↦ ?_⟩
    have he : (univ.filter (fun i ↦ read s i ∈ A)) = ∅ := card_eq_zero.mp hm
    have hn : read s j ∉ A := by
      intro hj
      have hmj : j ∈ univ.filter (fun i ↦ read s i ∈ A) := mem_filter.mpr ⟨mem_univ _, hj⟩
      rw [he] at hmj; exact notMem_empty _ hmj
    simp [embed, hn]
  have hZ := card_le_card sub
  simp only [card_product, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at hZ
  have total := hit_total A read uniform
  have hmul := Nat.mul_le_mul_left (Fintype.card I) htouch
  rw [total] at hmul
  have hi : (0 : ℚ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hs : (0 : ℚ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have hz' : (miss.card : ℚ) * 2^A.card ≤ Z.card := by exact_mod_cast hZ
  have hsum : (miss.card : ℚ) + touch.card = Fintype.card S := by exact_mod_cast split
  have ht : (Fintype.card I : ℚ) * touch.card ≤ Fintype.card S * (r * A.card : ℚ) := by
    exact_mod_cast hmul
  apply sub_le_sub_right
  calc
    _ ≤ (miss.card : ℚ) / Fintype.card S := by
      rw [sub_div' hi.ne', div_le_div_iff₀ hi hs]
      nlinarith [congrArg (fun y : ℚ ↦ y * Fintype.card I) hsum]
    _ ≤ _ := by
      rw [le_div_iff₀ (by positivity), ← mul_assoc, div_mul_cancel₀ _ hs.ne']
      exact hz'

/-- **Exact bias of each sampled bit.**
If one query index is uniform on $N$ positions and only $k$ positions carry independent fair
bits, that output bit is true with probability $k/(2N)$. The displayed count is its numerator
cleared of all denominators: every seed and every assignment to the free positions is counted.
No other output bit or seed is revealed to the test. For $k<N$ this marginal is not fair.

The localized source and uniform read are from the counterexample; the exact output bias is the
single-bit form of the counting argument.

Source: [S. Arora and B. Barak, *Computational Complexity: A Modern Approach*
(8 January 2007 draft, §16.6.5, p. 308)][arora2007complexity]. -/
theorem true_count [Fintype I] [Fintype S] (A : Finset I) (query : S → I)
    (uniform : ∀ i, Fintype.card I * (univ.filter (fun s ↦ query s = i)).card = Fintype.card S) :
    2 * Fintype.card I * (univ.filter (fun sb : S × (A → Bool) ↦ embed A sb.2 (query sb.1))).card =
      Fintype.card S * A.card * 2 ^ A.card := by
  classical
  let count (s : S) := (univ.filter (fun b : A → Bool ↦ embed A b (query s))).card
  have twice (s : S) : 2 * count s = if query s ∈ A then 2 ^ A.card else 0 := by
    by_cases h : query s ∈ A
    · let j : A := ⟨query s, h⟩
      have balance := Fintype.card_filter_piFinset_const_eq_of_mem (ι := ↥A)
        (univ : Finset Bool) j (mem_univ true)
      have ha : 0 < A.card := card_pos.mpr ⟨_, h⟩
      have hc : count s = 2 ^ (A.card - 1) := by
        simpa only [count, embed, dite_eq_left h, Fintype.piFinset_univ, card_univ,
          Fintype.card_bool, Fintype.card_coe, j] using balance
      rw [hc, ite_eq_left h, ← pow_succ', Nat.sub_add_cancel ha]
    · simp [count, embed, h]
  have fibers := sum_card_fiberwise_eq_card_filter univ A query
  have mass : Fintype.card I * (univ.filter (fun s ↦ query s ∈ A)).card =
      Fintype.card S * A.card := by rw [← fibers, mul_sum]; simp [uniform, mul_comm]
  have total : (univ.filter (fun sb : S × (A → Bool) ↦ embed A sb.2 (query sb.1))).card =
      ∑ s, count s := by simp only [count, card_filter, Fintype.sum_prod_type]
  rw [total, mul_comm 2, mul_assoc, mul_sum]; simp_rw [twice]
  rw [← sum_filter, sum_const, Nat.nsmul_eq_mul, ← mul_assoc, mass]

end ComplexityTheory.CoordinateSampler
