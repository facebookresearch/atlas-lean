/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Which pairs of answers to compare

Ratings `r : A → ℝ` of the `K` answers of a finite set `A` are learned from `N` comparisons of
pairs, all of the same cost. The comparison `e` has a first answer `a(e)` and a second answer `b(e)`
and gives the margin `y_e = r(a(e)) - r(b(e)) + ξ_e`, where the noises `ξ_e` are square integrable,
of mean `0` and of the same variance `σ²` (written `s`), and uncorrelated. A linear estimate of
`r(i) - r(j)` is `∑_e c_e y_e` (`IsUnbiased`: unbiased for all ratings); its variance is `σ² ∑_e
c_e²`. Let `d_i` (`degree`) be the number of comparisons that involve `i` and `n_ij` (`pairCount`)
the number of comparisons between `i` and `j`, and let `s_e(i) = 1{a(e) = i} - 1{b(e) = i}`
(`sign`), which is `1`, `-1` or `0` as `i` is only the first answer of `e`, only its second answer,
or neither or both.

* `variance_ge`: every unbiased linear estimate of `r(i) - r(j)`, `i ≠ j`, has variance at least
  `4σ²/(d_i + d_j + 2 n_ij)`, and if every ordered pair has one, the mean of their variances over
  the `K(K - 1)` ordered pairs is at least `σ²(K - 1)/N`. Comparisons of an answer with itself are
  allowed (they bring nothing). For `K ≤ 1` the mean is empty; the empty mean and any quotient with
  zero denominator are read as `0`.
* `variance_allPairs`: if `a(e) ≠ b(e)` for every comparison and every pair of distinct answers is
  compared exactly `m ≥ 1` times, then `2N = mK(K - 1)`, and the estimate `∑_e (s_e(i) - s_e(j)) y_e
  / (mK)` is unbiased with variance `2σ²/(mK) = σ²(K - 1)/N` for every pair of distinct answers `i`
  and `j`: with item 2 of `variance_ge`, comparing every pair equally often attains the least mean
  variance.
* `variance_reference`: if `a(e) ≠ b(e)` for every comparison, every comparison involves a
  reference answer `ρ`, and every other answer is compared exactly `m ≥ 1` times with `ρ`, then
  `N = m(K - 1)`, and for distinct answers `i, j ≠ ρ` every unbiased linear estimate of
  `r(i) - r(j)` has variance at least `2σ²/m = 2σ²(K - 1)/N`, which the difference of the mean
  margins of `i` and `j` against `ρ` attains.

For two distinct nonreference answers, the minimum variance among unbiased linear estimates in this
balanced reference design is twice the general lower bound on mean variance (item 4 of
`variance_reference` with item 2 of `variance_ge`).

The lower bound tests unbiasedness on the ratings that are `1` at `i`, `-1` at `j` and `0`
elsewhere, which gives `∑_e c_e v_e = 2` with `v_e = s_e(i) - s_e(j)`, and applies the
Cauchy–Schwarz inequality with `∑_e v_e² ≤ d_i + d_j + 2 n_ij`; the mean follows from
`∑_p 1/x_p ≥ (number of p)²/∑_p x_p` and `∑_{i ≠ j} v_e² ≤ 4K` for each comparison. The two
designs are computed with the sums `∑_e s_e(i) s_e(l)`, equal to `-n_il` for `i ≠ l`, whose rows
sum to `0`.

## References

* H. A. David, *The Method of Paired Comparisons*, Griffin, 1963 (not read; unverified)
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

namespace Cslib.MachineLearning.ComparisonDesign

variable {A E : Type*} [Fintype A] [DecidableEq A] [Fintype E]

/-! ### Designs and estimates -/

/-- **Sign of an answer in a comparison.** Let $A$ be a finite set of answers and $E$ a finite set
of comparisons, the comparison $e$ having a first answer $a(e)$ and a second answer $b(e)$. For an
answer $i$, $s_e(i) = \mathbf 1\{a(e) = i\} - \mathbf 1\{b(e) = i\}$: it is $1$ if $i$ is the first
answer of $e$ and not the second, $-1$ if it is the second and not the first, and $0$ otherwise.

Source: introduced here as notation. -/
def sign (a b : E → A) (e : E) (i : A) : ℝ :=
  (if a e = i then 1 else 0) - (if b e = i then 1 else 0)

/-- **Unbiased coefficients for a rating difference.** Let $A$ be a finite set of answers and $E$ a
finite set of comparisons, the comparison $e$ having a first answer $a(e)$ and a second answer
$b(e)$. Real coefficients $c_e$ are unbiased for the difference of the answers $i$ and $j$ when
$\sum_e c_e \bigl(r(a(e)) - r(b(e))\bigr) = r(i) - r(j)$ for every rating $r : A \to \mathbb{R}$;
then, if the comparison $e$ gives a margin of mean $r(a(e)) - r(b(e))$, the linear estimate $\sum_e
c_e y_e$ from the margins $y_e$ has mean $r(i) - r(j)$.

Source: introduced here. -/
def IsUnbiased (a b : E → A) (c : E → ℝ) (i j : A) : Prop :=
  ∀ r : A → ℝ, ∑ e, c e * (r (a e) - r (b e)) = r i - r j

/-- **Number of comparisons that involve an answer.** Let $A$ be a finite set of answers and $E$ a
finite set of comparisons, the comparison $e$ having a first answer $a(e)$ and a second answer
$b(e)$. For an answer $i$, $d_i$ is the number of comparisons $e$ with $a(e) = i$ or $b(e) = i$; a
comparison of $i$ with itself counts once.

Source: introduced here as notation. -/
def degree (a b : E → A) (i : A) : ℕ :=
  (univ.filter fun e ↦ a e = i ∨ b e = i).card

/-- **Number of comparisons between two answers.** Let $A$ be a finite set of answers and $E$ a
finite set of comparisons, the comparison $e$ having a first answer $a(e)$ and a second answer
$b(e)$. For answers $i$ and $j$, $n_{ij}$ is the number of comparisons $e$ with $(a(e), b(e)) = (i,
j)$ or $(a(e), b(e)) = (j, i)$; for $i = j$ it is the number of comparisons of $i$ with itself.

Source: introduced here as notation. -/
def pairCount (a b : E → A) (i j : A) : ℕ :=
  (univ.filter fun e ↦ (a e = i ∧ b e = j) ∨ (a e = j ∧ b e = i)).card

/-! ### Basic facts -/

omit [Fintype E] in
-- The difference of the ratings of the two answers of a comparison.
private theorem sum_sign_mul (a b : E → A) (e : E) (r : A → ℝ) :
    ∑ l, sign a b e l * r l = r (a e) - r (b e) := by
  simp [sign, sub_mul, sum_sub_distrib, ite_mul]

omit [Fintype E] in
-- The signs of a comparison sum to `0`.
private theorem sum_sign (a b : E → A) (e : E) : ∑ l, sign a b e l = 0 := by
  have := sum_sign_mul a b e (fun _ ↦ 1)
  simpa using this

omit [Fintype A] [Fintype E] in
-- `v_e² ≤ [e ∋ i] + [e ∋ j] + 2 [e between i and j]` for `i ≠ j`.
private theorem sq_sign_sub_le (a b : E → A) (e : E) {i j : A} (hij : i ≠ j) :
    (sign a b e i - sign a b e j) ^ 2 ≤ (if a e = i ∨ b e = i then 1 else 0) +
      (if a e = j ∨ b e = j then 1 else 0) +
        2 * (if (a e = i ∧ b e = j) ∨ (a e = j ∧ b e = i) then 1 else 0) := by
  unfold sign
  by_cases h1 : a e = i <;> by_cases h2 : b e = i <;> by_cases h3 : a e = j <;>
    by_cases h4 : b e = j <;> simp [h1, h2, h3, h4, hij, hij.symm] <;> norm_num

omit [Fintype A] in
-- Unbiasedness tested on the ratings `1_i - 1_j`: `∑ c_e v_e = 2`, with
-- `v_e = sign_e(i) - sign_e(j)`, so that `4 ≤ (∑ c_e²)(∑ v_e²)` and `∑ v_e² > 0`.
private theorem unbiased_key {a b : E → A} {c : E → ℝ} {i j : A} (hij : i ≠ j)
    (hc : IsUnbiased a b c i j) :
    4 ≤ (∑ e, c e ^ 2) * ∑ e, (sign a b e i - sign a b e j) ^ 2 ∧
      0 < ∑ e, (sign a b e i - sign a b e j) ^ 2 := by
  have h := hc fun l ↦ (if l = i then 1 else 0) - (if l = j then 1 else 0)
  have e1 : ∀ e, (((if a e = i then 1 else 0) - (if a e = j then 1 else 0)) -
      ((if b e = i then 1 else 0) - (if b e = j then 1 else 0)) : ℝ) =
        sign a b e i - sign a b e j := fun e ↦ by simp only [sign]; ring
  simp only [e1, ↓reduceIte, hij, hij.symm] at h
  norm_num at h
  have hcs := sum_mul_sq_le_sq_mul_sq univ c fun e ↦ sign a b e i - sign a b e j
  rw [h] at hcs
  refine ⟨by linarith, ?_⟩
  rcases (sum_nonneg fun e (_ : e ∈ univ) ↦ sq_nonneg (sign a b e i - sign a b e j)).lt_or_eq
    with hpos | h0
  · exact hpos
  · rw [← h0, mul_zero] at hcs; norm_num at hcs

omit [Fintype E] in
-- `∑_i ∑_j (u_i - u_j)² ≤ 4K` for the signs `u` of one comparison.
private theorem sum_sum_sq_sign_le (a b : E → A) (e : E) :
    ∑ i, ∑ j, (sign a b e i - sign a b e j) ^ 2 ≤ 4 * Fintype.card A := by
  have hsum := sum_sign a b e
  have hsq : ∑ i, sign a b e i ^ 2 ≤ 2 := by
    calc ∑ i, sign a b e i ^ 2 ≤ ∑ i, ((if a e = i then 1 else 0) + (if b e = i then 1 else 0)) :=
          sum_le_sum fun i _ ↦ by
            unfold sign; split_ifs <;> norm_num
      _ = 2 := by rw [sum_add_distrib]; simp; norm_num
  set u := sign a b e
  have hrow : ∀ i, ∑ j, (u i - u j) ^ 2 =
      Fintype.card A * u i ^ 2 + ∑ j, u j ^ 2 - 2 * u i * ∑ j, u j := by
    intro i
    rw [sum_congr rfl fun j _ ↦ (by ring : (u i - u j) ^ 2 = u i ^ 2 + u j ^ 2 - 2 * u i * u j),
      sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_sum]
  simp only [hrow, hsum, mul_zero, sub_zero, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← mul_sum]
  have : (0 : ℝ) ≤ Fintype.card A := Nat.cast_nonneg _
  nlinarith


/-! ### The variance of a linear estimate -/

section Variance

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

-- The variance of `∑ c_e (m_e + ξ_e)` for centred, uncorrelated noises of variance `s` is
-- `s ∑ c_e²`.
private theorem variance_sum [DecidableEq E] {ξ : E → Ω → ℝ} {s : ℝ}
    (hξ : ∀ e, MemLp (ξ e) 2 μ) (hξ0 : ∀ e, ∫ ω, ξ e ω ∂μ = 0)
    (hξξ : ∀ e f, ∫ ω, ξ e ω * ξ f ω ∂μ = if e = f then s else 0) (c m : E → ℝ) :
    variance (fun ω ↦ ∑ e, c e * (m e + ξ e ω)) μ = s * ∑ e, c e ^ 2 := by
  have hX : (fun ω ↦ ∑ e, c e * (m e + ξ e ω)) =
      fun ω ↦ (∑ e, c e * ξ e ω) + ∑ e, c e * m e := by
    funext ω; simp only [mul_add, sum_add_distrib]; ring
  have hmeas : AEStronglyMeasurable (fun ω ↦ ∑ e, c e * ξ e ω) μ :=
    (memLp_finsetSum _ fun e _ ↦ (hξ e).const_mul (c e)).aestronglyMeasurable
  rw [hX, variance_add_const hmeas, variance_eq_integral hmeas.aemeasurable]
  have hint : ∀ e, Integrable (fun ω ↦ c e * ξ e ω) μ := fun e ↦
    ((hξ e).integrable one_le_two).const_mul _
  have hmean : ∫ ω, ∑ e, c e * ξ e ω ∂μ = 0 := by
    rw [integral_finsetSum _ fun e _ ↦ hint e]
    simp [integral_const_mul, hξ0]
  rw [hmean]
  simp only [sub_zero, sq, sum_mul_sum]
  rw [integral_finsetSum _ fun e _ ↦ integrable_finsetSum _ fun f _ ↦
    (((hξ e).integrable_mul (hξ f)).const_mul (c e * c f)).congr
      (Filter.Eventually.of_forall fun ω ↦ by simp only [Pi.mul_apply]; ring)]
  rw [mul_sum]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [integral_finsetSum _ fun f _ ↦
    (((hξ e).integrable_mul (hξ f)).const_mul (c e * c f)).congr
      (Filter.Eventually.of_forall fun ω ↦ by simp only [Pi.mul_apply]; ring)]
  have : ∀ f, ∫ ω, c e * ξ e ω * (c f * ξ f ω) ∂μ = c e * c f * ∫ ω, ξ e ω * ξ f ω ∂μ := by
    intro f
    rw [← integral_const_mul]
    congr 1; funext ω; ring
  simp only [this, hξξ, mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  ring

end Variance

/-! ### Lower bounds -/

/-- **Lower bounds on the variance of unbiased linear estimates of rating differences with
uncorrelated mean-zero comparison errors of common variance: one pair of distinct answers and the
mean over all such ordered pairs when each has an estimate.** Let $A$ be a finite set of $K$ answers
with ratings $r : A \to \mathbb{R}$, and let a finite set of $N$ comparisons be given, the
comparison $e$ having a first answer $a(e)$ and a second answer $b(e)$. On a probability space, the
comparison $e$ gives the margin $y_e = r(a(e)) - r(b(e)) + \xi_e$, where the noises $\xi_e$ are
square integrable, of mean $0$ and variance $\sigma^2$, and uncorrelated: $\mathbb{E}[\xi_e \xi_f] =
0$ for $e \ne f$. A linear estimate of $r(i) - r(j)$ is $\sum_e c_e y_e$ with real coefficients
$c_e$; it is unbiased if $\sum_e c_e (r'(a(e)) - r'(b(e))) = r'(i) - r'(j)$ for every $r' : A \to
\mathbb{R}$. Let $d_i$ be the number of comparisons that involve the answer $i$ and $n_{ij}$ the
number of comparisons between $i$ and $j$, in either order. Comparisons of an answer with itself are
allowed.

1. For distinct answers $i$ and $j$, every unbiased linear estimate of $r(i) - r(j)$ has variance at
   least $4\sigma^2/(d_i + d_j + 2 n_{ij})$.
2. If every ordered pair $(i, j)$ of distinct answers is given an unbiased linear estimate of
   $r(i) - r(j)$, the mean of their variances over the $K(K - 1)$ ordered pairs is at least
   $\sigma^2 (K - 1)/N$. The empty mean and any quotient with zero denominator are read as $0$.

Source: derived here. The method of paired comparisons is the subject of H. A. David, *The Method of
Paired Comparisons*, Griffin, 1963 (not read; unverified). -/
theorem variance_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [DecidableEq E] {a b : E → A} {ξ : E → Ω → ℝ} {s : ℝ} (hξ : ∀ e, MemLp (ξ e) 2 μ)
    (hξ0 : ∀ e, ∫ ω, ξ e ω ∂μ = 0)
    (hξξ : ∀ e f, ∫ ω, ξ e ω * ξ f ω ∂μ = if e = f then s else 0) (r : A → ℝ) :
    (∀ (c : E → ℝ) (i j : A), i ≠ j → IsUnbiased a b c i j →
      4 * s / (degree a b i + degree a b j + 2 * pairCount a b i j) ≤
        variance (fun ω ↦ ∑ e, c e * (r (a e) - r (b e) + ξ e ω)) μ) ∧
    ∀ c : A → A → E → ℝ, (∀ i j, i ≠ j → IsUnbiased a b (c i j) i j) →
      s * (Fintype.card A - 1) / Fintype.card E ≤
        (∑ i, ∑ j ∈ univ.erase i,
          variance (fun ω ↦ ∑ e, c i j e * (r (a e) - r (b e) + ξ e ω)) μ) /
            (Fintype.card A * (Fintype.card A - 1)) := by
  -- The variance is `s ∑ c_e²`, and `s ≥ 0` once there is a comparison.
  have hvar := fun c ↦ variance_sum hξ hξ0 hξξ c fun e ↦ r (a e) - r (b e)
  have hsE : Nonempty E → 0 ≤ s := by
    rintro ⟨e⟩
    have := hξξ e e
    simp only [↓reduceIte] at this
    rw [← this]
    exact integral_nonneg fun ω ↦ mul_self_nonneg _
  have hs : ∀ {c : E → ℝ} {i j : A}, i ≠ j → IsUnbiased a b c i j → 0 ≤ s := by
    intro c i j hij hc
    refine hsE ?_
    by_contra hE
    rw [not_nonempty_iff] at hE
    have := (unbiased_key hij hc).2
    simp at this
  -- The bound with `D' = ∑ v_e²`.
  have hD' : ∀ (c : E → ℝ) (i j : A), i ≠ j → IsUnbiased a b c i j →
      4 * s / ∑ e, (sign a b e i - sign a b e j) ^ 2 ≤
        variance (fun ω ↦ ∑ e, c e * (r (a e) - r (b e) + ξ e ω)) μ := by
    intro c i j hij hc
    obtain ⟨h4, hpos⟩ := unbiased_key hij hc
    rw [hvar, div_le_iff₀ hpos]
    have := hs hij hc
    nlinarith
  refine ⟨fun c i j hij hc ↦ le_trans ?_ (hD' c i j hij hc), fun c hc ↦ ?_⟩
  · -- `D' ≤ d_i + d_j + 2 n_ij`.
    obtain ⟨-, hpos⟩ := unbiased_key hij hc
    have hle : ∑ e, (sign a b e i - sign a b e j) ^ 2 ≤
        (degree a b i + degree a b j + 2 * pairCount a b i j : ℝ) := by
      simp only [degree, pairCount, natCast_card_filter, mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun e _ ↦ sq_sign_sub_le a b e hij
    exact div_le_div_of_nonneg_left (by have := hs hij hc; positivity) hpos hle
  · -- The mean over the ordered pairs.
    set K := Fintype.card A
    set N := Fintype.card E
    rcases Nat.lt_or_ge K 2 with hK | hK
    · -- At most one answer: no pairs.
      have hK1 : (K : ℝ) - 1 ≤ 0 := by
        have : (K : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 hK
        linarith
      have hzero : ∀ i, univ.erase i = (∅ : Finset A) := fun i ↦ by
        rw [eq_empty_iff_forall_notMem]
        intro j hj
        have : 1 < K := Fintype.one_lt_card_iff.2 ⟨j, i, ne_of_mem_erase hj⟩
        omega
      simp only [hzero, sum_empty, sum_const_zero, zero_div]
      rcases Nat.eq_zero_or_pos N with hN | hN
      · simp [hN]
      · have hs0 : 0 ≤ s := hsE (Fintype.card_pos_iff.1 hN)
        have : s * ((K : ℝ) - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs0 hK1
        exact div_nonpos_of_nonpos_of_nonneg this (Nat.cast_nonneg _)
    obtain ⟨i₀, j₀, hij₀⟩ := Fintype.one_lt_card_iff.1 hK
    have hs0 := hs hij₀ (hc i₀ j₀ hij₀)
    set P := univ.sigma fun i : A ↦ univ.erase i
    set D : (Σ _ : A, A) → ℝ := fun p ↦ ∑ e, (sign a b e p.1 - sign a b e p.2) ^ 2
    have hDpos : ∀ p ∈ P, 0 < D p := fun p hp ↦ by
      rw [mem_sigma] at hp
      exact (unbiased_key (ne_of_mem_erase hp.2).symm (hc _ _ (ne_of_mem_erase hp.2).symm)).2
    have hcardP : (P.card : ℝ) = K * (K - 1) := by
      rw [card_sigma]
      simp only [card_erase_of_mem (mem_univ _), card_univ, sum_const, smul_eq_mul]
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card A)]
      push_cast
      ring
    -- `∑_{i ≠ j} D'_ij ≤ 4 K N`.
    have hsumD : ∑ p ∈ P, D p ≤ 4 * K * N := by
      rw [sum_sigma]
      simp only [D]
      calc ∑ i, ∑ j ∈ univ.erase i, ∑ e, (sign a b e i - sign a b e j) ^ 2
          = ∑ e, ∑ i, ∑ j, (sign a b e i - sign a b e j) ^ 2 := by
            rw [sum_comm]
            refine sum_congr rfl fun i _ ↦ ?_
            rw [sum_erase _ (by simp), sum_comm]
        _ ≤ ∑ _e : E, 4 * (K : ℝ) := sum_le_sum fun e _ ↦ sum_sum_sq_sign_le a b e
        _ = 4 * K * N := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
    have hDsum_pos : 0 < ∑ p ∈ P, D p := sum_pos hDpos ⟨⟨i₀, j₀⟩, by simp [P, hij₀.symm]⟩
    -- Sedrakyan: `∑ 4 / D ≥ (2 |P|)² / ∑ D`.
    have hsed := sq_sum_div_le_sum_sq_div P (fun _ ↦ (2 : ℝ)) hDpos
    simp only [sum_const, nsmul_eq_mul] at hsed
    rw [hcardP] at hsed
    have hV : ∑ p ∈ P, s * (2 ^ 2 / D p) ≤
        ∑ i, ∑ j ∈ univ.erase i,
          variance (fun ω ↦ ∑ e, c i j e * (r (a e) - r (b e) + ξ e ω)) μ := by
      rw [sum_sigma]
      refine sum_le_sum fun i _ ↦ sum_le_sum fun j hj ↦ ?_
      have h := hD' (c i j) i j (ne_of_mem_erase hj).symm (hc _ _ (ne_of_mem_erase hj).symm)
      simp only [D]
      calc s * (2 ^ 2 / ∑ e, (sign a b e i - sign a b e j) ^ 2)
          = 4 * s / ∑ e, (sign a b e i - sign a b e j) ^ 2 := by ring
        _ ≤ _ := h
    have hN : (0 : ℝ) < N := by
      have hK0 : (0 : ℝ) < 4 * K := by positivity
      by_contra hN; push Not at hN
      have : 4 * (K : ℝ) * N ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hK0.le hN
      linarith
    have hK1 : (1 : ℝ) ≤ K - 1 := by
      have : (2 : ℝ) ≤ K := by exact_mod_cast hK
      linarith
    have hKpos : (0 : ℝ) < K * (K - 1) := by positivity
    rw [le_div_iff₀ hKpos]
    rw [← mul_sum] at hV
    -- `(2 K (K - 1))² / (4 K N) ≤ (2 K (K - 1))² / ∑ D ≤ ∑ 4 / D`.
    have h1 : ((K : ℝ) * (K - 1) * 2) ^ 2 / (4 * K * N) ≤ ∑ p ∈ P, 2 ^ 2 / D p :=
      le_trans (div_le_div_of_nonneg_left (by positivity) hDsum_pos hsumD) hsed
    have hKpos' : (0 : ℝ) < K := by linarith
    have e : ((K : ℝ) * (K - 1) * 2) ^ 2 / (4 * K * N) = K * (K - 1) ^ 2 / N := by
      field_simp
      ring
    rw [e] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hs0
    calc s * (K - 1) / N * (K * (K - 1)) = s * (K * (K - 1) ^ 2 / N) := by ring
      _ ≤ _ := h2.trans hV

/-! ### Balanced and reference designs -/

-- The sums `G(i, l) = ∑_e sign_e(i) sign_e(l)` over the comparisons.
private def gram (a b : E → A) (i l : A) : ℝ :=
  ∑ e, sign a b e i * sign a b e l

omit [Fintype A] in
-- `G(i, l) = -n_il` for `i ≠ l`.
private theorem gram_of_ne (a b : E → A) {i l : A} (hil : i ≠ l) :
    gram a b i l = -(pairCount a b i l : ℝ) := by
  simp only [gram, pairCount, natCast_card_filter, ← sum_neg_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  unfold sign
  by_cases h1 : a e = i <;> by_cases h2 : b e = i <;> by_cases h3 : a e = l <;>
    by_cases h4 : b e = l <;> simp [h1, h2, h3, h4, hil, hil.symm]

-- The rows of `G` sum to `0`.
private theorem sum_gram (a b : E → A) (i : A) : ∑ l, gram a b i l = 0 := by
  simp only [gram]
  rw [sum_comm]
  simp [← mul_sum, sum_sign]

-- `G(i, i) = ∑_{l ≠ i} n_il`.
private theorem gram_self (a b : E → A) (i : A) :
    gram a b i i = ∑ l ∈ univ.erase i, (pairCount a b i l : ℝ) := by
  have h := sum_gram a b i
  rw [← add_sum_erase _ _ (mem_univ i)] at h
  have : ∑ l ∈ univ.erase i, gram a b i l = -∑ l ∈ univ.erase i, (pairCount a b i l : ℝ) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun l hl ↦ gram_of_ne a b (ne_of_mem_erase hl).symm
  linarith

-- Without comparisons of an answer with itself, `G(i, i)` is the number of comparisons involving
-- `i`, and `∑_i G(i, i) = 2N`.
private theorem gram_self_eq_degree {a b : E → A} (hab : ∀ e, a e ≠ b e) (i : A) :
    gram a b i i = degree a b i ∧ ∑ i, gram a b i i = 2 * Fintype.card E := by
  have hsq : ∀ e i, sign a b e i * sign a b e i =
      (if a e = i then 1 else 0) + (if b e = i then 1 else 0) := by
    intro e i
    unfold sign
    by_cases h1 : a e = i <;> by_cases h2 : b e = i
    · exact absurd (h1.trans h2.symm) (hab e)
    all_goals simp [h1, h2]
  refine ⟨?_, ?_⟩
  · simp only [gram, degree, natCast_card_filter, hsq]
    refine sum_congr rfl fun e _ ↦ ?_
    by_cases h1 : a e = i <;> by_cases h2 : b e = i
    · exact absurd (h1.trans h2.symm) (hab e)
    all_goals simp [h1, h2]
  · simp only [gram]
    rw [sum_comm]
    simp only [hsq, sum_add_distrib]
    simp
    ring

omit [Fintype A] in
-- `pairCount` is symmetric.
private theorem pairCount_comm (a b : E → A) (i j : A) : pairCount a b i j = pairCount a b j i := by
  simp only [pairCount]
  congr 1
  ext e
  simp only [mem_filter, mem_univ, true_and]
  tauto

omit [Fintype A] in
-- The estimate with coefficients `(sign_e(i) - sign_e(j)) / κ` is unbiased when
-- `G(i, l) - G(j, l) = κ (1_i(l) - 1_j(l))` for every `l`, and the sum of the squares of its
-- coefficients is `(G(i, i) - 2 G(i, j) + G(j, j)) / κ²`.
private theorem gram_estimate [Finite A] (a b : E → A) {i j : A} {κ : ℝ} (hκ : κ ≠ 0)
    (hG : ∀ l, gram a b i l - gram a b j l =
      κ * ((if l = i then 1 else 0) - (if l = j then 1 else 0))) :
    IsUnbiased a b (fun e ↦ (sign a b e i - sign a b e j) / κ) i j ∧
    ∑ e, ((sign a b e i - sign a b e j) / κ) ^ 2 =
      (gram a b i i - 2 * gram a b i j + gram a b j j) / κ ^ 2 := by
  have := Fintype.ofFinite A
  refine ⟨fun r ↦ ?_, ?_⟩
  · simp only [← sum_sign_mul a b _ r, mul_sum]
    rw [sum_comm]
    have : ∀ l, ∑ e, (sign a b e i - sign a b e j) / κ * (sign a b e l * r l) =
        (gram a b i l - gram a b j l) / κ * r l := by
      intro l
      simp only [gram, ← sum_sub_distrib, sum_div, sum_mul]
      exact sum_congr rfl fun e _ ↦ by ring
    simp only [this, hG]
    field_simp
    simp [sub_mul, sum_sub_distrib, ite_mul]
  · simp only [gram, div_pow, ← sum_div]
    congr 1
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun e _ ↦ by ring

/-- **With uncorrelated mean-zero comparison errors of variance $\sigma^2$, comparing only distinct
answers and every unordered pair equally often, at least once, gives each distinct pair a linear
unbiased estimate of variance $\sigma^2(K-1)/N$ for $K$ answers and $N$ comparisons.** Let $A$ be a
finite set of $K$ answers with ratings $r : A \to \mathbb{R}$, and let a finite set of $N$
comparisons be given, the comparison $e$ having a first answer $a(e)$ and a second answer $b(e)$. On
a probability space, the comparison $e$ gives the margin $y_e = r(a(e)) - r(b(e)) + \xi_e$, where
the noises $\xi_e$ are square integrable, of mean $0$ and variance $\sigma^2$, and uncorrelated:
$\mathbb{E}[\xi_e \xi_f] = 0$ for $e \ne f$. A linear estimate of $r(i) - r(j)$ is $\sum_e c_e y_e$
with real coefficients $c_e$; it is unbiased if $\sum_e c_e (r'(a(e)) - r'(b(e))) = r'(i) - r'(j)$
for every $r' : A \to \mathbb{R}$. Let $s_e(i)$ be $1$ if $i = a(e)$, $-1$ if $i = b(e)$ and $0$
otherwise. Assume $a(e) \ne b(e)$ for every comparison and that every pair of distinct answers is
compared exactly $m \ge 1$ times. Let $i \ne j$ and $\hat c_e = (s_e(i) - s_e(j))/(mK)$, so that
$\sum_e \hat c_e y_e = \hat r(i) - \hat r(j)$ with $\hat r(i) = \frac{1}{mK} \sum_e s_e(i) y_e$.

1. $2N = mK(K - 1)$.
2. $\sum_e \hat c_e y_e$ is an unbiased linear estimate of $r(i) - r(j)$.
3. Its variance is $2\sigma^2/(mK)$.
4. $2\sigma^2/(mK) = \sigma^2 (K - 1)/N$.

Source: derived here. -/
theorem variance_allPairs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [DecidableEq E] {a b : E → A} (hab : ∀ e, a e ≠ b e) {m : ℕ}
    (hm0 : 0 < m) (hm : ∀ i j, i ≠ j → pairCount a b i j = m) {ξ : E → Ω → ℝ} {s : ℝ}
    (hξ : ∀ e, MemLp (ξ e) 2 μ) (hξ0 : ∀ e, ∫ ω, ξ e ω ∂μ = 0)
    (hξξ : ∀ e f, ∫ ω, ξ e ω * ξ f ω ∂μ = if e = f then s else 0) (r : A → ℝ) {i j : A}
    (hij : i ≠ j) :
    2 * Fintype.card E = m * Fintype.card A * (Fintype.card A - 1) ∧
    IsUnbiased a b (fun e ↦ (sign a b e i - sign a b e j) / (m * Fintype.card A)) i j ∧
    variance (fun ω ↦ ∑ e, (sign a b e i - sign a b e j) / (m * Fintype.card A) *
      (r (a e) - r (b e) + ξ e ω)) μ = 2 * s / (m * Fintype.card A) ∧
    2 * s / (m * Fintype.card A) = s * (Fintype.card A - 1) / Fintype.card E := by
  set K := Fintype.card A
  have hK : 2 ≤ K := Fintype.one_lt_card_iff.2 ⟨i, j, hij⟩
  -- `G(i, l) = -m` for `l ≠ i` and `G(i, i) = m (K - 1)`.
  have hoff : ∀ i l, i ≠ l → gram a b i l = -(m : ℝ) := fun i l h ↦ by
    rw [gram_of_ne a b h, hm i l h]
  have hdiag : ∀ i, gram a b i i = m * (K - 1) := fun i ↦ by
    rw [gram_self, sum_congr rfl fun l hl ↦ by rw [hm i l (ne_of_mem_erase hl).symm],
      sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ K)]
    push_cast; ring
  have hN : (2 * Fintype.card E : ℝ) = m * K * (K - 1) := by
    rw [← (gram_self_eq_degree hab i).2]
    simp only [hdiag, sum_const, card_univ, nsmul_eq_mul]
    ring
  have hmK : (m : ℝ) * K ≠ 0 := by
    have : (0 : ℝ) < m := by exact_mod_cast hm0
    have : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    positivity
  obtain ⟨hunb, hsq⟩ := gram_estimate a b (i := i) (j := j) hmK fun l ↦ by
    by_cases hli : l = i
    · subst hli
      rw [hdiag, hoff j l (Ne.symm hij)]
      simp [hij]; ring
    · by_cases hlj : l = j
      · subst hlj
        rw [hdiag, hoff i l hij]
        simp [hli]; ring
      · rw [hoff i l (Ne.symm hli), hoff j l (Ne.symm hlj)]
        simp [hli, hlj]
  have hvar : variance (fun ω ↦ ∑ e, (sign a b e i - sign a b e j) / (m * K) *
      (r (a e) - r (b e) + ξ e ω)) μ = 2 * s / (m * K) := by
    rw [variance_sum hξ hξ0 hξξ _ (fun e ↦ r (a e) - r (b e)), hsq, hdiag, hdiag,
      hoff i j hij]
    field_simp
    ring
  refine ⟨?_, hunb, hvar, ?_⟩
  · have h : ((2 * Fintype.card E : ℕ) : ℝ) = ((m * K * (K - 1) : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ K)]
      exact hN
    exact_mod_cast h
  · have hK1 : (K : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ K := by exact_mod_cast hK
      linarith
    have hE : (Fintype.card E : ℝ) = m * K * (K - 1) / 2 := by linarith
    rw [hE]
    field_simp

/-- **With uncorrelated mean-zero comparison errors of variance $\sigma^2$, allocating all $N$
comparisons equally between one reference and each of the other $K-1$ answers, at least once each,
gives minimum variance $2\sigma^2(K-1)/N$ among unbiased linear estimates of the rating difference
of two distinct nonreference answers.** Let $A$ be a finite set of $K$ answers with ratings $r : A
\to \mathbb{R}$, and let a finite set of $N$ comparisons be given, the comparison $e$ having a first
answer $a(e)$ and a second answer $b(e)$. On a probability space, the comparison $e$ gives the
margin $y_e = r(a(e)) - r(b(e)) + \xi_e$, where the noises $\xi_e$ are square integrable, of mean
$0$ and variance $\sigma^2$, and uncorrelated: $\mathbb{E}[\xi_e \xi_f] = 0$ for $e \ne f$. A linear
estimate of $r(i) - r(j)$ is $\sum_e c_e y_e$ with real coefficients $c_e$; it is unbiased if
$\sum_e c_e (r'(a(e)) - r'(b(e))) = r'(i) - r'(j)$ for every $r' : A \to \mathbb{R}$. Let $s_e(i)$
be $1$ if $i = a(e)$, $-1$ if $i = b(e)$ and $0$ otherwise. Assume $a(e) \ne b(e)$ for every
comparison, and let $\rho$ be a reference answer such that every comparison involves $\rho$ and
every answer $i \ne \rho$ is compared exactly $m \ge 1$ times with $\rho$. Let $i$ and $j$ be
distinct answers other than $\rho$, and let $\tilde c_e = (s_e(i) - s_e(j))/m$, so that $\sum_e
\tilde c_e y_e$ is the difference of the mean margins of $i$ and of $j$ against $\rho$.

1. $N = m(K - 1)$.
2. Every unbiased linear estimate of $r(i) - r(j)$ has variance at least $2\sigma^2/m$.
3. $\sum_e \tilde c_e y_e$ is an unbiased linear estimate of $r(i) - r(j)$ with variance
   $2\sigma^2/m$.
4. $2\sigma^2/m = 2\sigma^2 (K - 1)/N$, twice $\sigma^2 (K - 1)/N$.

Source: derived here. -/
theorem variance_reference {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [DecidableEq E] {a b : E → A} (hab : ∀ e, a e ≠ b e) {m : ℕ}
    (hm0 : 0 < m) {ρ : A} (hρ : ∀ e, a e = ρ ∨ b e = ρ)
    (hm : ∀ i, i ≠ ρ → pairCount a b i ρ = m) {ξ : E → Ω → ℝ} {s : ℝ}
    (hξ : ∀ e, MemLp (ξ e) 2 μ) (hξ0 : ∀ e, ∫ ω, ξ e ω ∂μ = 0)
    (hξξ : ∀ e f, ∫ ω, ξ e ω * ξ f ω ∂μ = if e = f then s else 0) (r : A → ℝ) {i j : A}
    (hij : i ≠ j) (hiρ : i ≠ ρ) (hjρ : j ≠ ρ) :
    Fintype.card E = m * (Fintype.card A - 1) ∧
    (∀ c : E → ℝ, IsUnbiased a b c i j →
      2 * s / m ≤ variance (fun ω ↦ ∑ e, c e * (r (a e) - r (b e) + ξ e ω)) μ) ∧
    IsUnbiased a b (fun e ↦ (sign a b e i - sign a b e j) / m) i j ∧
    variance (fun ω ↦ ∑ e, (sign a b e i - sign a b e j) / m *
      (r (a e) - r (b e) + ξ e ω)) μ = 2 * s / m ∧
    2 * s / m = 2 * (s * (Fintype.card A - 1) / Fintype.card E) := by
  set K := Fintype.card A
  -- No comparison between two answers other than the reference.
  have hzero : ∀ i l, i ≠ ρ → l ≠ ρ → pairCount a b i l = 0 := by
    intro i l hi hl
    simp only [pairCount, card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies]
    intro e he
    rcases hρ e with h | h <;> rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hi (h1.symm.trans h)
    · exact hl (h1.symm.trans h)
    · exact hl (h2.symm.trans h)
    · exact hi (h2.symm.trans h)
  have hm' : ∀ i, i ≠ ρ → pairCount a b ρ i = m := fun i h ↦ by
    rw [pairCount_comm]; exact hm i h
  -- `G(i, i) = m`, `G(i, ρ) = -m`, `G(i, l) = 0` otherwise, for `i ≠ ρ`; `G(ρ, ρ) = m (K - 1)`.
  have hdiag : ∀ i, i ≠ ρ → gram a b i i = m := fun i hi ↦ by
    rw [gram_self, sum_eq_single ρ (fun l hl hlρ ↦ by
      rw [hzero i l hi hlρ, Nat.cast_zero])
      (fun h ↦ absurd (mem_erase.2 ⟨Ne.symm hi, mem_univ _⟩) h),
      hm i hi]
  have hρρ : gram a b ρ ρ = m * (K - 1) := by
    rw [gram_self, sum_congr rfl fun l hl ↦ by rw [hm' l (ne_of_mem_erase hl)],
      sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul]
    have : 1 ≤ K := Fintype.card_pos_iff.2 ⟨ρ⟩
    rw [Nat.cast_sub this]
    push_cast; ring
  have hK : 3 ≤ K := by
    have : ({i, j, ρ} : Finset A).card = 3 := by
      rw [card_insert_of_notMem (by simp [hij, hiρ]), card_pair hjρ]
    rw [← this]
    exact card_le_univ _
  -- The number of comparisons.
  have hNρ : (Fintype.card E : ℝ) = gram a b ρ ρ := by
    rw [(gram_self_eq_degree hab ρ).1, degree]
    congr 1
    rw [filter_true_of_mem fun e _ ↦ hρ e, card_univ]
  have hN : (Fintype.card E : ℝ) = m * (K - 1) := hNρ.trans hρρ
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm0
  have hgoff : ∀ i l, i ≠ ρ → l ≠ ρ → i ≠ l → gram a b i l = 0 := fun i l hi hl h ↦ by
    rw [gram_of_ne a b h, hzero i l hi hl]; simp
  have hgρ : ∀ i, i ≠ ρ → gram a b i ρ = -(m : ℝ) := fun i hi ↦ by
    rw [gram_of_ne a b hi, hm i hi]
  obtain ⟨hunb, hsq⟩ := gram_estimate a b (i := i) (j := j) hmpos.ne' fun l ↦ by
    by_cases hli : l = i
    · subst hli
      rw [hdiag l hiρ, hgoff j l hjρ hiρ (Ne.symm hij)]
      simp [hij]
    · by_cases hlj : l = j
      · subst hlj
        rw [hdiag l hjρ, hgoff i l hiρ hjρ hij]
        simp [hli]
      · by_cases hlρ : l = ρ
        · subst hlρ
          rw [hgρ i hiρ, hgρ j hjρ]
          simp [hli, hlj]
        · rw [hgoff i l hiρ hlρ (Ne.symm hli), hgoff j l hjρ hlρ (Ne.symm hlj)]
          simp [hli, hlj]
  have hvar : variance (fun ω ↦ ∑ e, (sign a b e i - sign a b e j) / m *
      (r (a e) - r (b e) + ξ e ω)) μ = 2 * s / m := by
    rw [variance_sum hξ hξ0 hξξ _ (fun e ↦ r (a e) - r (b e)), hsq, hdiag i hiρ, hdiag j hjρ,
      hgoff i j hiρ hjρ hij]
    field_simp
    ring
  refine ⟨?_, fun c hc ↦ ?_, hunb, hvar, ?_⟩
  · have h : ((Fintype.card E : ℕ) : ℝ) = ((m * (K - 1) : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ K)]
      exact hN
    exact_mod_cast h
  · -- The bound for one pair, with `d_i = d_j = m` and `n_ij = 0`.
    have h := (variance_ge hξ hξ0 hξξ r).1 c i j hij hc
    rw [← (gram_self_eq_degree hab i).1, ← (gram_self_eq_degree hab j).1, hdiag i hiρ,
      hdiag j hjρ, hzero i j hiρ hjρ] at h
    calc 2 * s / m = 4 * s / (m + m + 2 * ((0 : ℕ) : ℝ)) := by
          field_simp; ring
      _ ≤ _ := h
  · have hK1 : (K : ℝ) - 1 ≠ 0 := by
      have : (3 : ℝ) ≤ K := by exact_mod_cast hK
      linarith
    rw [hN]
    field_simp

end Cslib.MachineLearning.ComparisonDesign
