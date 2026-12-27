/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.NegativeBinomialMeanMLE
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Generalized likelihood-ratio scan for a TAD boundary

Xing, Wu, Zhang and Chen detect a boundary of a topologically associated domain (TAD) as a
change point of the block structure of a Hi-C contact matrix. The counts `x (i, j)` of the upper
triangle `A = {(i, j) : 1 ≤ i ≤ j ≤ n}` of a diagonal block are split by a boundary `m` into the
two domains `A₀,₁ = {j ≤ m}` and `A₁,₂ = {m < i}` and the rectangle `R = {i ≤ m < j}` between
them. Under the alternative the counts are independent negative binomial with block-constant
means and a common size `r`; under the null all means are equal.

This file defines the regions, the block sums, the generalized likelihood-ratio statistic
`GLR_{NB,m}`, the scan statistic `Z_m` and its maximum `Z̃` over `ξ < m ≤ n - ξ`, and the
functional `g_t` of a planar set function that appears in the Gaussian limit of `Z_m`. It proves
the exact facts behind the source's statements; the two limit theorems are stated in
`WantedExt.Biology.HiCTADBoundaryScanWanted`.

## Main definitions

* `upperTriangle n`, `firstDomain n m`, `secondDomain n m`, `crossRect n m`: the regions `A`,
  `A₀,₁`, `A₁,₂` and `R`.
* `blockSum x s`, `blockMean x s`: the sum and the mean of the counts over a region.
* `glrStatistic r x n m`: the statistic `GLR_{NB,m}` with size `r`.
* `scanStatistic x n m σ2`: the scan statistic `Z_m` with null variance `σ2`.
* `maxScanStatistic x n ξ σ2`: the maximum `Z̃` of `Z_m` over `ξ < m ≤ n - ξ`.
* `limitTriangle`, `limitFirstDomain t`, `limitSecondDomain t`, `limitCrossRect t`: the regions
  `B`, `Ã₁`, `Ã₂` and `R̃` of the unit triangle.
* `limitScan G t`: the functional `g_t` of a set function `G`.

## Main results

* `two_mul_card_upperTriangle` and the real formulas `card_firstDomain`, `card_secondDomain`,
  `card_crossRect`, `card_upperTriangle`: `|A| = n(n+1)/2`, `|A₀,₁| = m(m+1)/2`,
  `|A₁,₂| = (n-m)(n-m+1)/2` and `|R| = m(n-m)`.
* `blockSum_upperTriangle`: `S_A = S_{A₁} + S_R + S_{A₂}`.
* `nbLikelihood_upperTriangle`, `isGreatest_nullLikelihood`, `isGreatest_altLikelihood`,
  `glrStatistic_eq_log_div`: `GLR_{NB,m}` is the logarithm of the ratio of the maximized
  likelihoods of the three-block and the one-block negative binomial models.
* `glrStatistic_nonneg`: `GLR_{NB,m} ≥ 0` for nonnegative counts.
* `scanStatistic_eq`: `Z_m = (S_{A₁}²/|A₀,₁| + S_R²/|R| + S_{A₂}²/|A₁,₂| - S_A²/|A|) / (2σ²)`.
* `scanStatistic_nonneg`, `scanStatistic_le_maxScanStatistic`,
  `exists_scanStatistic_eq_maxScanStatistic`.
* `tendsto_firstShare`, `tendsto_rowShare`, `tendsto_firstVarianceFactor`,
  `tendsto_rowVarianceFactor`: when `m / n → t ∈ (0, 1)`, the weights of `Z_m` tend to the
  weights `t / (2 - t)`, `t (2 - t)`, `2t²(1-t)/(2-t)` and `t(1-t)²(2-t)` of `g_t`.

## References

* H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, *Deciphering hierarchical organization of
  topologically associated domains through change-point testing*, BMC Bioinformatics 22 (2021),
  183, Methods, "Modelling TADs organization" and "Generalized likelihood-ratio test for
  change-points" (display of `GLR_{NB,m}`, Theorem 1 with display (1), Definition 1 with
  display (2), Theorem 2).
-/

@[expose] public section

open Real Finset Filter Topology
open MathlibExt.Probability.Statistics.NegativeBinomialMeanMLE

namespace Domains.Biology.Omics.HiCTADBoundaryScan

/-! ### Regions and block sums -/

/-- **Upper triangle of a diagonal block.** `upperTriangle n = {(i, j) : 1 ≤ i ≤ j ≤ n}`, the
index set `A` of the upper triangular part of an `n × n` diagonal block of a Hi-C matrix.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", the region `A`. -/
def upperTriangle (n : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n).filter fun p => p.1 ≤ p.2

/-- **Domain before a boundary.** For a boundary `m`, `firstDomain n m` is the set of
`(i, j) ∈ upperTriangle n` with `j ≤ m`, the domain `A₀,₁`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Modelling TADs organization" and "Generalized likelihood-ratio test for change-points", the
region `A₀,₁`. -/
def firstDomain (n m : ℕ) : Finset (ℕ × ℕ) :=
  (upperTriangle n).filter fun p => p.2 ≤ m

/-- **Domain after a boundary.** For a boundary `m`, `secondDomain n m` is the set of
`(i, j) ∈ upperTriangle n` with `m < i`, the domain `A₁,₂`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Modelling TADs organization" and "Generalized likelihood-ratio test for change-points", the
region `A₁,₂`. -/
def secondDomain (n m : ℕ) : Finset (ℕ × ℕ) :=
  (upperTriangle n).filter fun p => m < p.1

/-- **Inter-domain rectangle.** For a boundary `m`, `crossRect n m` is the set of
`(i, j) ∈ upperTriangle n` with `i ≤ m < j`, the rectangle `R` between `A₀,₁` and `A₁,₂`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Modelling TADs organization" and "Generalized likelihood-ratio test for change-points", the
rectangle `R`. -/
def crossRect (n m : ℕ) : Finset (ℕ × ℕ) :=
  (upperTriangle n).filter fun p => p.1 ≤ m ∧ m < p.2

/-- **Block sum.** For counts `x` and a region `s`, `blockSum x s = ∑ p ∈ s, x p`; the empty sum
is `0`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", display of `S_A`, `S_R`, `S_{A₁}` and
`S_{A₂}`. -/
noncomputable def blockSum (x : ℕ × ℕ → ℝ) (s : Finset (ℕ × ℕ)) : ℝ :=
  ∑ p ∈ s, x p

/-- **Block mean.** For counts `x` and a region `s`, `blockMean x s = blockSum x s / |s|`, with
`blockMean x ∅ = 0` (division by `0` is `0`).

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", the means `S_{A_k} / |A_{k-1,k}|`,
`S_R / |R|` and `S_A / |A|` in `GLR_{NB,m}`. -/
noncomputable def blockMean (x : ℕ × ℕ → ℝ) (s : Finset (ℕ × ℕ)) : ℝ :=
  blockSum x s / s.card

/-! ### Cardinalities and the partition -/

private theorem upperTriangle_succ (n : ℕ) :
    upperTriangle (n + 1) = upperTriangle n ∪ Icc 1 (n + 1) ×ˢ {n + 1} := by
  ext ⟨i, j⟩
  simp only [upperTriangle, mem_union, mem_filter, mem_product, mem_Icc, mem_singleton]
  constructor <;> intro h <;> omega

private theorem disjoint_upperTriangle_column (n : ℕ) :
    Disjoint (upperTriangle n) (Icc 1 (n + 1) ×ˢ {n + 1}) := by
  rw [Finset.disjoint_left]
  rintro ⟨i, j⟩ h h'
  simp only [upperTriangle, mem_filter, mem_product, mem_Icc, mem_singleton] at h h'
  omega

/-- **Size of the upper triangle.** `2 |upperTriangle n| = n (n + 1)`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", the cardinality `|A|`. -/
theorem two_mul_card_upperTriangle (n : ℕ) : 2 * (upperTriangle n).card = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [upperTriangle_succ, card_union_of_disjoint (disjoint_upperTriangle_column n),
      card_product, Nat.card_Icc, card_singleton]
    have : n + 1 + 1 - 1 = n + 1 := rfl
    rw [this]
    nlinarith

/-- **Size of the upper triangle, as a real number.** `|upperTriangle n| = n (n + 1) / 2`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", the cardinality `|A|`. -/
theorem card_upperTriangle (n : ℕ) :
    ((upperTriangle n).card : ℝ) = n * (n + 1) / 2 := by
  have h : (2 : ℝ) * (upperTriangle n).card = n * (n + 1) := by
    exact_mod_cast two_mul_card_upperTriangle n
  linarith

private theorem firstDomain_eq {n m : ℕ} (hmn : m ≤ n) : firstDomain n m = upperTriangle m := by
  ext ⟨i, j⟩
  simp only [firstDomain, upperTriangle, mem_filter, mem_product, mem_Icc]
  constructor <;> intro h <;> omega

/-- **Size of the first domain.** For a boundary `m ≤ n`, `|firstDomain n m| = m (m + 1) / 2`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", the cardinality `|A₀,₁|`. -/
theorem card_firstDomain {n m : ℕ} (hmn : m ≤ n) :
    ((firstDomain n m).card : ℝ) = m * (m + 1) / 2 := by
  rw [firstDomain_eq hmn, card_upperTriangle]

/-- **Size of the second domain.** For a boundary `m ≤ n`,
`|secondDomain n m| = (n - m) (n - m + 1) / 2`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", the cardinality `|A₁,₂|`. -/
theorem card_secondDomain {n m : ℕ} (hmn : m ≤ n) :
    ((secondDomain n m).card : ℝ) = (n - m) * (n - m + 1) / 2 := by
  have h : (secondDomain n m).card = (upperTriangle (n - m)).card := by
    refine card_nbij' (fun p => (p.1 - m, p.2 - m)) (fun p => (p.1 + m, p.2 + m)) ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ h
      simp only [secondDomain, upperTriangle, coe_filter, mem_filter, mem_product, mem_Icc,
        Set.mem_ofPred_eq] at h ⊢
      omega
    · rintro ⟨i, j⟩ h
      simp only [secondDomain, upperTriangle, coe_filter, mem_filter, mem_product, mem_Icc,
        Set.mem_ofPred_eq] at h ⊢
      omega
    · rintro ⟨i, j⟩ h
      simp only [secondDomain, upperTriangle, coe_filter, mem_filter, mem_product, mem_Icc,
        Set.mem_ofPred_eq] at h
      simp only [Prod.mk.injEq]
      omega
    · rintro ⟨i, j⟩ _
      simp
  rw [h, card_upperTriangle, Nat.cast_sub hmn]

private theorem crossRect_eq {n m : ℕ} (hmn : m ≤ n) :
    crossRect n m = Icc 1 m ×ˢ Icc (m + 1) n := by
  ext ⟨i, j⟩
  simp only [crossRect, upperTriangle, mem_filter, mem_product, mem_Icc]
  constructor <;> intro h <;> omega

/-- **Size of the inter-domain rectangle.** For a boundary `m ≤ n`, `|crossRect n m| = m (n - m)`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", the cardinality `|R|`. -/
theorem card_crossRect {n m : ℕ} (hmn : m ≤ n) :
    ((crossRect n m).card : ℝ) = m * (n - m) := by
  rw [crossRect_eq hmn, card_product, Nat.card_Icc, Nat.card_Icc]
  have : n + 1 - (m + 1) = n - m := by omega
  rw [this, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_sub hmn]

/-- **The boundary partitions the triangle.** For every `n` and `m`,
`upperTriangle n = firstDomain n m ∪ crossRect n m ∪ secondDomain n m`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", `A = A₀,₁ ∪ A₁,₂ ∪ R`. -/
theorem upperTriangle_eq_union (n m : ℕ) :
    upperTriangle n = firstDomain n m ∪ crossRect n m ∪ secondDomain n m := by
  ext ⟨i, j⟩
  simp only [upperTriangle, firstDomain, crossRect, secondDomain, mem_union, mem_filter,
    mem_product, mem_Icc]
  constructor <;> intro h <;> omega

/-- **The first domain and the rectangle are disjoint.** For every `n` and `m`, `firstDomain n m`
and `crossRect n m` are disjoint.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Modelling TADs organization", non-overlapping TADs and the rectangle `R`. -/
theorem disjoint_firstDomain_crossRect (n m : ℕ) :
    Disjoint (firstDomain n m) (crossRect n m) := by
  rw [Finset.disjoint_left]
  rintro ⟨i, j⟩ h h'
  simp only [firstDomain, crossRect, mem_filter] at h h'
  omega

/-- **The second domain is disjoint from the first domain and the rectangle.** For every `n` and
`m`, `secondDomain n m` is disjoint from `firstDomain n m ∪ crossRect n m`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Modelling TADs organization", non-overlapping TADs and the rectangle `R`. -/
theorem disjoint_union_secondDomain (n m : ℕ) :
    Disjoint (firstDomain n m ∪ crossRect n m) (secondDomain n m) := by
  rw [Finset.disjoint_left]
  rintro ⟨i, j⟩ h h'
  simp only [firstDomain, crossRect, secondDomain, upperTriangle, mem_union, mem_filter,
    mem_product, mem_Icc] at h h'
  omega

/-- **Additivity of block sums.** For counts `x` and every `n` and `m`,
`S_A = S_{A₁} + S_R + S_{A₂}`, where `S_s = blockSum x s` for the regions `A`, `A₀,₁`, `R` and
`A₁,₂`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", display of the block sums. -/
theorem blockSum_upperTriangle (x : ℕ × ℕ → ℝ) (n m : ℕ) :
    blockSum x (upperTriangle n) =
      blockSum x (firstDomain n m) + blockSum x (crossRect n m) +
        blockSum x (secondDomain n m) := by
  unfold blockSum
  rw [upperTriangle_eq_union n m, sum_union (disjoint_union_secondDomain n m),
    sum_union (disjoint_firstDomain_crossRect n m)]

/-- **Additivity of region sizes.** For every `n` and `m`,
`|A| = |A₀,₁| + |R| + |A₁,₂|`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", `A = A₀,₁ ∪ A₁,₂ ∪ R`. -/
theorem card_upperTriangle_eq_add (n m : ℕ) :
    ((upperTriangle n).card : ℝ) =
      (firstDomain n m).card + (crossRect n m).card + (secondDomain n m).card := by
  rw [upperTriangle_eq_union n m, card_union_of_disjoint (disjoint_union_secondDomain n m),
    card_union_of_disjoint (disjoint_firstDomain_crossRect n m)]
  push_cast
  ring

/-- **Size of the rows before a boundary.** For every `n` and `m`,
`|A₀,₁ ∪ R| = |A₀,₁| + |R|`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", Theorem 1, the cardinality
`|A₀,₁ ∪ R|`. -/
theorem card_firstDomain_union_crossRect (n m : ℕ) :
    ((firstDomain n m ∪ crossRect n m).card : ℝ) =
      (firstDomain n m).card + (crossRect n m).card := by
  rw [card_union_of_disjoint (disjoint_firstDomain_crossRect n m)]
  push_cast
  ring

private theorem card_pos_regions {n m : ℕ} (hm : 0 < m) (hmn : m < n) :
    (0 : ℝ) < (firstDomain n m).card ∧ (0 : ℝ) < (crossRect n m).card ∧
      (0 : ℝ) < (secondDomain n m).card := by
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast card_pos.mpr ⟨(1, 1), by
      simp only [firstDomain, upperTriangle, mem_filter, mem_product, mem_Icc]; omega⟩
  · exact_mod_cast card_pos.mpr ⟨(1, n), by
      simp only [crossRect, upperTriangle, mem_filter, mem_product, mem_Icc]; omega⟩
  · exact_mod_cast card_pos.mpr ⟨(n, n), by
      simp only [secondDomain, upperTriangle, mem_filter, mem_product, mem_Icc]; omega⟩

/-! ### The generalized likelihood-ratio statistic -/

/-- **Generalized likelihood-ratio statistic for a boundary.** For a size `r`, counts `x`, a
block size `n` and a boundary `m`, with `P(N, S) = nbProfileLogLik r N S`,
`glrStatistic r x n m = P(|A₀,₁|, S_{A₁}) + P(|A₁,₂|, S_{A₂}) + P(|R|, S_R) - P(|A|, S_A)`,
where `P(N, S) = S log ((S / N) / (r + S / N)) + r N log (r / (r + S / N))`, `log 0 = 0` and
division by `0` is `0`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", display of `GLR_{NB,m}`. -/
noncomputable def glrStatistic (r : ℝ) (x : ℕ × ℕ → ℝ) (n m : ℕ) : ℝ :=
  nbProfileLogLik r (firstDomain n m).card (blockSum x (firstDomain n m)) +
    nbProfileLogLik r (secondDomain n m).card (blockSum x (secondDomain n m)) +
    nbProfileLogLik r (crossRect n m).card (blockSum x (crossRect n m)) -
    nbProfileLogLik r (upperTriangle n).card (blockSum x (upperTriangle n))

/-- **The null likelihood factors over the regions.** For a size `r`, a mean `μ`, counts `k` and
every `n` and `m`, the likelihood of the common mean `μ` on `A` is the product of the likelihoods
of `μ` on `A₀,₁`, `A₁,₂` and `R`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", hypotheses `H₀` and `H₁`. -/
theorem nbLikelihood_upperTriangle (r μ : ℝ) (k : ℕ × ℕ → ℕ) (n m : ℕ) :
    nbLikelihood r μ (upperTriangle n) k =
      nbLikelihood r μ (firstDomain n m) k * nbLikelihood r μ (secondDomain n m) k *
        nbLikelihood r μ (crossRect n m) k := by
  unfold nbLikelihood
  rw [upperTriangle_eq_union n m, prod_union (disjoint_union_secondDomain n m),
    prod_union (disjoint_firstDomain_crossRect n m)]
  ring

/-- **Maximized null likelihood.** For a size `r > 0`, counts `k` and a block size `n`, the
likelihood of a common mean `μ ≥ 0` on `A` is largest at the block mean `S_A / |A|`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", display of `GLR_{NB,m}`. -/
theorem isGreatest_nullLikelihood {r : ℝ} (hr : 0 < r) (k : ℕ × ℕ → ℕ) (n : ℕ) :
    IsGreatest ((fun μ => nbLikelihood r μ (upperTriangle n) k) '' Set.Ici 0)
      (nbLikelihood r (blockMean (fun p => (k p : ℝ)) (upperTriangle n)) (upperTriangle n) k) := by
  refine ⟨⟨_, div_nonneg (sum_nonneg fun p _ => Nat.cast_nonneg (k p)) (Nat.cast_nonneg _),
    rfl⟩, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact nbLikelihood_le_mean hr hμ _ k

private theorem nbLikelihood_nonneg {r μ : ℝ} (hr : 0 < r) (hμ : 0 ≤ μ) (s : Finset (ℕ × ℕ))
    (k : ℕ × ℕ → ℕ) : 0 ≤ nbLikelihood r μ s k :=
  prod_nonneg fun p _ => ProbabilityTheory.negBinomialReal_nonneg hr hμ (k p)

private theorem blockMean_nonneg (k : ℕ × ℕ → ℕ) (s : Finset (ℕ × ℕ)) :
    0 ≤ blockMean (fun p => (k p : ℝ)) s :=
  div_nonneg (sum_nonneg fun p _ => Nat.cast_nonneg (k p)) (Nat.cast_nonneg _)

/-- **Maximized alternative likelihood.** For a size `r > 0`, counts `k` and every `n` and `m`,
the likelihood of block means `μ₁, μ₂, μ₀ ≥ 0` on `A₀,₁`, `A₁,₂` and `R` is largest at the block
means `S_{A₁} / |A₀,₁|`, `S_{A₂} / |A₁,₂|` and `S_R / |R|`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", display of `GLR_{NB,m}`. -/
theorem isGreatest_altLikelihood {r : ℝ} (hr : 0 < r) (k : ℕ × ℕ → ℕ) (n m : ℕ) :
    IsGreatest {L | ∃ μ₁ μ₂ μ₀ : ℝ, 0 ≤ μ₁ ∧ 0 ≤ μ₂ ∧ 0 ≤ μ₀ ∧
        L = nbLikelihood r μ₁ (firstDomain n m) k * nbLikelihood r μ₂ (secondDomain n m) k *
          nbLikelihood r μ₀ (crossRect n m) k}
      (nbLikelihood r (blockMean (fun p => (k p : ℝ)) (firstDomain n m)) (firstDomain n m) k *
        nbLikelihood r (blockMean (fun p => (k p : ℝ)) (secondDomain n m)) (secondDomain n m) k *
        nbLikelihood r (blockMean (fun p => (k p : ℝ)) (crossRect n m)) (crossRect n m) k) := by
  refine ⟨⟨_, _, _, blockMean_nonneg k _, blockMean_nonneg k _, blockMean_nonneg k _, rfl⟩, ?_⟩
  rintro _ ⟨μ₁, μ₂, μ₀, h₁, h₂, h₀, rfl⟩
  have e₁ := nbLikelihood_le_mean hr h₁ (firstDomain n m) k
  have e₂ := nbLikelihood_le_mean hr h₂ (secondDomain n m) k
  have e₀ := nbLikelihood_le_mean hr h₀ (crossRect n m) k
  exact mul_le_mul (mul_le_mul e₁ e₂ (nbLikelihood_nonneg hr h₂ _ k)
    (nbLikelihood_nonneg hr (blockMean_nonneg k _) _ k)) e₀ (nbLikelihood_nonneg hr h₀ _ k)
    (mul_nonneg (nbLikelihood_nonneg hr (blockMean_nonneg k _) _ k)
      (nbLikelihood_nonneg hr (blockMean_nonneg k _) _ k))

/-- **The statistic is a log-likelihood ratio.** For a size `r > 0`, counts `k` and every `n` and
`m`, `GLR_{NB,m}` of the counts is `log` of the alternative likelihood at the block means of
`A₀,₁`, `A₁,₂` and `R` minus `log` of the null likelihood at the block mean of `A`; these are
the maximized likelihoods (`isGreatest_altLikelihood`, `isGreatest_nullLikelihood`).

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", display of `GLR_{NB,m}`. -/
theorem glrStatistic_eq_log_div {r : ℝ} (hr : 0 < r) (k : ℕ × ℕ → ℕ) (n m : ℕ) :
    glrStatistic r (fun p => (k p : ℝ)) n m =
      log (nbLikelihood r (blockMean (fun p => (k p : ℝ)) (firstDomain n m)) (firstDomain n m) k *
        nbLikelihood r (blockMean (fun p => (k p : ℝ)) (secondDomain n m)) (secondDomain n m) k *
        nbLikelihood r (blockMean (fun p => (k p : ℝ)) (crossRect n m)) (crossRect n m) k) -
      log (nbLikelihood r (blockMean (fun p => (k p : ℝ)) (upperTriangle n)) (upperTriangle n)
        k) := by
  have hl : ∀ s : Finset (ℕ × ℕ), log (nbLikelihood r (blockMean (fun p => (k p : ℝ)) s) s k) =
      ∑ p ∈ s, log ((ascPochhammer ℝ (k p)).eval r / (k p).factorial) +
        nbProfileLogLik r s.card (blockSum (fun p => (k p : ℝ)) s) :=
    fun s => log_nbLikelihood_mean hr s k
  have hp : ∀ s : Finset (ℕ × ℕ), nbLikelihood r (blockMean (fun p => (k p : ℝ)) s) s k ≠ 0 :=
    fun s => (nbLikelihood_mean_pos hr s k).ne'
  have hc := blockSum_upperTriangle
    (fun p => log ((ascPochhammer ℝ (k p)).eval r / (k p).factorial)) n m
  unfold blockSum at hc
  rw [log_mul (mul_ne_zero (hp _) (hp _)) (hp _), log_mul (hp _) (hp _), hl, hl, hl, hl, hc]
  unfold glrStatistic
  ring

/-- **The statistic is nonnegative.** For a size `r > 0`, nonnegative counts `x` and a boundary
`0 < m < n`, `0 ≤ GLR_{NB,m}`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", display of `GLR_{NB,m}`. -/
theorem glrStatistic_nonneg {r : ℝ} (hr : 0 < r) {x : ℕ × ℕ → ℝ} (hx : ∀ p, 0 ≤ x p) {n m : ℕ}
    (hm : 0 < m) (hmn : m < n) : 0 ≤ glrStatistic r x n m := by
  obtain ⟨ha, hc, hb⟩ := card_pos_regions hm hmn
  have hS := blockSum_upperTriangle x n m
  have hN := card_upperTriangle_eq_add n m
  have h1 : 0 ≤ blockSum x (firstDomain n m) := sum_nonneg fun p _ => hx p
  have h0 : 0 ≤ blockSum x (crossRect n m) := sum_nonneg fun p _ => hx p
  have h2 : 0 ≤ blockSum x (secondDomain n m) := sum_nonneg fun p _ => hx p
  have i1 := nbProfileLogLik_add_le hr ha hc h1 h0
  have i2 := nbProfileLogLik_add_le hr (add_pos ha hc) hb (add_nonneg h1 h0) h2
  unfold glrStatistic
  rw [hS, hN]
  linarith

/-! ### The scan statistic -/

/-- **Scan statistic for a boundary.** For counts `x`, a block size `n`, a boundary `m` and a
null variance `σ2`, with `a = |A₀,₁|`, `a' = |A₀,₁ ∪ R|`, `N = |A|`, `S₁ = S_{A₁}`,
`T = S_{A₁ ∪ R} = S_{A₁} + S_R` and `S = S_A`,
`scanStatistic x n m σ2 = (1 / (2σ2)) (C₁ + C₂)` with
`C₁ = (S₁ - (a/a') T)² / (a (1 - a/a'))` and `C₂ = (T - (a'/N) S)² / (a' (1 - a'/N))`, with
division by `0` read as `0`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", Theorem 1, display (1). -/
noncomputable def scanStatistic (x : ℕ × ℕ → ℝ) (n m : ℕ) (σ2 : ℝ) : ℝ :=
  1 / (2 * σ2) *
    ((blockSum x (firstDomain n m) -
          ((firstDomain n m).card : ℝ) / (firstDomain n m ∪ crossRect n m).card *
            (blockSum x (firstDomain n m) + blockSum x (crossRect n m))) ^ 2 /
        ((firstDomain n m).card *
          (1 - ((firstDomain n m).card : ℝ) / (firstDomain n m ∪ crossRect n m).card)) +
      (blockSum x (firstDomain n m) + blockSum x (crossRect n m) -
          ((firstDomain n m ∪ crossRect n m).card : ℝ) / (upperTriangle n).card *
            blockSum x (upperTriangle n)) ^ 2 /
        ((firstDomain n m ∪ crossRect n m).card *
          (1 - ((firstDomain n m ∪ crossRect n m).card : ℝ) / (upperTriangle n).card)))

/-- **The scan statistic is a between-block sum of squares.** For counts `x`, a boundary
`0 < m < n` and every `σ2`,
`Z_m = (S_{A₁}²/|A₀,₁| + S_R²/|R| + S_{A₂}²/|A₁,₂| - S_A²/|A|) / (2σ2)`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", Theorem 1, display (1). -/
theorem scanStatistic_eq (x : ℕ × ℕ → ℝ) {n m : ℕ} (hm : 0 < m) (hmn : m < n) (σ2 : ℝ) :
    scanStatistic x n m σ2 =
      (blockSum x (firstDomain n m) ^ 2 / (firstDomain n m).card +
        blockSum x (crossRect n m) ^ 2 / (crossRect n m).card +
        blockSum x (secondDomain n m) ^ 2 / (secondDomain n m).card -
        blockSum x (upperTriangle n) ^ 2 / (upperTriangle n).card) / (2 * σ2) := by
  obtain ⟨ha, hc, hb⟩ := card_pos_regions hm hmn
  unfold scanStatistic
  rw [card_firstDomain_union_crossRect, card_upperTriangle_eq_add n m,
    blockSum_upperTriangle x n m]
  generalize ((firstDomain n m).card : ℝ) = a at ha ⊢
  generalize ((crossRect n m).card : ℝ) = c at hc ⊢
  generalize ((secondDomain n m).card : ℝ) = b at hb ⊢
  generalize blockSum x (firstDomain n m) = S₁
  generalize blockSum x (crossRect n m) = S₀
  generalize blockSum x (secondDomain n m) = S₂
  have e₁ : 1 - a / (a + c) = c / (a + c) := by field_simp; ring
  have e₂ : 1 - (a + c) / (a + c + b) = b / (a + c + b) := by field_simp; ring
  rw [e₁, e₂]
  rcases eq_or_ne σ2 0 with h | h
  · simp [h]
  · field_simp
    ring

/-- **The scan statistic is nonnegative.** For counts `x`, every `n` and `m` and a null variance
`σ2 ≥ 0`, `0 ≤ Z_m`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", Theorem 1, display (1). -/
theorem scanStatistic_nonneg (x : ℕ × ℕ → ℝ) (n m : ℕ) {σ2 : ℝ} (hσ : 0 ≤ σ2) :
    0 ≤ scanStatistic x n m σ2 := by
  have hu : (firstDomain n m).card ≤ (firstDomain n m ∪ crossRect n m).card :=
    card_le_card subset_union_left
  have hA : (firstDomain n m ∪ crossRect n m).card ≤ (upperTriangle n).card := by
    refine card_le_card ?_
    rw [upperTriangle_eq_union n m]
    exact subset_union_left
  have f₁ : ((firstDomain n m).card : ℝ) / (firstDomain n m ∪ crossRect n m).card ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hu) (Nat.cast_nonneg _)
  have f₂ : ((firstDomain n m ∪ crossRect n m).card : ℝ) / (upperTriangle n).card ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hA) (Nat.cast_nonneg _)
  unfold scanStatistic
  refine mul_nonneg (by positivity) (add_nonneg ?_ ?_)
  · exact div_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  · exact div_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (by linarith))

/-- **Maximal scan statistic.** For counts `x`, a block size `n`, a minimal domain size `ξ` and a
null variance `σ2`, `maxScanStatistic x n ξ σ2` is the supremum of `Z_m` over
`ξ < m ≤ n - ξ` (natural subtraction); an empty range gives `0` (`Real.sSup_empty`).

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", Definition 1, display (2). -/
noncomputable def maxScanStatistic (x : ℕ × ℕ → ℝ) (n ξ : ℕ) (σ2 : ℝ) : ℝ :=
  sSup ((fun m => scanStatistic x n m σ2) '' Set.Ioc ξ (n - ξ))

/-- **Each scan value is at most the maximum.** For counts `x`, a null variance `σ2` and a
boundary `m` with `ξ < m ≤ n - ξ`, `Z_m ≤ Z̃`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", Definition 1, display (2). -/
theorem scanStatistic_le_maxScanStatistic (x : ℕ × ℕ → ℝ) {n ξ m : ℕ}
    (hm : m ∈ Set.Ioc ξ (n - ξ)) (σ2 : ℝ) :
    scanStatistic x n m σ2 ≤ maxScanStatistic x n ξ σ2 :=
  le_csSup ((Set.finite_Ioc ξ (n - ξ)).image _).bddAbove ⟨m, hm, rfl⟩

/-- **The maximum is attained.** For counts `x`, a null variance `σ2` and `ξ < n - ξ`, some
boundary `m` with `ξ < m ≤ n - ξ` has `Z_m = Z̃`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", Definition 1, display (2). -/
theorem exists_scanStatistic_eq_maxScanStatistic (x : ℕ × ℕ → ℝ) {n ξ : ℕ} (h : ξ < n - ξ)
    (σ2 : ℝ) : ∃ m ∈ Set.Ioc ξ (n - ξ), scanStatistic x n m σ2 = maxScanStatistic x n ξ σ2 := by
  have hne : ((fun m => scanStatistic x n m σ2) '' Set.Ioc ξ (n - ξ)).Nonempty :=
    ⟨_, n - ξ, ⟨h, le_rfl⟩, rfl⟩
  obtain ⟨m, hm, he⟩ := hne.csSup_mem ((Set.finite_Ioc ξ (n - ξ)).image _)
  exact ⟨m, hm, he⟩

/-! ### Limits of the weights -/

/-- If `m n / n` tends to an interior fraction, eventually `0 < m n < n`. -/
theorem eventually_bounds {m : ℕ → ℕ} {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 t)) :
    ∀ᶠ n in atTop, 0 < m n ∧ m n < n := by
  filter_upwards [hm.eventually (lt_mem_nhds ht₀), hm.eventually (gt_mem_nhds ht₁),
    eventually_gt_atTop 0] with n h0 h1 hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (m n) with h | h
    · simp [h] at h0
    · exact h
  · exact_mod_cast (div_lt_one hn').mp h1

/-- If `m n / n → t` with `0 < t < 1`, the number of entries in the first domain divided by `n²`
tends to `t² / 2`. -/
theorem tendsto_card_firstDomain_div_sq {m : ℕ → ℕ} {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ => ((firstDomain n (m n)).card : ℝ) / (n : ℝ) ^ 2) atTop
      (𝓝 (t ^ 2 / 2)) := by
  have hv := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h := (hm.mul (hm.add hv)).div_const 2
  have e : t * (t + 0) / 2 = t ^ 2 / 2 := by ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_bounds ht₀ ht₁ hm] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt hn.2
  rw [card_firstDomain hn.2.le]
  field_simp

/-- If `m n / n → t` with `0 < t < 1`, the number of entries in the cross rectangle divided by `n²`
tends to `t (1 - t)`. -/
theorem tendsto_card_crossRect_div_sq {m : ℕ → ℕ} {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ => ((crossRect n (m n)).card : ℝ) / (n : ℝ) ^ 2) atTop
      (𝓝 (t * (1 - t))) := by
  have h := hm.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hm)
  refine h.congr' ?_
  filter_upwards [eventually_bounds ht₀ ht₁ hm] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt hn.2
  rw [card_crossRect hn.2.le]
  field_simp

private theorem tendsto_card_upperTriangle_div_sq :
    Tendsto (fun n : ℕ => ((upperTriangle n).card : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 (1 / 2)) := by
  have hv := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h := (tendsto_const_nhds (x := (1 : ℝ)).add hv).div_const 2
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [card_upperTriangle]
  field_simp

private theorem tendsto_card_rows_div_sq {m : ℕ → ℕ} {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ => ((firstDomain n (m n) ∪ crossRect n (m n)).card : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 (t ^ 2 / 2 + t * (1 - t))) := by
  refine ((tendsto_card_firstDomain_div_sq ht₀ ht₁ hm).add
    (tendsto_card_crossRect_div_sq ht₀ ht₁ hm)).congr' (Eventually.of_forall fun n => ?_)
  simp only [card_firstDomain_union_crossRect, add_div]

/-- **Limit of the first weight.** For boundaries `m n` with `m n / n → t` and `0 < t < 1`,
`|A₀,₁| / |A₀,₁ ∪ R| → t / (2 - t)`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", Theorem 2, the weight `t / (2 - t)` in
`g_t`. -/
theorem tendsto_firstShare {m : ℕ → ℕ} {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ => ((firstDomain n (m n)).card : ℝ) /
      (firstDomain n (m n) ∪ crossRect n (m n)).card) atTop (𝓝 (t / (2 - t))) := by
  have hd : t ^ 2 / 2 + t * (1 - t) ≠ 0 := by nlinarith
  have h := (tendsto_card_firstDomain_div_sq ht₀ ht₁ hm).div
    (tendsto_card_rows_div_sq ht₀ ht₁ hm) hd
  have e : t ^ 2 / 2 / (t ^ 2 / 2 + t * (1 - t)) = t / (2 - t) := by
    have : (2 : ℝ) - t ≠ 0 := by linarith
    field_simp
    ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (n : ℝ) ^ 2 ≠ 0 := by positivity
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ hn0]

/-- **Limit of the second weight.** For boundaries `m n` with `m n / n → t` and `0 < t < 1`,
`|A₀,₁ ∪ R| / |A| → t (2 - t)`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", Theorem 2, the weight `t (2 - t)` in
`g_t`. -/
theorem tendsto_rowShare {m : ℕ → ℕ} {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ => ((firstDomain n (m n) ∪ crossRect n (m n)).card : ℝ) /
      (upperTriangle n).card) atTop (𝓝 (t * (2 - t))) := by
  have h := (tendsto_card_rows_div_sq ht₀ ht₁ hm).div tendsto_card_upperTriangle_div_sq
    (by norm_num)
  have e : (t ^ 2 / 2 + t * (1 - t)) / (1 / 2) = t * (2 - t) := by ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (n : ℝ) ^ 2 ≠ 0 := by positivity
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ hn0]

/-- **Limit of the first variance factor.** For boundaries `m n` with `m n / n → t` and
`0 < t < 1`, `|A₀,₁| (1 - |A₀,₁| / |A₀,₁ ∪ R|) / (n² / 2) → 2 t² (1 - t) / (2 - t)`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", Theorem 2, the denominator
`2 t² (1 - t) / (2 - t)` in `g_t`. -/
theorem tendsto_firstVarianceFactor {m : ℕ → ℕ} {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ => ((firstDomain n (m n)).card : ℝ) *
      (1 - ((firstDomain n (m n)).card : ℝ) / (firstDomain n (m n) ∪ crossRect n (m n)).card) /
        ((n : ℝ) ^ 2 / 2)) atTop (𝓝 (2 * t ^ 2 * (1 - t) / (2 - t))) := by
  have h := ((tendsto_card_firstDomain_div_sq ht₀ ht₁ hm).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_firstShare ht₀ ht₁ hm))).const_mul 2
  have e : 2 * (t ^ 2 / 2 * (1 - t / (2 - t))) = 2 * t ^ 2 * (1 - t) / (2 - t) := by
    have : (2 : ℝ) - t ≠ 0 := by linarith
    field_simp
    ring
  rw [e] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  ring

/-- **Limit of the second variance factor.** For boundaries `m n` with `m n / n → t` and
`0 < t < 1`, `|A₀,₁ ∪ R| (1 - |A₀,₁ ∪ R| / |A|) / (n² / 2) → t (1 - t)² (2 - t)`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", Theorem 2, the denominator
`t (1 - t)² (2 - t)` in `g_t`. -/
theorem tendsto_rowVarianceFactor {m : ℕ → ℕ} {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ => ((firstDomain n (m n) ∪ crossRect n (m n)).card : ℝ) *
      (1 - ((firstDomain n (m n) ∪ crossRect n (m n)).card : ℝ) / (upperTriangle n).card) /
        ((n : ℝ) ^ 2 / 2)) atTop (𝓝 (t * (1 - t) ^ 2 * (2 - t))) := by
  have h := ((tendsto_card_rows_div_sq ht₀ ht₁ hm).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_rowShare ht₀ ht₁ hm))).const_mul 2
  have e : 2 * ((t ^ 2 / 2 + t * (1 - t)) * (1 - t * (2 - t))) = t * (1 - t) ^ 2 * (2 - t) := by
    ring
  rw [e] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  ring

/-! ### The limiting functional -/

/-- **Unit upper triangle.** `limitTriangle = {(s, s') : 0 ≤ s ≤ s' ≤ 1}`, the region `B`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", Theorem 2, the region `B`. -/
def limitTriangle : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1}

/-- **Limiting first domain.** For `t`, `limitFirstDomain t = {(s, s') : 0 ≤ s ≤ s' ≤ t}`, the
region `Ã₁`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", Theorem 2, the region `Ã₁`. -/
def limitFirstDomain (t : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ t}

/-- **Limiting second domain.** For `t`, `limitSecondDomain t = {(s, s') : t ≤ s ≤ s' ≤ 1}`, the
region `Ã₂`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", Theorem 2, the region `Ã₂`. -/
def limitSecondDomain (t : ℝ) : Set (ℝ × ℝ) :=
  {p | t ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1}

/-- **Limiting rectangle.** For `t`,
`limitCrossRect t = (limitTriangle \ limitFirstDomain t) \ limitSecondDomain t`, the region
`R̃ = B - Ã₁ - Ã₂`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", Theorem 2, the region `R̃`. -/
def limitCrossRect (t : ℝ) : Set (ℝ × ℝ) :=
  (limitTriangle \ limitFirstDomain t) \ limitSecondDomain t

/-- **Limiting scan functional.** For a set function `G` and `t`, with `G₁ = G Ã₁`,
`G₁R = G (Ã₁ ∪ R̃)` and `G_B = G B`,
`limitScan G t = (G₁ - t/(2-t) G₁R)² / (2t²(1-t)/(2-t)) + (G₁R - t(2-t) G_B)² / (t(1-t)²(2-t))`,
with division by `0` read as `0`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", Theorem 2, display of `g_t`. -/
noncomputable def limitScan (G : Set (ℝ × ℝ) → ℝ) (t : ℝ) : ℝ :=
  (G (limitFirstDomain t) - t / (2 - t) * G (limitFirstDomain t ∪ limitCrossRect t)) ^ 2 /
      (2 * t ^ 2 * (1 - t) / (2 - t)) +
    (G (limitFirstDomain t ∪ limitCrossRect t) - t * (2 - t) * G limitTriangle) ^ 2 /
      (t * (1 - t) ^ 2 * (2 - t))

end Domains.Biology.Omics.HiCTADBoundaryScan
