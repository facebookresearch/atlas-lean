/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProportionalStratification

/-!
# Refining a stratification

Let `S` and `S'` be finite stratifications of a probability measure `μ` (`Stratification`), and
suppose that `S'` refines `S`: every cell of `S'` lies inside a cell of `S`. Then the
within-stratum variance (`withinVariance`) of a square-integrable function under `S'` is at most
its within-stratum variance under `S`, and so the proportional stratified estimator built on `S'`
has variance at most that of the estimator built on `S`, for every sample size `n` at which both
proportional allocations are integral (`withinVariance_le_of_refines`).

## Implementation notes

For a cell `C` of `S`, the cells of `S'` inside `C` form a stratification of the law of `μ`
conditioned on `C`, since the other cells of `S'` lie in cells of `S` disjoint from `C`.
Conditioning first on `C` and then on a cell of `S'` inside it is conditioning on that cell
(`cond_cond_eq_cond_inter`). The law of total variance for this stratification
(`variance_eq_within_add_between`) bounds the variance on `C` below by the weighted variances on
the finer cells, because its between-strata term is a weighted sum of squares. Summing over the
cells of `S`, weighted by their probabilities, gives the comparison of within-stratum variances,
and `variance_proportional` turns it into the comparison of the estimators' variances.

When `S` has a single cell, the comparison is that of the stratified estimator with the plain
Monte Carlo mean, `variance_le_plainMean`.

## References

* A. B. Owen, *Monte Carlo Theory, Methods and Examples*, 2013, chapter 8 "Variance reduction", §8.4
  (formulas (8.9), (8.13)–(8.14)) (not read; unverified), for the case of a single coarse cell.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace MathlibExt.Probability.Stratification

variable {α J K : Type*} [MeasurableSpace α] [Fintype J] [Fintype K]
variable {μ : Measure α} [IsProbabilityMeasure μ]

-- The cells of `S'` inside the cell `j` of `S` stratify the law of `μ` conditioned on that cell.
private def induced [DecidableEq J] (S : Stratification μ J) (S' : Stratification μ K)
    (ρ : K → J) (hρ : ∀ k, S'.cell k ⊆ S.cell (ρ k)) (j : J) :
    Stratification μ[|S.cell j] {k // ρ k = j} where
  cell k := S'.cell k
  measurableSet_cell k := S'.measurableSet_cell k
  disjoint k l hkl := S'.disjoint fun h => hkl (Subtype.ext h)
  covers := by
    refine Measure.ae_smul_measure ?_ _
    rw [ae_restrict_iff' (S.measurableSet_cell j)]
    filter_upwards [S'.covers] with x hx hxj
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    have hkj : ρ k = j := by
      by_contra h
      exact Set.disjoint_left.mp (S.disjoint h) (hρ k hk) hxj
    exact Set.mem_iUnion.mpr ⟨⟨k, hkj⟩, hk⟩
  mass_ne_zero k := by
    have hsub : S'.cell k ⊆ S.cell j := by
      have h := hρ k
      rwa [k.2] at h
    change μ[|S.cell j] (S'.cell k) ≠ 0
    rw [cond_apply (S.measurableSet_cell j), Set.inter_eq_right.mpr hsub]
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) (S'.mass_ne_zero k)

/-- **Refining a stratification does not increase the within-stratum variance.** Let $\mu$ be a
probability measure, and let $(C_j)_{j \in J}$ and $(C'_k)_{k \in K}$ be finite stratifications of
$\mu$: measurable, pairwise disjoint sets of positive probability covering the space up to a null
set. Suppose that the second refines the first, through a map $\rho : K \to J$ with
$C'_k \subseteq C_{\rho(k)}$ for every $k$. Let $f$ be a square-integrable real function, and
write $\mu_C$ for $\mu$ conditioned on a set $C$. Then:

1. $\sum_k \mu(C'_k) \operatorname{Var}_{\mu_{C'_k}}(f) \le \sum_j \mu(C_j)
   \operatorname{Var}_{\mu_{C_j}}(f)$;
2. let $n > 0$ and let $m_j$ and $m'_k$ be integers with $m_j = n\,\mu(C_j)$ and
   $m'_k = n\,\mu(C'_k)$. Draw $m_j$ samples $X_{j1}, \dots, X_{jm_j}$ from each $\mu_{C_j}$,
   all independent within and across cells, and form the stratified estimator
   $\sum_j \mu(C_j)\, \frac{1}{m_j} \sum_i f(X_{ji})$; form the estimator of the second
   stratification in the same way from $m'_k$ independent samples from each $\mu_{C'_k}$. Then
   the variance of the second estimator is at most that of the first.

Source: derived here, except for the case where the first stratification has a single cell,
which is A. B. Owen, *Monte Carlo Theory, Methods and Examples*, 2013, chapter 8 "Variance
reduction", §8.4 (formulas (8.9), (8.13)–(8.14)) (not read; unverified). -/
theorem withinVariance_le_of_refines (S : Stratification μ J) (S' : Stratification μ K)
    (ρ : K → J) (hρ : ∀ k, S'.cell k ⊆ S.cell (ρ k)) {f : α → ℝ} (hf : MemLp f 2 μ) :
    S'.withinVariance f ≤ S.withinVariance f ∧
      ∀ {n : ℕ} {m : J → ℕ} {m' : K → ℕ}, 0 < n → (∀ j, (m j : ℝ) = n * S.weight j) →
        (∀ k, (m' k : ℝ) = n * S'.weight k) →
        Var[S'.estimator f m'; S'.sampleLaw m'] ≤ Var[S.estimator f m; S.sampleLaw m] := by
  classical
  have hw (j : J) : 0 < S.weight j :=
    ENNReal.toReal_pos (S.mass_ne_zero j) (measure_ne_top _ _)
  -- Within one cell of `S`, the finer cells carry at most its weighted variance.
  have hcell (j : J) : ∑ k : {k // ρ k = j}, S'.weight k * Var[f; μ[|S'.cell k]] ≤
      S.weight j * Var[f; μ[|S.cell j]] := by
    have : IsProbabilityMeasure μ[|S.cell j] := cond_isProbabilityMeasure (S.mass_ne_zero j)
    have hwj : S.weight j ≠ 0 := (hw j).ne'
    let T := induced S S' ρ hρ j
    have htot := T.variance_eq_within_add_between (S.memLp_cond hf j)
    have hbet : 0 ≤ ∑ k, T.weight k * ((μ[|S.cell j][|T.cell k])[f] - (μ[|S.cell j])[f]) ^ 2 :=
      Finset.sum_nonneg fun k _ => mul_nonneg measureReal_nonneg (sq_nonneg _)
    have hT : T.withinVariance f =
        ∑ k : {k // ρ k = j}, S'.weight k / S.weight j * Var[f; μ[|S'.cell k]] := by
      rw [Stratification.withinVariance]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsub : S.cell j ∩ S'.cell k = S'.cell k := by
        have h := hρ k
        rw [k.2] at h
        exact Set.inter_eq_right.mpr h
      have hcc : μ[|S.cell j][|T.cell k] = μ[|S'.cell k] := by
        change μ[|S.cell j][|S'.cell k] = _
        rw [cond_cond_eq_cond_inter (S.measurableSet_cell j) (S'.measurableSet_cell k) μ, hsub]
      have hwt : T.weight k = S'.weight k / S.weight j := by
        change (μ[|S.cell j]).real (S'.cell k) = μ.real (S'.cell k) / μ.real (S.cell j)
        rw [measureReal_def, cond_apply (S.measurableSet_cell j), hsub, ENNReal.toReal_mul,
          ENNReal.toReal_inv, measureReal_def, measureReal_def, div_eq_inv_mul]
      rw [hcc, hwt]
    rw [hT] at htot
    have hle : ∑ k : {k // ρ k = j}, S'.weight k / S.weight j * Var[f; μ[|S'.cell k]] ≤
        Var[f; μ[|S.cell j]] := by linarith
    calc ∑ k : {k // ρ k = j}, S'.weight k * Var[f; μ[|S'.cell k]]
        = S.weight j * ∑ k : {k // ρ k = j}, S'.weight k / S.weight j * Var[f; μ[|S'.cell k]] := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          field_simp
      _ ≤ S.weight j * Var[f; μ[|S.cell j]] := mul_le_mul_of_nonneg_left hle (hw j).le
  -- Summing over the cells of `S`.
  have hwithin : S'.withinVariance f ≤ S.withinVariance f := by
    rw [Stratification.withinVariance, Stratification.withinVariance,
      ← Fintype.sum_fiberwise ρ (fun k => S'.weight k * Var[f; μ[|S'.cell k]])]
    exact Finset.sum_le_sum fun j _ => hcell j
  refine ⟨hwithin, fun hn hm hm' => ?_⟩
  rw [S'.variance_proportional hf hn hm', S.variance_proportional hf hn hm]
  exact div_le_div_of_nonneg_right hwithin (Nat.cast_nonneg _)

end MathlibExt.Probability.Stratification
