/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Independence.Integration

/-!
# Expected squared norm of a linear combination of independent random vectors

For a finite independent family of square-integrable vectors on a probability space with values
in a real Hilbert space with its Borel $\sigma$-algebra, a uniform bound on the second moments and
a uniform bound on the squared norms of the means give a bound on the expected squared norm of
any real linear combination. The argument separates the diagonal terms from the terms that factor
by independence, and uses finite-sum Cauchy–Schwarz on the means.

## References

* Daniele Micciancio and Oded Regev, *Worst-Case to Average-Case Reductions Based on Gaussian
  Measures*, SIAM Journal on Computing 37(1), 267–302, 2007, §2, Lemma 2.11.
  https://doi.org/10.1137/S0097539705447360
-/

public section

open MeasureTheory
open scoped BigOperators InnerProductSpace

namespace ProbabilityTheory

/-- **Expected squared norm of a linear combination of independent random vectors.**
Let $(X_i)_{i\in\iota}$ be a finite independent family of square-integrable random vectors on
$(\Omega,\mu)$, where $\mu$ is a probability measure and the vectors take values in a real Hilbert
space equipped with its Borel $\sigma$-algebra. If $\mathbb E\|X_i\|^2\le l$ and
$\|\mathbb E X_i\|^2\le\varepsilon$ for every $i$, then for all real coefficients $z_i$,
$\mathbb E\|\sum_i z_iX_i\|^2\le(l+\varepsilon\,|\iota|)\sum_i z_i^2$.
Expectations are Bochner integrals. Both sides are zero for an empty index type, with no sign
condition on $l$ or $\varepsilon$ in that case.

This is Micciancio and Regev, *Worst-Case to Average-Case Reductions Based on Gaussian Measures*,
§2, Lemma 2.11, with a real Hilbert space in place of a finite-dimensional Euclidean space. -/
theorem integral_norm_sq_sum_smul_le {ι Ω E : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] {X : ι → Ω → E}
    (hX : ∀ i, MemLp (X i) 2 μ) (hIndep : iIndepFun X μ) (z : ι → ℝ) {l ε : ℝ}
    (hSecond : ∀ i, (∫ ω, ‖X i ω‖ ^ 2 ∂μ) ≤ l)
    (hMean : ∀ i, ‖∫ ω, X i ω ∂μ‖ ^ 2 ≤ ε) :
    (∫ ω, ‖∑ i, z i • X i ω‖ ^ 2 ∂μ) ≤ (l + ε * Fintype.card ι) * ∑ i, z i ^ 2 := by
  classical
  let Y (i : ι) (ω : Ω) : E := z i • X i ω
  let m (i : ι) : E := ∫ ω, X i ω ∂μ
  let B : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have hB (x y : E) : B x y = ⟪x, y⟫_ℝ := rfl
  have hY (i : ι) : MemLp (Y i) 2 μ := (hX i).const_smul (z i)
  have hInt (i : ι) : Integrable (Y i) μ := (hY i).integrable (by norm_num)
  have hYmean (i : ι) : (∫ ω, Y i ω ∂μ) = z i • m i := integral_smul (z i) (X i)
  have hPair {i j : ι} (hij : i ≠ j) : IndepFun (Y i) (Y j) μ :=
    (hIndep.indepFun hij).comp (by fun_prop) (by fun_prop)
  have hInner (i j : ι) : Integrable (fun ω ↦ ⟪Y i ω, Y j ω⟫_ℝ) μ := by
    by_cases hij : i = j
    · subst j
      simpa only [real_inner_self_eq_norm_sq] using (hY i).norm.integrable_sq
    · simpa only [hB] using (hPair hij).integrable_bilin (hInt i) (hInt j) B
  have hTerm (i j : ι) :
      (∫ ω, ⟪Y i ω, Y j ω⟫_ℝ ∂μ) ≤
        (if i = j then l * z i ^ 2 else 0) + ⟪z i • m i, z j • m j⟫_ℝ := by
    by_cases hij : i = j
    · subst j
      simp only [ite_true, real_inner_self_eq_norm_sq]
      have hdiag : (∫ ω, ‖Y i ω‖ ^ 2 ∂μ) = z i ^ 2 * (∫ ω, ‖X i ω‖ ^ 2 ∂μ) := by
        simp only [Y, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, integral_const_mul]
      rw [hdiag]
      calc
        _ ≤ z i ^ 2 * l := mul_le_mul_of_nonneg_left (hSecond i) (sq_nonneg _)
        _ ≤ _ := by rw [mul_comm (z i ^ 2) l]; exact le_add_of_nonneg_right (sq_nonneg _)
    · have hfactor := (hPair hij).integral_bilin (hInt i) (hInt j) B
      simpa only [ite_eq_right hij, zero_add, hB, hYmean] using hfactor.le
  have hExpand : (∫ ω, ‖∑ i, Y i ω‖ ^ 2 ∂μ) = ∑ i, ∑ j, ∫ ω, ⟪Y i ω, Y j ω⟫_ℝ ∂μ := by
    simp_rw [← real_inner_self_eq_norm_sq, sum_inner, inner_sum]
    rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hInner i j)]
    exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hInner i j
  have hNormSum : ‖∑ i, z i • m i‖ ≤ ∑ i, |z i| * ‖m i‖ := by
    simpa only [norm_smul, Real.norm_eq_abs] using
      (norm_sum_le (s := Finset.univ) (f := fun i ↦ z i • m i))
  have hMeanSum : ‖∑ i, z i • m i‖ ^ 2 ≤ (∑ i, z i ^ 2) * (Fintype.card ι * ε) := calc
    _ ≤ (∑ i, |z i| * ‖m i‖) ^ 2 := by gcongr
    _ ≤ (∑ i, z i ^ 2) * ∑ i, ‖m i‖ ^ 2 := by
      simpa only [sq_abs] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ |z i|) (fun i ↦ ‖m i‖)
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun i _ ↦ sq_nonneg (z i))
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hMean i)
  calc
    (∫ ω, ‖∑ i, z i • X i ω‖ ^ 2 ∂μ) = ∑ i, ∑ j, ∫ ω, ⟪Y i ω, Y j ω⟫_ℝ ∂μ := hExpand
    _ ≤ ∑ i, ∑ j, ((if i = j then l * z i ^ 2 else 0) + ⟪z i • m i, z j • m j⟫_ℝ) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hTerm i j
    _ = l * (∑ i, z i ^ 2) + ∑ i, ∑ j, ⟪z i • m i, z j • m j⟫_ℝ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Finset.mul_sum]
    _ = l * (∑ i, z i ^ 2) + ‖∑ i, z i • m i‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp_rw [inner_sum]
    _ ≤ l * (∑ i, z i ^ 2) + (∑ i, z i ^ 2) * (Fintype.card ι * ε) :=
      add_le_add_right hMeanSum _
    _ = _ := by ring

end ProbabilityTheory
