/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.LeastDivergenceAboveMean
import MathlibExt.InformationTheory.BinaryRelativeEntropyOrder

/-!
# Tests for the least divergence to a law on the unit interval with a larger mean

* The point mass at $1/2$ and $\mu = 3/4$: $K = \log 2$, reached at the end point $\lambda = 4$
  of the range, where the law has no mass at $1$; the law $\frac12 \delta_{1/2} + \frac12 \delta_1$
  that attains it; $\mathrm{kl}(1/2, 3/4) = \frac12 \log \frac43 < \log 2$; the quadratic bound
  $1/8$; the value $\log(5/4)$ of the dual function at $\lambda = 1$.
* A Bernoulli law: $K(\mathrm{Ber}(1/4), 1/2) = \frac14 \log \frac12 + \frac34 \log \frac32$.
* Degenerate cases: for $\mu = 0$ and for $\mu = -1$ the value is $0$ for every law on $[0, 1]$; a
  mean equal to $\mu$ gives $0$; $K$ does not decrease from $\mu = 1/2$ to $\mu = 3/4$.
* The deviation bound for $\lambda = 1$ and $\mu = 1/2$, with the independence, the range and the
  means of the rewards taken as hypotheses.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval
open MathlibExt.InformationTheory MathlibExt.InformationTheory.LeastDivergenceAboveMean

namespace MathlibExtTest.InformationTheory.LeastDivergenceAboveMean

private noncomputable abbrev quarter : I := ⟨1 / 4, by constructor <;> norm_num⟩
private noncomputable abbrev half : I := ⟨1 / 2, by constructor <;> norm_num⟩
private noncomputable abbrev threeQuarter : I := ⟨3 / 4, by constructor <;> norm_num⟩

/- The point mass at `1/2` lies in `[0, 1]`. -/
private theorem dirac_half_compl : Measure.dirac (1 / 2 : ℝ) (Icc 0 1)ᶜ = 0 := by
  rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
  norm_num

/- The point mass at `1/2` is concentrated on `{1/2}`. -/
private theorem dirac_half_finset : Measure.dirac (1 / 2 : ℝ) (↑({1 / 2} : Finset ℝ))ᶜ = 0 := by
  rw [Measure.dirac_apply' _ (by simp)]
  simp

/- A Bernoulli law on `{0, 1}` lies in `[0, 1]`. -/
private theorem bernoulli_compl (p : I) : bernoulliMeasure (1 : ℝ) 0 p (Icc 0 1)ᶜ = 0 := by
  rw [bernoulliMeasure_def]
  simp [Measure.dirac_apply' _ measurableSet_Icc.compl]

/-! ### The point mass at `1/2` and `μ = 3/4` -/

-- The least divergence is `log 2`: the maximizer is the end point `λ = 4`, where
-- `1 - 4 (1/2 - 3/4) = 2`.
example : kInf (Measure.dirac (1 / 2 : ℝ)) (3 / 4) = ENNReal.ofReal (Real.log 2) := by
  obtain ⟨hne, -, l, hl, hcase, hval, -, -⟩ := kInf_eq_iSup (ν := Measure.dirac (1 / 2 : ℝ))
    (s := {1 / 2}) (by intro x hx; simp only [Finset.mem_singleton] at hx; subst hx; norm_num)
    dirac_half_finset (by norm_num : (3 / 4 : ℝ) < 1)
  simp only [integral_dirac] at hcase hval
  rcases hcase with ⟨-, h⟩ | ⟨-, hl0, -, h⟩ | ⟨-, hl4, -, -⟩
  · norm_num at h
  · rw [div_eq_zero_iff] at h
    rcases h with h | h <;> nlinarith
  · rw [← ENNReal.ofReal_toReal hne, hval, hl4]
    norm_num

-- The law that attains it puts mass `1/2` on `1/2` and the missing mass `1/2` on `1`.
example : minimizingLaw (Measure.dirac (1 / 2 : ℝ)) (3 / 4) 4 =
    ENNReal.ofReal (1 / 2) • Measure.dirac (1 / 2 : ℝ) +
      ENNReal.ofReal (1 / 2) • Measure.dirac 1 := by
  rw [minimizingLaw, dirac_withDensity, integral_dirac]
  norm_num

/- The binary relative entropy of the means is `kl(1/2, 3/4) = (1/2) log (4/3)`. -/
private theorem kl_half_threeQuarter :
    binaryRelativeEntropy half threeQuarter = ENNReal.ofReal (1 / 2 * Real.log (4 / 3)) := by
  rw [binaryRelativeEntropy_eq_ofReal half threeQuarter
    (fun h ↦ absurd (congrArg Subtype.val h) (by norm_num))
    (fun h ↦ absurd (congrArg Subtype.val h) (by norm_num))]
  congr 1
  norm_num
  rw [← mul_add, ← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

-- The binary relative entropy `kl(1/2, 3/4) = (1/2) log (4/3)` of the means is smaller than
-- `log 2`.
example : binaryRelativeEntropy half threeQuarter = ENNReal.ofReal (1 / 2 * Real.log (4 / 3)) ∧
    binaryRelativeEntropy half threeQuarter < ENNReal.ofReal (Real.log 2) := by
  refine ⟨kl_half_threeQuarter, ?_⟩
  rw [kl_half_threeQuarter, ENNReal.ofReal_lt_ofReal_iff (Real.log_pos (by norm_num))]
  have h1 : Real.log (4 / 3) < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

-- The quadratic lower bound gives `2 (3/4 - 1/2)² = 1/8`.
example : ENNReal.ofReal (1 / 8) ≤ kInf (Measure.dirac (1 / 2 : ℝ)) (3 / 4) := by
  have h := (binaryRelativeEntropy_le_kInf dirac_half_compl (m := half) (μ := threeQuarter)
    (by simp) (by simp [Subtype.mk_le_mk]; norm_num) (by norm_num)).2.1
  norm_num at h ⊢
  exact h

-- One value `λ = 1` of the dual function gives `log (5/4)`.
example : ENNReal.ofReal (Real.log (5 / 4)) ≤ kInf (Measure.dirac (1 / 2 : ℝ)) (3 / 4) := by
  have h := ofReal_integral_log_le_kInf dirac_half_compl (μ := 3 / 4) (l := 1) zero_le_one
    (by norm_num)
  rw [integral_dirac] at h
  norm_num at h ⊢
  exact h

/-! ### A Bernoulli law -/

-- On `{0, 1}` the least divergence is the binary relative entropy:
-- `K(Ber(1/4), 1/2) = (1/4) log (1/2) + (3/4) log (3/2)`.
example : kInf (bernoulliMeasure (1 : ℝ) 0 quarter) (1 / 2) =
    ENNReal.ofReal (1 / 4 * Real.log (1 / 2) + 3 / 4 * Real.log (3 / 2)) := by
  have h := (binaryRelativeEntropy_le_kInf (bernoulli_compl quarter) (m := quarter)
    (μ := half) (by rw [integral_bernoulliMeasure]; simp)
    (by simp [Subtype.mk_le_mk]; norm_num) (by norm_num)).2.2
  rw [binaryRelativeEntropy_eq_ofReal quarter half (fun h ↦ by simp [Subtype.ext_iff] at h)
    (fun h ↦ by simp [Subtype.ext_iff] at h)] at h
  convert h using 3 <;> norm_num

/-! ### Degenerate cases -/

-- For `μ = 0` every law on `[0, 1]` competes and the least divergence is `0`.
example {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ν (Icc 0 1)ᶜ = 0) : kInf ν 0 = 0 :=
  (kInf_eq_zero_iff hν (by norm_num)).2
    (integral_nonneg_of_ae ((ae_iff.2 hν).mono fun _ hx ↦ hx.1))

-- For `μ = -1` too.
example {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ν (Icc 0 1)ᶜ = 0) : kInf ν (-1) = 0 :=
  (kInf_eq_zero_iff hν (by norm_num)).2
    ((integral_nonneg_of_ae ((ae_iff.2 hν).mono fun _ hx ↦ hx.1)).trans' (by norm_num))

-- A law whose mean is at least `μ` is at divergence `0`.
example : kInf (Measure.dirac (1 / 2 : ℝ)) (1 / 2) = 0 :=
  (kInf_eq_zero_iff dirac_half_compl (by norm_num)).2 (by simp)

-- The least divergence does not decrease in `μ`.
example : kInf (Measure.dirac (1 / 2 : ℝ)) (1 / 2) ≤ kInf (Measure.dirac (1 / 2 : ℝ)) (3 / 4) :=
  monotone_kInf _ (by norm_num)

/-! ### The deviation bound -/

-- For `n` independent rewards in `[0, 1]` with means at least `1/2` (taken as hypotheses) and
-- `λ = 1`: `P((1/n) ∑ log (3/2 - X_i) ≥ u) ≤ e^{-n u}`.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hX : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Icc 0 1) (hmean : ∀ i, 1 / 2 ≤ ∫ ω, X i ω ∂P) (u : ℝ) :
    P.real {ω | u ≤ (∑ i, Real.log (1 - 1 * (X i ω - 1 / 2))) / n} ≤ Real.exp (-(n * u)) :=
  measureReal_le_exp hXm hind hX hmean zero_le_one (by norm_num) u

end MathlibExtTest.InformationTheory.LeastDivergenceAboveMean
