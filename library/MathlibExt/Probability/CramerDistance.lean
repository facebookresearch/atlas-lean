/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# The Cramér distance

For Borel probability measures `ν₁, ν₂` on `ℝ`, the Cramér distance `cramerDistance ν₁ ν₂` is the
`L²` norm, for Lebesgue measure, of the difference `F_{ν₁} - F_{ν₂}` of their cumulative
distribution functions (Mathlib's `ProbabilityTheory.cdf`). It lies in `[0, ∞]`.

## Main statements

* `cramerDistance_eq_lintegral`: the Cramér distance is `(∫ (F_{ν₁}(t) - F_{ν₂}(t))² dt)^{1/2}`,
  a lower Lebesgue integral.
* `cramerDistance_self`, `cramerDistance_comm`, `cramerDistance_triangle` and
  `eq_of_cramerDistance_eq_zero`: the Cramér distance is an extended metric on Borel
  probability measures on `ℝ`.

The triangle inequality is Minkowski's inequality in `L²(ℝ)`. A Cramér distance `0` makes the
two distribution functions equal almost everywhere, hence everywhere, since both are right
continuous, and a distribution function determines its probability measure
(`MeasureTheory.Measure.eq_of_cdf`).

## References

* M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical
  Distributional Reinforcement Learning*, AISTATS 2018, arXiv:1802.08163v1, Section 4.1,
  Definition 3.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

namespace MathlibExt.Probability.CramerDistance

/-- **Cramér distance.** For Borel probability measures $\nu_1, \nu_2$ on $\mathbb{R}$ with
cumulative distribution functions $F_{\nu_i}(t) = \nu_i((-\infty, t])$, the Cramér distance
$\ell_2(\nu_1, \nu_2) \in [0, \infty]$ is the $L^2$ norm of $F_{\nu_1} - F_{\nu_2}$ for Lebesgue
measure,
$\ell_2(\nu_1, \nu_2) = \bigl(\int_{\mathbb{R}} (F_{\nu_1}(t) - F_{\nu_2}(t))^2 \, dt\bigr)^{1/2}$,
where the integral is that of a nonnegative function, taken in $[0, \infty]$.

The distribution functions are Mathlib's `ProbabilityTheory.cdf`, and the norm is
`eLpNorm · 2 volume`; `cramerDistance_eq_lintegral` writes it as the integral above. The distance
is $\infty$ when the integral is.

Source: M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of
Categorical Distributional Reinforcement Learning*, AISTATS 2018, arXiv:1802.08163v1, Section 4.1,
Definition 3 (p. 5): "The Cramér distance $\ell_2$ between two distributions
$\nu_1, \nu_2 \in \mathscr{P}(\mathbb{R})$, with cumulative distribution functions
$F_{\nu_1}, F_{\nu_2}$ respectively, is defined by:
$\ell_2(\nu_1, \nu_2) =
\bigl(\int_{\mathbb{R}} (F_{\nu_1}(x) - F_{\nu_2}(x))^2 \, dx\bigr)^{1/2}$." -/
noncomputable def cramerDistance (ν₁ ν₂ : ProbabilityMeasure ℝ) : ℝ≥0∞ :=
  eLpNorm (fun t ↦ cdf (ν₁ : Measure ℝ) t - cdf (ν₂ : Measure ℝ) t) 2 volume

/-- **The difference of two distribution functions is measurable.** For Borel probability measures
$\nu_1, \nu_2$ on $\mathbb{R}$, the function $t \mapsto F_{\nu_1}(t) - F_{\nu_2}(t)$ is almost
everywhere strongly measurable for Lebesgue measure.

Source: derived here. -/
theorem aestronglyMeasurable_cdf_sub (ν₁ ν₂ : ProbabilityMeasure ℝ) :
    AEStronglyMeasurable (fun t ↦ cdf (ν₁ : Measure ℝ) t - cdf (ν₂ : Measure ℝ) t) volume :=
  ((cdf (ν₁ : Measure ℝ)).mono.measurable.sub
    (cdf (ν₂ : Measure ℝ)).mono.measurable).aestronglyMeasurable

-- The Cramér distance as the square root of the integral of the squared difference of the
-- distribution functions, a lower Lebesgue integral in `[0, ∞]`.
theorem cramerDistance_eq_lintegral (ν₁ ν₂ : ProbabilityMeasure ℝ) :
    cramerDistance ν₁ ν₂ =
      (∫⁻ t, ENNReal.ofReal ((cdf (ν₁ : Measure ℝ) t - cdf (ν₂ : Measure ℝ) t) ^ 2)) ^
        (1 / 2 : ℝ) := by
  rw [cramerDistance, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)
    (aestronglyMeasurable_cdf_sub ν₁ ν₂), eLpNorm'_eq_lintegral_eNorm]
  congr 1
  refine lintegral_congr fun t ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofNat,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two, sq_abs]

/-- **The squared Cramér distance is the integral of the squared difference of the distribution
functions.** For Borel probability measures $\nu_1, \nu_2$ on $\mathbb{R}$ with distribution
functions $F_{\nu_1}, F_{\nu_2}$, in $[0, \infty]$,
$\ell_2(\nu_1, \nu_2)^2 = \int_{\mathbb{R}} (F_{\nu_1}(t) - F_{\nu_2}(t))^2 \, dt$.

Source: derived here. -/
theorem cramerDistance_sq (ν₁ ν₂ : ProbabilityMeasure ℝ) :
    cramerDistance ν₁ ν₂ ^ 2 =
      ∫⁻ t, ENNReal.ofReal ((cdf (ν₁ : Measure ℝ) t - cdf (ν₂ : Measure ℝ) t) ^ 2) := by
  rw [cramerDistance_eq_lintegral, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- **Two distribution functions differ by at most one.** For Borel probability measures
$\nu_1, \nu_2$ on $\mathbb{R}$ and every real $t$, $|F_{\nu_1}(t) - F_{\nu_2}(t)| \le 1$.

Source: derived here. -/
theorem abs_cdf_sub_le (ν₁ ν₂ : ProbabilityMeasure ℝ) (t : ℝ) :
    |cdf (ν₁ : Measure ℝ) t - cdf (ν₂ : Measure ℝ) t| ≤ 1 := by
  have h1 := cdf_nonneg (ν₁ : Measure ℝ) t
  have h2 := cdf_le_one (ν₁ : Measure ℝ) t
  have h3 := cdf_nonneg (ν₂ : Measure ℝ) t
  have h4 := cdf_le_one (ν₂ : Measure ℝ) t
  rw [abs_le]; constructor <;> linarith

/-- **The Cramér distance vanishes on the diagonal.** For every Borel probability measure $\nu$
on $\mathbb{R}$, $\ell_2(\nu, \nu) = 0$.

Source: M. Rowland et al., *An Analysis of Categorical Distributional Reinforcement Learning*,
AISTATS 2018, arXiv:1802.08163v1, Section 4.1, which calls the Cramér distance a metric. -/
theorem cramerDistance_self (ν : ProbabilityMeasure ℝ) : cramerDistance ν ν = 0 := by
  simp [cramerDistance]

/-- **Symmetry of the Cramér distance.** For Borel probability measures $\nu_1, \nu_2$ on
$\mathbb{R}$, $\ell_2(\nu_1, \nu_2) = \ell_2(\nu_2, \nu_1)$.

Source: M. Rowland et al., *An Analysis of Categorical Distributional Reinforcement Learning*,
AISTATS 2018, arXiv:1802.08163v1, Section 4.1, which calls the Cramér distance a metric. -/
theorem cramerDistance_comm (ν₁ ν₂ : ProbabilityMeasure ℝ) :
    cramerDistance ν₁ ν₂ = cramerDistance ν₂ ν₁ :=
  eLpNorm_sub_comm (cdf (ν₁ : Measure ℝ) : ℝ → ℝ) (cdf (ν₂ : Measure ℝ)) 2 volume

/-- **Triangle inequality for the Cramér distance.** For Borel probability measures
$\nu_1, \nu_2, \nu_3$ on $\mathbb{R}$,
$\ell_2(\nu_1, \nu_3) \le \ell_2(\nu_1, \nu_2) + \ell_2(\nu_2, \nu_3)$, in $[0, \infty]$.

Source: M. Rowland et al., *An Analysis of Categorical Distributional Reinforcement Learning*,
AISTATS 2018, arXiv:1802.08163v1, Section 4.1, which calls the Cramér distance a metric. The
proof is Minkowski's inequality in $L^2(\mathbb{R})$. -/
theorem cramerDistance_triangle (ν₁ ν₂ ν₃ : ProbabilityMeasure ℝ) :
    cramerDistance ν₁ ν₃ ≤ cramerDistance ν₁ ν₂ + cramerDistance ν₂ ν₃ := by
  have h : (fun t ↦ cdf (ν₁ : Measure ℝ) t - cdf (ν₃ : Measure ℝ) t) =
      (fun t ↦ cdf (ν₁ : Measure ℝ) t - cdf (ν₂ : Measure ℝ) t) +
        fun t ↦ cdf (ν₂ : Measure ℝ) t - cdf (ν₃ : Measure ℝ) t := by
    funext t
    simp only [Pi.add_apply]
    ring
  rw [cramerDistance, h]
  exact eLpNorm_add_le (by norm_num)

-- Two Stieltjes functions on `ℝ` that agree almost everywhere for Lebesgue measure agree
-- everywhere: the agreement set meets every interval `(x, x + ε)`, and both functions are right
-- continuous at `x`.
private theorem stieltjesFunction_eq_of_ae_eq {F G : StieltjesFunction ℝ}
    (h : ∀ᵐ t ∂(volume : Measure ℝ), F t = G t) (x : ℝ) : F x = G x := by
  have hnull : volume {t : ℝ | ¬F t = G t} = 0 := ae_iff.1 h
  have key : ∀ n : ℕ, ∃ y ∈ Ioo x (x + 1 / ((n : ℝ) + 1)), F y = G y := by
    intro n
    by_contra hne
    push Not at hne
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h0 := measure_mono_null (fun y hy ↦ hne y hy) hnull
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
    linarith
  choose u hu hFG using key
  have hlim : Tendsto u atTop (𝓝[≥] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ (hu n).1.le⟩
    have hup : Tendsto (fun n : ℕ ↦ x + 1 / ((n : ℝ) + 1)) atTop (𝓝 x) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add x
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun n ↦ (hu n).1.le) fun n ↦ (hu n).2.le
  have hF := (F.right_continuous x).tendsto.comp hlim
  have hG := (G.right_continuous x).tendsto.comp hlim
  have heq : F ∘ u = G ∘ u := funext fun n ↦ hFG n
  rw [heq] at hF
  exact tendsto_nhds_unique hF hG

/-- **The Cramér distance separates probability measures.** For Borel probability measures
$\nu_1, \nu_2$ on $\mathbb{R}$, if $\ell_2(\nu_1, \nu_2) = 0$ then $\nu_1 = \nu_2$.

Source: M. Rowland et al., *An Analysis of Categorical Distributional Reinforcement Learning*,
AISTATS 2018, arXiv:1802.08163v1, Section 4.1, which calls the Cramér distance a metric. A zero
distance makes the distribution functions equal almost everywhere, hence everywhere by right
continuity, and a distribution function determines its probability measure. -/
theorem eq_of_cramerDistance_eq_zero {ν₁ ν₂ : ProbabilityMeasure ℝ}
    (h : cramerDistance ν₁ ν₂ = 0) : ν₁ = ν₂ := by
  rw [cramerDistance, eLpNorm_eq_zero_iff (by norm_num)] at h
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), cdf (ν₁ : Measure ℝ) t = cdf (ν₂ : Measure ℝ) t :=
    h.mono fun t ht ↦ sub_eq_zero.1 ht
  have hcdf : cdf (ν₁ : Measure ℝ) = cdf (ν₂ : Measure ℝ) :=
    StieltjesFunction.ext (stieltjesFunction_eq_of_ae_eq hae)
  exact Subtype.ext (Measure.eq_of_cdf (ν₁ : Measure ℝ) (ν₂ : Measure ℝ) hcdf)

end MathlibExt.Probability.CramerDistance
