/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic

@[expose] public section

/-!
# Coefficient-of-variation criterion for resetting advantage

Let `T` be a nonnegative completion time with finite second moment and positive mean, and write
`L(r) = E[e^{−rT}]`. With independent Poisson resets at rate `r > 0`, fresh independent
copies of `T` and no restart delay, the mean completion time is
`(1 − L(r)) / (r L(r))` (the universal mean first-passage formula, a separate result not formalized
here; `meanReset` is this expression). The formula is for `r > 0`: the raw Lean expression
`meanReset P T 0` is `0` by totalized division, not `E[T]`. The right slope and the local minimum
at `0` below concern the extension of `r ↦ meanReset P T r` on `(0, ∞)` by the value `E[T]` at
`r = 0`; the slope and sign conclusions use positive rates. This module proves:

* `tendsto_rem`: `1 − L(r) = r E[T] − r² E[T²]/2 + o(r²)` as `r → 0⁺`, by dominated convergence
  with the bound `T²/2`;
* `tendsto_slope`, `tendsto_slope_cv2`: for `r > 0`,
  `meanReset P T r = E[T] + (E[T]²/2)(1 − CV²) r + o(r)` as `r → 0⁺`, with
  `CV² = E[T²]/E[T]² − 1` (`cv2`);
* `exists_speedup`: if `CV² > 1`, every small enough positive rate strictly lowers the mean below
  `E[T]`;
* `exists_slowdown`: if `CV² < 1`, every small enough positive rate strictly raises it above
  `E[T]`, so `r = 0` is a strict local minimum of the extension taking the value `E[T]` at `0`.

There is no global optimum claim. At `CV² = 1` the slope is zero, with no sign conclusion.

The hypotheses are weaker than strict positivity: `T ≥ 0` almost surely suffices.

## References

* A. Pal and S. Reuveni, "First passage under restart", arXiv:1607.06048v3, Supplemental
  Material §4, Eqs. (4.1)–(4.5) (exponential restart: the quotient (4.1), the Laplace remainder
  (4.2), the linear coefficient (4.4) and the speedup criterion (4.5)); published in Phys. Rev.
  Lett. 118 (2017), 030603, whose equation numbering was not checked here. That supplement states
  a stronger final `o(r²)` in (4.4); under a finite second moment only the `o(r)` claim for the
  mean is made here, while the Laplace remainder is `o(r²)`.
* A. Pal and V. V. Prasad, "Landau-like expansion for phase transitions in stochastic resetting",
  Phys. Rev. Research 1 (2019), 032001(R), p. 032001-2, paragraph "Physical meaning of the
  coefficients" (the quotient, `a₁ = m₁² − m₂/2`, and that `CV > 1` is locally sufficient, not
  necessary, for a benefit).
-/

open Real Set Filter MeasureTheory
open scoped Topology

namespace ProbabilityTheory.ResettingCV

/-- `1 − e^{−x} − x + x²/2` lies in `[0, x²/2]` for `x ≥ 0`.

Derived here. -/
theorem taylor_rem_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ 1 - exp (-x) - x + x ^ 2 / 2 ∧ 1 - exp (-x) - x + x ^ 2 / 2 ≤ x ^ 2 / 2 := by
  have h1 : 1 - x ≤ exp (-x) := by linarith [add_one_le_exp (-x)]
  have hq := quadratic_le_exp_of_nonneg hx
  have hpos : 0 < 1 - x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x - 1)]
  have hee : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
  have hex := exp_pos x
  have hen := exp_pos (-x)
  refine ⟨?_, by linarith⟩
  have key : 1 ≤ (1 - x + x ^ 2 / 2) * exp x := by
    nlinarith [mul_le_mul_of_nonneg_left hq hpos.le, sq_nonneg (x ^ 2)]
  have : exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
    by_contra h
    push Not at h
    nlinarith [mul_lt_mul_of_pos_right h hex]
  linarith

/-- Near zero, `|1 − e^{−x} − x + x²/2| ≤ (2/9)|x|³`.

Derived here, from `Real.exp_bound`. -/
theorem taylor_rem_cubic {x : ℝ} (hx : |x| ≤ 1) :
    |1 - exp (-x) - x + x ^ 2 / 2| ≤ |x| ^ 3 * (2 / 9) := by
  have h := Real.exp_bound (x := -x) (by rwa [abs_neg]) (n := 3) (by norm_num)
  have e : 1 - exp (-x) - x + x ^ 2 / 2 =
      -(exp (-x) - ∑ i ∈ Finset.range 3, (-x) ^ i / (i.factorial : ℝ)) := by
    simp [Finset.sum_range_succ, Nat.factorial]
    ring
  rw [e, abs_neg]
  refine h.trans (le_of_eq ?_)
  rw [abs_neg]
  norm_num [Nat.factorial]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The Laplace transform `r ↦ E[e^{−r T}]` of a completion time `T`.

Source: A. Pal and S. Reuveni, "First passage under restart", arXiv:1607.06048v3, Supplemental
Material §4, Eq. (4.1) (the Laplace transform of the unreset completion time). -/
noncomputable abbrev laplace (P : Measure Ω) (T : Ω → ℝ) (r : ℝ) : ℝ :=
  ProbabilityTheory.mgf T P (-r)

/-- The mean completion time with independent Poisson resets at rate `r > 0`, fresh
independent copies of `T` and no restart delay is `(1 − E[e^{−r T}]) / (r E[e^{−r T}])`.
This universal mean first-passage formula is a separate result not formalized here. At
`r = 0` the Lean expression is `0` by totalized division; it is not the unreset mean `E[T]`.

Source: A. Pal and S. Reuveni, "First passage under restart", arXiv:1607.06048v3, Supplemental
Material §4, Eq. (4.1) (the mean first-passage time under exponential restart at rate
`r`). -/
noncomputable def meanReset (P : Measure Ω) (T : Ω → ℝ) (r : ℝ) : ℝ :=
  (1 - laplace P T r) / (r * laplace P T r)

/-- The squared coefficient of variation `E[T²]/E[T]² − 1`.

Source: A. Pal and S. Reuveni, "First passage under restart", arXiv:1607.06048v3, Supplemental
Material §4, Eqs. (4.4)–(4.5) (the coefficient of variation of the unreset completion
time). -/
noncomputable def cv2 (P : Measure Ω) (T : Ω → ℝ) : ℝ :=
  (∫ ω, T ω ^ 2 ∂P) / (∫ ω, T ω ∂P) ^ 2 - 1

section Expansion

variable {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → ℝ}

/-- A finite second moment gives a finite mean.

Derived here. -/
theorem integrable_of_sq (hTm : AEMeasurable T P) (h2 : Integrable (fun ω => T ω ^ 2) P) :
    Integrable T P := by
  refine Integrable.mono' (h2.add (integrable_const (1 : ℝ))) hTm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  nlinarith [abs_nonneg (T ω), sq_abs (T ω), sq_nonneg (|T ω| - 1)]

/-- For `r ≥ 0` and `T ≥ 0`, `e^{−r T}` is integrable.

Derived here. -/
theorem integrable_exp (hTm : AEMeasurable T P) (hT0 : ∀ᵐ ω ∂P, 0 ≤ T ω) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun ω => exp (-(r * T ω))) P := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (measurable_exp.comp_aemeasurable (hTm.const_mul r).neg).aestronglyMeasurable
    (hT0.mono fun ω h => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact exp_le_one_iff.mpr (by nlinarith)

/-- The Laplace transform is positive.

Derived here. -/
theorem laplace_pos (hTm : AEMeasurable T P) (hT0 : ∀ᵐ ω ∂P, 0 ≤ T ω) {r : ℝ} (hr : 0 ≤ r) :
    0 < laplace P T r := by
  simpa only [laplace, ProbabilityTheory.mgf, neg_mul] using
    integral_exp_pos (integrable_exp hTm hT0 hr)

/-- The integral of the second-order remainder.

Derived here. -/
theorem integral_rem (hTm : AEMeasurable T P) (hT0 : ∀ᵐ ω ∂P, 0 ≤ T ω)
    (h2 : Integrable (fun ω => T ω ^ 2) P) {r : ℝ} (hr : 0 ≤ r) :
    ∫ ω, (1 - exp (-(r * T ω)) - r * T ω + r ^ 2 / 2 * T ω ^ 2) / r ^ 2 ∂P =
      (1 - laplace P T r - r * ∫ ω, T ω ∂P + r ^ 2 / 2 * ∫ ω, T ω ^ 2 ∂P) / r ^ 2 := by
  have i1 := integrable_of_sq hTm h2
  have ie := integrable_exp hTm hT0 hr
  rw [integral_div]
  congr 1
  have i0 : Integrable (fun ω => 1 - exp (-(r * T ω))) P := (integrable_const 1).sub ie
  have ia : Integrable (fun ω => 1 - exp (-(r * T ω)) - r * T ω) P := i0.sub (i1.const_mul r)
  have ib : Integrable (fun ω => r ^ 2 / 2 * T ω ^ 2) P := h2.const_mul _
  have ir : Integrable (fun ω => r * T ω) P := i1.const_mul r
  rw [integral_add ia ib, integral_sub i0 ir, integral_sub (integrable_const 1) ie,
    integral_const, integral_const_mul, integral_const_mul]
  simp [laplace, ProbabilityTheory.mgf, neg_mul]

/-- **Second-order expansion of the Laplace transform.** With `T ≥ 0` and `E[T²] < ∞`,
`(1 − E[e^{−rT}] − r E[T] + r² E[T²]/2) / r² → 0` as `r → 0⁺`.

Derived here, by dominated convergence with the bound `T²/2`. -/
theorem tendsto_rem (hTm : AEMeasurable T P) (hT0 : ∀ᵐ ω ∂P, 0 ≤ T ω)
    (h2 : Integrable (fun ω => T ω ^ 2) P) :
    Tendsto (fun r => (1 - laplace P T r - r * (∫ ω, T ω ∂P) + r ^ 2 / 2 * ∫ ω, T ω ^ 2 ∂P) /
      r ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have i1 := integrable_of_sq hTm h2
  have hlim : Tendsto (fun r => ∫ ω, (1 - exp (-(r * T ω)) - r * T ω + r ^ 2 / 2 * T ω ^ 2) /
      r ^ 2 ∂P) (𝓝[>] 0) (𝓝 (∫ _ω, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ω => T ω ^ 2 / 2) ?_ ?_
      (h2.div_const 2) ?_
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      have ie := integrable_exp hTm hT0 hr.le
      have ia : Integrable (fun ω => 1 - exp (-(r * T ω)) - r * T ω + r ^ 2 / 2 * T ω ^ 2) P :=
        (((integrable_const 1).sub ie).sub (i1.const_mul r)).add (h2.const_mul _)
      exact (ia.div_const _).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      filter_upwards [hT0] with ω hω
      have hb := taylor_rem_bounds (mul_nonneg hr.le hω)
      have hr2 : 0 < r ^ 2 := pow_pos hr 2
      have e : 1 - exp (-(r * T ω)) - r * T ω + r ^ 2 / 2 * T ω ^ 2 =
          1 - exp (-(r * T ω)) - r * T ω + (r * T ω) ^ 2 / 2 := by ring
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hr2, div_le_iff₀ hr2, e, abs_of_nonneg hb.1]
      nlinarith [hb.2]
    · refine Filter.Eventually.of_forall fun ω => ?_
      set t := T ω
      have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r * |t| < 1 := by
        have h0 : Tendsto (fun r : ℝ => r * |t|) (𝓝 0) (𝓝 (0 * |t|)) :=
          (continuous_id.mul continuous_const).tendsto 0
        rw [zero_mul] at h0
        exact nhdsWithin_le_nhds (h0.eventually (eventually_lt_nhds one_pos))
      refine squeeze_zero_norm' (a := fun r => |t| ^ 3 * (2 / 9) * r) ?_ ?_
      · filter_upwards [hev, self_mem_nhdsWithin] with r h1 (hr : 0 < r)
        have hx : |r * t| ≤ 1 := by rw [abs_mul, abs_of_pos hr]; exact h1.le
        have hc := taylor_rem_cubic hx
        have hr2 : 0 < r ^ 2 := pow_pos hr 2
        have e : 1 - exp (-(r * t)) - r * t + r ^ 2 / 2 * t ^ 2 =
            1 - exp (-(r * t)) - r * t + (r * t) ^ 2 / 2 := by ring
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hr2, div_le_iff₀ hr2, e]
        calc _ ≤ |r * t| ^ 3 * (2 / 9) := hc
          _ = |t| ^ 3 * (2 / 9) * r * r ^ 2 := by rw [abs_mul, abs_of_pos hr]; ring
      · have : Tendsto (fun r : ℝ => |t| ^ 3 * (2 / 9) * r) (𝓝 0) (𝓝 (|t| ^ 3 * (2 / 9) * 0)) :=
          (continuous_const.mul continuous_id).tendsto 0
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
  rw [integral_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  exact integral_rem hTm hT0 h2 hr.le

/-- **Right slope of the mean under resetting at `r = 0`.** With `T ≥ 0` and `E[T²] < ∞`,
`(meanReset P T r − E[T]) / r → E[T]² − E[T²]/2` as `r → 0⁺` through positive rates: the right
derivative at `0` of the extension taking the value `E[T]` there, not of the raw expression, whose
value at `0` is `0`.

Derived here, from `tendsto_rem`. -/
theorem tendsto_slope (hTm : AEMeasurable T P) (hT0 : ∀ᵐ ω ∂P, 0 ≤ T ω)
    (h2 : Integrable (fun ω => T ω ^ 2) P) :
    Tendsto (fun r => (meanReset P T r - ∫ ω, T ω ∂P) / r) (𝓝[>] 0)
      (𝓝 ((∫ ω, T ω ∂P) ^ 2 - (∫ ω, T ω ^ 2 ∂P) / 2)) := by
  set m1 := ∫ ω, T ω ∂P
  set m2 := ∫ ω, T ω ^ 2 ∂P
  set E : ℝ → ℝ := fun r => (1 - laplace P T r - r * m1 + r ^ 2 / 2 * m2) / r ^ 2 with hEdef
  have hE : Tendsto E (𝓝[>] 0) (𝓝 0) := tendsto_rem hTm hT0 h2
  have hr0 : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hA : Tendsto (fun r => m1 - r * (m2 / 2) + r * E r) (𝓝[>] 0)
      (𝓝 (m1 - 0 * (m2 / 2) + 0 * 0)) :=
    (tendsto_const_nhds.sub (hr0.mul_const _)).add (hr0.mul hE)
  have hnum : Tendsto (fun r => E r - m2 / 2 + m1 * (m1 - r * (m2 / 2) + r * E r)) (𝓝[>] 0)
      (𝓝 (0 - m2 / 2 + m1 * (m1 - 0 * (m2 / 2) + 0 * 0))) :=
    (hE.sub_const _).add (hA.const_mul m1)
  have hden : Tendsto (fun r => 1 - r * (m1 - r * (m2 / 2) + r * E r)) (𝓝[>] 0)
      (𝓝 (1 - 0 * (m1 - 0 * (m2 / 2) + 0 * 0))) :=
    tendsto_const_nhds.sub (hr0.mul hA)
  have hq := hnum.div hden (by simp)
  have hval : (0 - m2 / 2 + m1 * (m1 - 0 * (m2 / 2) + 0 * 0)) /
      (1 - 0 * (m1 - 0 * (m2 / 2) + 0 * 0)) = m1 ^ 2 - m2 / 2 := by ring
  rw [hval] at hq
  refine hq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hL := laplace_pos hTm hT0 hr.le
  have hrne : r ≠ 0 := hr.ne'
  have hLeq : laplace P T r = 1 - r * (m1 - r * (m2 / 2) + r * E r) := by
    simp only [hEdef]; field_simp; ring
  have hLne : 1 - r * (m1 - r * (m2 / 2) + r * E r) ≠ 0 := hLeq ▸ hL.ne'
  simp only [Pi.div_apply]
  unfold meanReset
  rw [hLeq]
  generalize hEr : E r = e at hLne ⊢
  generalize hD : 1 - r * (m1 - r * (m2 / 2) + r * e) = D at hLne ⊢
  rw [div_eq_div_iff hLne hrne, div_sub' (mul_ne_zero hrne hLne), div_mul_eq_mul_div,
    eq_div_iff (mul_ne_zero hrne hLne)]
  subst hD
  ring

/-- **The coefficient-of-variation slope.** With `T ≥ 0`, `E[T²] < ∞` and `E[T] > 0`, the mean
under resetting satisfies `meanReset P T r = E[T] + (E[T]²/2)(1 − CV²) r + o(r)` as `r → 0⁺`: the
difference quotient tends to `(E[T]²/2)(1 − CV²)`.

Derived here, from `tendsto_slope`.

Source: A. Pal and S. Reuveni, "First passage under restart", arXiv:1607.06048v3, Supplemental
Material §4, Eqs. (4.4)–(4.5); A. Pal and V. V. Prasad, "Landau-like expansion for phase
transitions in stochastic resetting", Phys. Rev. Research 1 (2019), 032001(R), p. 032001-2,
paragraph "Physical meaning of the coefficients". -/
theorem tendsto_slope_cv2 (hTm : AEMeasurable T P) (hT0 : ∀ᵐ ω ∂P, 0 ≤ T ω)
    (h2 : Integrable (fun ω => T ω ^ 2) P) (hm1 : 0 < ∫ ω, T ω ∂P) :
    Tendsto (fun r => (meanReset P T r - ∫ ω, T ω ∂P) / r) (𝓝[>] 0)
      (𝓝 ((∫ ω, T ω ∂P) ^ 2 / 2 * (1 - cv2 P T))) := by
  have e : (∫ ω, T ω ∂P) ^ 2 / 2 * (1 - cv2 P T) =
      (∫ ω, T ω ∂P) ^ 2 - (∫ ω, T ω ^ 2 ∂P) / 2 := by
    unfold cv2; field_simp; ring
  rw [e]
  exact tendsto_slope hTm hT0 h2

/-- **Resetting speedup when `CV > 1`.** With `T ≥ 0`, `E[T²] < ∞`, `E[T] > 0` and `CV² > 1`,
there is `r₀ > 0` such that `meanReset P T r < E[T]` for every `r ∈ (0, r₀)`.

Derived here, from `tendsto_slope_cv2`.

Source: A. Pal and S. Reuveni, "First passage under restart", arXiv:1607.06048v3, Supplemental
Material §4, Eqs. (4.4)–(4.5); A. Pal and V. V. Prasad, "Landau-like expansion for phase
transitions in stochastic resetting", Phys. Rev. Research 1 (2019), 032001(R), p. 032001-2,
paragraph "Physical meaning of the coefficients". -/
theorem exists_speedup (hTm : AEMeasurable T P) (hT0 : ∀ᵐ ω ∂P, 0 ≤ T ω)
    (h2 : Integrable (fun ω => T ω ^ 2) P) (hm1 : 0 < ∫ ω, T ω ∂P) (hcv : 1 < cv2 P T) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, meanReset P T r < ∫ ω, T ω ∂P := by
  have hD : (∫ ω, T ω ∂P) ^ 2 / 2 * (1 - cv2 P T) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (by linarith)
  have hev := (tendsto_slope_cv2 hTm hT0 h2 hm1).eventually (eventually_lt_nhds hD)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  refine ⟨u, hu, fun r hr => ?_⟩
  have h := hsub hr
  have hr0 : 0 < r := hr.1
  simp only [mem_ofPred_eq] at h
  have := mul_neg_of_neg_of_pos h hr0
  rw [div_mul_cancel₀ _ hr0.ne'] at this
  linarith

/-- **`r = 0` is a strict local minimum when `CV < 1`.** With `T ≥ 0`, `E[T²] < ∞`, `E[T] > 0` and
`CV² < 1`, there is `r₀ > 0` such that `E[T] < meanReset P T r` for every `r ∈ (0, r₀)`: `0` is a
strict local minimum of the extension taking the value `E[T]` at `0` (the raw expression is `0`
there). Nothing follows about a global minimum.

Derived here, from `tendsto_slope_cv2`.

Source: A. Pal and S. Reuveni, "First passage under restart", arXiv:1607.06048v3, Supplemental
Material §4, Eqs. (4.4)–(4.5); A. Pal and V. V. Prasad, "Landau-like expansion for phase
transitions in stochastic resetting", Phys. Rev. Research 1 (2019), 032001(R), p. 032001-2,
paragraph "Physical meaning of the coefficients". -/
theorem exists_slowdown (hTm : AEMeasurable T P) (hT0 : ∀ᵐ ω ∂P, 0 ≤ T ω)
    (h2 : Integrable (fun ω => T ω ^ 2) P) (hm1 : 0 < ∫ ω, T ω ∂P) (hcv : cv2 P T < 1) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, ∫ ω, T ω ∂P < meanReset P T r := by
  have hD : 0 < (∫ ω, T ω ∂P) ^ 2 / 2 * (1 - cv2 P T) :=
    mul_pos (by positivity) (by linarith)
  have hev := (tendsto_slope_cv2 hTm hT0 h2 hm1).eventually (eventually_gt_nhds hD)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  refine ⟨u, hu, fun r hr => ?_⟩
  have h := hsub hr
  have hr0 : 0 < r := hr.1
  simp only [mem_ofPred_eq] at h
  have := mul_pos h hr0
  rw [div_mul_cancel₀ _ hr0.ne'] at this
  linarith

end Expansion

end ProbabilityTheory.ResettingCV
