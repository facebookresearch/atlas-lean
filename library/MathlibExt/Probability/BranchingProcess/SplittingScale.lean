/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Inverse-tail equation for splitting trees

Notation for the death kernel and Volterra equation of A. Lambert,
arXiv:1710.02220v1, Theorem 1, equations (2)–(4). Both time arguments in (2) are
calendar times; both occurrences of `T - ·` in (3) convert depths to calendar times.
-/

@[expose] public section

open MeasureTheory Set Real

namespace MathlibExt.Probability.ReducedSplitting

/-- For a branch born at calendar time `b`, with death rate `μ(u,x)` at time `u` and age `x`,
put `S(b,v) = exp(−∫_b^v μ(u,u−b) du)` and `g(b,v) = μ(v,v−b) · S(b,v)`. The expression
is defined for all real `b,v`, without a horizon parameter. For `v ≥ b` and a nonnegative
integrable hazard along the cohort from `b` to `v`, `S` is its survival factor and `g` its
death-time density. No density interpretation is asserted for `v < b`.

Source: A. Lambert, *The genealogy of a sample from a binary branching process*,
arXiv:1710.02220v1, p. 5, equation (2) (cohort death-time density). -/
noncomputable def deathKernel (μ : ℝ → ℝ → ℝ) (b v : ℝ) : ℝ :=
  μ v (v - b) * exp (-(∫ u in b..v, μ u (u - b)))

/-- The classical finite-horizon initial-value condition on `F`. Write `λ = birth` and
`g = deathKernel μ`. It requires `F(0) = 1` and, for every `0 ≤ t ≤ T`,

`F′(t) = λ(T−t) · (F(t) − ∫₀ᵗ F(s) g(T−t,T−s) ds)`.

The derivative is taken within `[0,T]`, hence from one side at either endpoint when `T > 0`.
In `g(T−t,T−s)` the first argument is a birth time and the second a possible death time.
The predicate does not assert existence or uniqueness.

Source: A. Lambert, *The genealogy of a sample from a binary branching process*,
arXiv:1710.02220v1, pp. 5–6, Theorem 1 and equations (2)–(4) (finite-horizon differential
equation). -/
def SolvesInverseTail (birth : ℝ → ℝ) (μ : ℝ → ℝ → ℝ) (T : ℝ) (F : ℝ → ℝ) : Prop :=
  F 0 = 1 ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt F
    (birth (T - t) * (F t - ∫ s in 0..t, F s * deathKernel μ (T - t) (T - s))) (Icc 0 T) t

/-- For `λ = birth` and `g = deathKernel μ`, put
`R(u) = λ(T−u) · (F(u) − ∫₀ᵘ F(s) g(T−u,T−s) ds)`. This predicate requires all three:
`F` is continuous on `[0,T]`, `R` is interval-integrable from `0` to `T`, and
`F(t) = 1 + ∫₀ᵗ R(u) du` for each `0 ≤ t ≤ T`. In particular the initial value is one
when `T ≥ 0`. No pointwise derivative, or equation outside the horizon, is required.

Source: A. Lambert, *The genealogy of a sample from a binary branching process*,
arXiv:1710.02220v1, p. 6, Theorem 1, equations (3)–(4) (differential equation and constant
rates; integrated here). -/
def SolvesIntegratedTail (birth : ℝ → ℝ) (μ : ℝ → ℝ → ℝ) (T : ℝ) (F : ℝ → ℝ) : Prop :=
  let rhs := fun t => birth (T - t) * (F t - ∫ s in 0..t, F s * deathKernel μ (T - t) (T - s))
  ContinuousOn F (Icc 0 T) ∧ IntervalIntegrable rhs volume 0 T ∧
    ∀ t ∈ Icc 0 T, F t = 1 + ∫ u in 0..t, rhs u

/-- If `T ≥ 0` and `F` satisfies the classical inverse-tail equation on `[0,T]`, then at zero
it has derivative `birth(T)` within that interval: `F(0) = 1` and the integral from zero to
zero vanishes. For `T > 0` this is the right derivative.

Source: A. Lambert, *The genealogy of a sample from a binary branching process*,
arXiv:1710.02220v1, pp. 5–6, Theorem 1 and equations (2)–(4) (finite-horizon differential
equation). -/
theorem SolvesInverseTail.hasDerivWithinAt_zero {birth : ℝ → ℝ} {μ : ℝ → ℝ → ℝ} {T : ℝ}
    {F : ℝ → ℝ} (h : SolvesInverseTail birth μ T F) (hT : 0 ≤ T) :
    HasDerivWithinAt F (birth T) (Icc 0 T) 0 := by
  simpa [h.1] using h.2 0 ⟨le_rfl, hT⟩

/-- For birth rate `λ` and age-independent death rate `d`, the calendar-time scale is
`1 + ∫_{T−t}^T λ(s) exp(∫_s^T (λ(u)−d(u)) du) ds`. Here `t` is depth, so `T−t` is a
calendar time. Its inverse-tail interpretation uses the rate hypotheses and `0 ≤ t ≤ T`;
the expression itself does not assert a law.

Source: A. Lambert, *The genealogy of a sample from a binary branching process*,
arXiv:1710.02220v1, p. 6, age-independent formula following (3) and equation (4). -/
noncomputable def ageIndependentScale (birth death : ℝ → ℝ) (T t : ℝ) : ℝ :=
  1 + ∫ s in T - t..T, birth s * exp (∫ u in s..T, birth u - death u)

/-- For constant birth rate `b` and death rate `d`, define
`W(t) = 1 + ∫₀ᵗ b exp((b−d)s) ds`. The integral expression is defined for real `b,d,t`;
its branching-tree interpretation uses nonnegative rates and depth `0 ≤ t ≤ T`. There is
no division by `b−d` in the definition.

Source: A. Lambert, *The genealogy of a sample from a binary branching process*,
arXiv:1710.02220v1, p. 6, age-independent formula following (3) and equation (4). -/
noncomputable def homogeneousScale (b d t : ℝ) : ℝ :=
  1 + ∫ s in 0..t, b * exp ((b - d) * s)

/-- For constant rates `b,d`, the calendar-time formula `ageIndependentScale` equals
`1 + ∫₀ᵗ b exp((b−d)s) ds = homogeneousScale b d t`. Substituting depth `T−s` for
calendar time `s` removes the observation time `T`. The integral identity holds for all
real parameters.

Source: A. Lambert, *The genealogy of a sample from a binary branching process*,
arXiv:1710.02220v1, p. 6, age-independent formula following (3) and equation (4). -/
theorem ageIndependentScale_const (b d T t : ℝ) :
    ageIndependentScale (fun _ => b) (fun _ => d) T t = homogeneousScale b d t := by
  simp only [ageIndependentScale, homogeneousScale, intervalIntegral.integral_const, smul_eq_mul]
  congr 1
  conv_lhs => arg 1; intro s; rw [mul_comm (T - s) (b - d)]
  simpa using intervalIntegral.integral_comp_sub_left (fun x => b * exp ((b - d) * x))
    (a := T - t) (b := T) T

/-- For real `b ≠ d` and real depth `t`, `homogeneousScale b d t` equals
`1 + (b/(b−d)) · (exp((b−d)t) − 1)`. Both signs of `b−d` are allowed; equality of the
rates is excluded because this formula divides by their difference.

Source: A. Lambert, *The genealogy of a sample from a binary branching process*,
arXiv:1710.02220v1, p. 6, equation (4) (constant-rate scale and its two cases). -/
theorem homogeneousScale_of_ne {b d : ℝ} (h : b ≠ d) (t : ℝ) :
    homogeneousScale b d t = 1 + b / (b - d) * (exp ((b - d) * t) - 1) := by
  rw [homogeneousScale, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left exp (sub_ne_zero.mpr h), integral_exp]
  simp [div_eq_mul_inv, mul_assoc]

/-- For every real `b,d,t`, the derivative at `t` of the constant-rate scale
`1 + ∫₀ᵗ b exp((b−d)s) ds` is `b exp((b−d)t)`. In particular it is `b` when `b = d`.

Source: A. Lambert, *The genealogy of a sample from a binary branching process*,
arXiv:1710.02220v1, p. 6, equation (4) (constant-rate scale and its two cases). -/
theorem hasDerivAt_homogeneousScale (b d t : ℝ) :
    HasDerivAt (homogeneousScale b d) (b * exp ((b - d) * t)) t := by
  have h : Continuous (fun s : ℝ => b * exp ((b - d) * s)) := by fun_prop
  exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).const_add 1

/-- For constant mortality `d`, `deathKernel (fun _ _ => d) b v = d · exp(−(v−b)d)`.
The identity holds for real `d,b,v`; it gives the death-time density at `v ≥ b` for a
branch born at `b` when `d ≥ 0`.

Source: A. Lambert, *The genealogy of a sample from a binary branching process*,
arXiv:1710.02220v1, p. 5, equation (2) (cohort death-time density). -/
theorem deathKernel_const (d b v : ℝ) : deathKernel (fun _ _ => d) b v =
    d * exp (-((v - b) * d)) := by simp [deathKernel]

/-- At equal rates `b = d`, the integrand is constant, so `homogeneousScale b b t = 1 + b·t`
for every real `b,t`. This includes the zero-rate scale `1`.

Source: A. Lambert, *The genealogy of a sample from a binary branching process*,
arXiv:1710.02220v1, p. 6, equation (4) (constant-rate scale and its two cases). -/
theorem homogeneousScale_critical (b t : ℝ) : homogeneousScale b b t = 1 + b * t := by
  simp [homogeneousScale, mul_comm]

private theorem homogeneous_convolution (b d T t : ℝ) :
    (∫ s in 0..t, homogeneousScale b d s * deathKernel (fun _ _ => d) (T - t) (T - s)) =
      homogeneousScale b d t - exp ((b - d) * t) := by
  let F := homogeneousScale b d
  let E := fun s : ℝ => exp ((b - d) * s)
  let K := fun s : ℝ => exp (-((t - s) * d))
  have hE (s : ℝ) : HasDerivAt E ((b - d) * E s) s := by
    simpa [E, mul_comm] using (((hasDerivAt_id s).const_mul (b - d)).exp)
  have hK (s : ℝ) : HasDerivAt K (d * K s) s := by
    simpa [K, mul_comm] using ((((hasDerivAt_id s).const_sub t).mul_const d).neg.exp)
  have hF (s : ℝ) : HasDerivAt F (b * E s) s := hasDerivAt_homogeneousScale ..
  have hconv : (∫ s in 0..t, F s * (d * K s)) = F t - E t := by
    have hprim (s : ℝ) : HasDerivAt (fun y => (F y - E y) * K y) (F s * (d * K s)) s := by
      convert ((hF s).sub (hE s)).mul (hK s) using 1
      simp only [Pi.sub_apply]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hprim s)]
    · simp [F, E, K, homogeneousScale]
    · have hcF := continuous_iff_continuousAt.mpr fun s => (hF s).continuousAt
      have hcK := continuous_iff_continuousAt.mpr fun s => (hK s).continuousAt
      exact (hcF.mul (continuous_const.mul hcK)).intervalIntegrable _ _
  have hk (s : ℝ) : deathKernel (fun _ _ => d) (T - t) (T - s) = d * K s := by
    rw [deathKernel_const, show T - s - (T - t) = t - s by ring]
  simp_rw [hk]
  exact hconv

/-- Let `W(t) = 1 + ∫₀ᵗ b exp((b−d)s) ds`. Then `W(0) = 1` and, within `[0,T]`,
`W′(t) = b · (W(t) − ∫₀ᵗ W(s) d exp(−(t−s)d) ds)`. This holds for all real `b,d,T`,
including equal rates; it verifies a solution, not uniqueness or identification with a
random tree's inverse tail.

Source: A. Lambert, *The genealogy of a sample from a binary branching process*,
arXiv:1710.02220v1, pp. 5–6, Theorem 1 and equations (2)–(4) (finite-horizon differential
equation). -/
theorem homogeneousScale_solves (b d T : ℝ) :
    SolvesInverseTail (fun _ => b) (fun _ _ => d) T (homogeneousScale b d) := by
  refine ⟨by simp [homogeneousScale], fun t _ => ?_⟩
  rw [homogeneous_convolution, sub_sub_cancel]
  exact (hasDerivAt_homogeneousScale b d t).hasDerivWithinAt

/-- For real constants `b,d,T`, the scale `W(t) = 1 + ∫₀ᵗ b exp((b−d)s) ds` is continuous
on `[0,T]`. Set `R(u) = b (W(u) − ∫₀ᵘ W(s) d exp(−d(u−s)) ds)`. Then `R` is
interval-integrable from `0` to `T`, and `W(t) = 1 + ∫₀ᵗ R(u) du` for every `0 ≤ t ≤ T`.
This includes `t = 0`, `t = T`, and `b = d`. The integral identity does not assert uniqueness.

Source: A. Lambert, *The genealogy of a sample from a binary branching process*,
arXiv:1710.02220v1, p. 6, Theorem 1, equations (3)–(4) (differential equation and constant
rates; integrated here). -/
theorem homogeneousScale_solvesIntegratedTail (b d T : ℝ) :
    SolvesIntegratedTail (fun _ => b) (fun _ _ => d) T (homogeneousScale b d) := by
  have hc : Continuous (homogeneousScale b d) := continuous_iff_continuousAt.mpr
    fun t => (hasDerivAt_homogeneousScale b d t).continuousAt
  have hr : Continuous (fun u : ℝ => b * exp ((b - d) * u)) := by fun_prop
  unfold SolvesIntegratedTail
  dsimp only
  simp_rw [homogeneous_convolution, sub_sub_cancel]
  exact ⟨hc.continuousOn, hr.intervalIntegrable 0 T, fun _ _ => rfl⟩

end MathlibExt.Probability.ReducedSplitting
