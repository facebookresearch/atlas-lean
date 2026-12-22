/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import MathlibExt.Probability.Distributions.ExponentialMoments
import MathlibExt.Probability.Distributions.GammaMoments

/-!
# Bursty protein networks: rates, drift and forward operator

The burst rates have strict bounds and signed coordinate derivatives. The deterministic
field has a fixed-point description of its zeros. For one unregulated gene, the gamma
density satisfies the stationary balance equation on the positive half-line and its
mean is the deterministic equilibrium.

The model definitions follow the ATLAS roadmap page *Bursty protein network model and
its master equation*, sections Model, Master equation and Deterministic limit and basins.
-/

public section

open ProbabilityTheory Real

namespace Biology

/-- A network on `n` genes with basal inputs `β`, interaction weights `θ` (row `i` receives
input from column `j`), strict rate limits `0 < k₀ < k₁`, positive exponential burst-size
rates `c` and positive degradation rates `d`. All rate conditions are coordinatewise. -/
structure BurstyProteinNetwork (n : ℕ) where
  β : Fin n → ℝ
  θ : Fin n → Fin n → ℝ
  k₀ : Fin n → ℝ
  k₁ : Fin n → ℝ
  c : Fin n → ℝ
  d : Fin n → ℝ
  basal_pos : ∀ i, 0 < k₀ i
  rate_lt : ∀ i, k₀ i < k₁ i
  sizeRate_pos : ∀ i, 0 < c i
  decay_pos : ∀ i, 0 < d i

namespace BurstyProteinNetwork

variable {n : ℕ} (N : BurstyProteinNetwork n)

/-- The burst rate of gene `i` interpolates between its two limits by the logistic sigmoid
of its basal input plus the weighted sum of all protein levels. The formula extends from
nonnegative concentrations to every real vector `x`. -/
noncomputable def burstRate (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  N.k₀ i + (N.k₁ i - N.k₀ i) * sigmoid (N.β i + ∑ j, N.θ i j * x j)

/-- At any real state, the increment above the lower rate limit equals the rate span
divided by one plus the exponential of the negated total input. -/
theorem burstRate_eq (x : Fin n → ℝ) (i : Fin n) :
    N.burstRate x i = N.k₀ i + (N.k₁ i - N.k₀ i) /
      (1 + exp (-(N.β i + ∑ j, N.θ i j * x j))) := by
  rw [burstRate, sigmoid_def, div_eq_mul_inv]

/-- At every real state the burst rate lies strictly between the two limits for that gene. -/
theorem burstRate_mem_Ioo (x : Fin n → ℝ) (i : Fin n) :
    N.burstRate x i ∈ Set.Ioo (N.k₀ i) (N.k₁ i) := by
  have hd := sub_pos.mpr (N.rate_lt i)
  unfold burstRate
  refine ⟨lt_add_of_pos_right _ (mul_pos hd (sigmoid_pos _)), ?_⟩
  rw [← lt_sub_iff_add_lt']
  exact mul_lt_of_lt_one_right hd (sigmoid_lt_one _)

/-- At every real state, the partial derivative of burst rate `i` with respect to level `j`
exists and equals a strictly positive multiple of `θ i j`, including when the weight is zero. -/
theorem hasDerivAt_burstRate (x : Fin n → ℝ) (i j : Fin n) :
    ∃ s : ℝ, 0 < s ∧
      HasDerivAt (fun z => N.burstRate (Function.update x j z) i) (s * N.θ i j) (x j) := by
  let b := ∑ l ∈ Finset.univ.erase j, N.θ i l * x l
  have h (z : ℝ) : ∑ l, N.θ i l * Function.update x j z l = N.θ i j * z + b := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun l hl => by
      rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]
  let a := N.β i + (N.θ i j * x j + b)
  refine ⟨(N.k₁ i - N.k₀ i) * (sigmoid a * (1 - sigmoid a)),
    mul_pos (sub_pos.mpr (N.rate_lt i))
      (mul_pos (sigmoid_pos a) (sub_pos.mpr (sigmoid_lt_one a))), ?_⟩
  simp_rw [burstRate, h]
  have ha := (((hasDerivAt_id' (x j)).const_mul (N.θ i j)).add_const b).const_add (N.β i)
  simp only [mul_one] at ha
  have hs := (hasDerivAt_sigmoid a).comp (x j) ha
  rw [mul_assoc]
  exact (hs.const_mul (N.k₁ i - N.k₀ i)).const_add (N.k₀ i)

/-- The deterministic drift at any real state is the burst rate divided by the burst-size
rate, minus the linear degradation rate times the level. -/
noncomputable def drift (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  N.burstRate x i / N.c i - N.d i * x i

/-- At any real state the deterministic drift is the burst intensity times the mean of the
exponential jump law, less the degradation flux. -/
theorem drift_eq_mean_jump_sub_decay (x : Fin n → ℝ) (i : Fin n) :
    N.drift x i = N.burstRate x i * (∫ h, h ∂expMeasure (N.c i)) - N.d i * x i := by
  rw [drift, integral_id_expMeasure (N.sizeRate_pos i), div_eq_mul_inv]

/-- A real state has zero deterministic drift exactly when every level equals its burst rate
divided by the product of its burst-size rate and its degradation rate. -/
theorem drift_eq_zero_iff (x : Fin n → ℝ) :
    N.drift x = 0 ↔ ∀ i, x i = N.burstRate x i / (N.c i * N.d i) := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  change N.burstRate x i / N.c i - N.d i * x i = 0 ↔ _
  rw [sub_eq_zero, div_mul_eq_div_div, eq_div_iff (N.decay_pos i).ne', mul_comm]
  exact eq_comm

/-- The forward operator on a spatial density `u` at state `x`. Each coordinate contributes
its degradation flux derivative, gain from a positive exponential jump from a lower level,
and loss at the current burst rate. The physical domain is the nonnegative orthant. The
formula uses real extensions, with zero for undefined derivatives and nonintegrable integrals. -/
noncomputable def masterOperator (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, (deriv (fun z => N.d i * z * u (Function.update x i z)) (x i) +
    (∫ h in 0..x i, let y := Function.update x i (x i - h)
                    N.burstRate y i * u y * exponentialPDFReal (N.c i) h) -
    N.burstRate x i * u x)

/-- At a nonnegative state the forward operator on a real function `u` is the sum of the
partial derivatives of the degradation fluxes and the net burst gains. For coordinate `i`,
the gain integrates the incoming rate times `u` at level `x i - h` against the kernel
`c i * exp (-(c i * h))` from zero to `x i`; the loss is the local rate times `u`.
Undefined derivatives and nonintegrable integrals have value zero. -/
theorem masterOperator_of_nonneg (u : (Fin n → ℝ) → ℝ) {x : Fin n → ℝ} (hx : 0 ≤ x) :
    N.masterOperator u x =
      ∑ i, (deriv (fun z => N.d i * z * u (Function.update x i z)) (x i) +
        (∫ h in 0..x i, let y := Function.update x i (x i - h)
                        N.burstRate y i * u y * (N.c i * exp (-(N.c i * h)))) -
        N.burstRate x i * u x) := by
  unfold masterOperator
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  apply intervalIntegral.integral_congr
  intro h hh
  rw [Set.uIcc_of_le (show 0 ≤ x i from hx i)] at hh
  simp [exponentialPDFReal, gammaPDFReal, hh.1]

private lemma gamma_flux {x : ℝ} (hx : 0 < x) (a c d : ℝ) :
    HasDerivAt (fun y => d * y * gammaPDFReal a c y)
      (d * (a - c * x) * gammaPDFReal a c x) x := by
  have hp := (hasDerivAt_rpow_const (p := a) (Or.inl hx.ne')).const_mul (d * (c ^ a / Gamma a))
  have he := ((hasDerivAt_id' x).const_mul c).neg.exp
  have ht := hp.mul he
  convert (ht.congr_of_eventuallyEq (f₁ := fun y => d * y * gammaPDFReal a c y) ?_) using 1
  · simp only [Pi.neg_apply, gammaPDFReal, ite_eq_left hx.le, rpow_sub_one hx.ne']
    field_simp
    ring
  · filter_upwards [lt_mem_nhds hx] with y hy
    simp only [Pi.mul_apply, Pi.neg_apply, gammaPDFReal, ite_eq_left hy.le, rpow_sub_one hy.ne']
    field_simp

private lemma gamma_gain {x a : ℝ} (hx : 0 < x) (ha : 0 < a) (k c : ℝ) :
    (∫ h in 0..x, k * gammaPDFReal a c (x - h) * exponentialPDFReal c h) =
      k / a * c * x * gammaPDFReal a c x := by
  let C := c ^ a / Gamma a
  calc
    _ = ∫ h in 0..x, (k * C * c * exp (-(c * x))) * (x - h) ^ (a - 1) := by
      apply intervalIntegral.integral_congr
      intro h hh
      rw [Set.uIcc_of_le hx.le] at hh
      simp only [exponentialPDFReal, gammaPDFReal, ite_eq_left (sub_nonneg.mpr hh.2),
        ite_eq_left hh.1, rpow_one, Gamma_one, div_one, sub_self, rpow_zero, mul_one]
      have he : exp (-(c * x)) = exp (-(c * (x - h))) * exp (-(c * h)) := by
        rw [← exp_add]
        congr 1
        ring
      rw [he]
      dsimp [C]
      ring
    _ = k * C * c * exp (-(c * x)) * (x ^ a / a) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun y : ℝ => y ^ (a - 1)) x,
        sub_self, sub_zero, integral_rpow (Or.inl (by linarith : -1 < a - 1)),
        sub_add_cancel, Real.zero_rpow ha.ne', sub_zero]
    _ = _ := by
      rw [gammaPDFReal, ite_eq_left hx.le, rpow_sub_one hx.ne']
      dsimp [C]
      field_simp

variable (M : BurstyProteinNetwork 1)

private lemma constant_rate (hθ : M.θ 0 0 = 0) (x : Fin 1 → ℝ) :
    M.burstRate x 0 = M.burstRate 0 0 := by
  simp [burstRate, hθ]

/-- For one gene with zero self-interaction, let `k` be its constant burst rate. The gamma
density of shape `k / d` and rate `c` has zero forward operator at every positive level.
This is pointwise balance, not a uniqueness assertion. -/
theorem masterOperator_gamma (hθ : M.θ 0 0 = 0) (x : Fin 1 → ℝ) (hx : 0 < x 0) :
    M.masterOperator (fun y => gammaPDFReal (M.burstRate 0 0 / M.d 0) (M.c 0) (y 0)) x = 0 := by
  have hk := (M.basal_pos 0).trans (M.burstRate_mem_Ioo 0 0).1
  have hd := M.decay_pos 0
  have ha := div_pos hk hd
  simp only [masterOperator, Fin.sum_univ_one, Function.update_self, M.constant_rate hθ]
  rw [(gamma_flux hx _ _ _).deriv, gamma_gain hx ha]
  field_simp
  ring

/-- For one gene with zero self-interaction and constant burst rate `k`, the constant vector
whose entry is the mean of the gamma law of shape `k / d` and rate `c` has zero drift. -/
theorem drift_gamma_mean (hθ : M.θ 0 0 = 0) :
    M.drift (fun _ => ∫ y, y ∂gammaMeasure (M.burstRate 0 0 / M.d 0) (M.c 0)) = 0 := by
  have hk := (M.basal_pos 0).trans (M.burstRate_mem_Ioo 0 0).1
  rw [M.drift_eq_zero_iff, integral_id_gammaMeasure (div_pos hk (M.decay_pos 0)) (M.sizeRate_pos 0)]
  intro i
  rw [Subsingleton.elim i 0, div_div, mul_comm]
  simp only [M.constant_rate hθ]

end BurstyProteinNetwork

end Biology
