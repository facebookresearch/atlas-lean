/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.OttAntonsenDensity
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theta neurons on a ring and their Ott–Antonsen field

Laing and Omel'chenko's finite ring and continuum equation use the same pulse. Multiplication by
`1 - cos θ` shifts a Fourier mode by one in each direction. This gives the entire pulse polynomial,
including its boundary values, without integrating a singular density at a synchronized state.
A Poisson integral identifies its values on the open disk with angular averages. The same integral
applied to the lifted phase velocity gives the local drift. Changing variables in the real
Lorentzian measure and applying the disk mean-value theorem evaluates the population order at the
upper pole. Applying this to the regularized time derivative closes the field equation from the
real-frequency conditional dynamics. None of these identities asserts finite-ring convergence.

## References

* C. R. Laing and O. E. Omel'chenko, *Periodic solutions in next generation neural field models*,
  Biological Cybernetics **117** (2023), 259–274, §1, https://doi.org/10.1007/s00422-023-00969-6.
-/

@[expose] public section

namespace Domains.Biology.Neuroscience.ThetaNeuronOttAntonsen

open Complex MeasureTheory Metric ProbabilityTheory
open scoped Real NNReal
open WantedExt.Biology.Neuroscience.OttAntonsenWanted (poissonDensity)
open Domains.Biology.Neuroscience.OttAntonsenDensity (poissonDensity_eq_div_norm_sq)

noncomputable section

/-- For a natural pulse exponent `n`, the unit-mean normalizing coefficient is
`aₙ = 2π / ∫₀²π (1 − cos θ)ⁿ dθ`. The case `n = 0` is the constant pulse.

Sources: Laing and Omel'chenko (2023), §1, normalization following Eq. (2). -/
def pulseScale (n : ℕ) : ℝ := 2 * π / ∫ θ in (0 : ℝ)..2 * π, (1 - Real.cos θ) ^ n

/-- The normalized synaptic pulse of natural exponent `n` at the real phase `θ` is
`aₙ (1 − cos θ)ⁿ`, with unit angular mean.

Sources: Laing and Omel'chenko (2023), §1, following Eq. (2). -/
def pulse (n : ℕ) (θ : ℝ) : ℝ := pulseScale n * (1 - Real.cos θ) ^ n

/-- For every natural `n`, the pulse has integral `2π` over one full turn.

Sources: Laing and Omel'chenko (2023), §1, normalization following Eq. (2). -/
theorem integral_pulse (n : ℕ) : (∫ θ in (0 : ℝ)..2 * π, pulse n θ) = 2 * π := by
  have h : 0 < ∫ θ in (0 : ℝ)..2 * π, (1 - Real.cos θ) ^ n := by
    apply intervalIntegral.integral_pos (by positivity) (by fun_prop)
    · exact fun x _ ↦ pow_nonneg (sub_nonneg.mpr (Real.cos_le_one x)) _
    · refine ⟨π, ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩, ?_⟩
      simp
  simp only [pulse, intervalIntegral.integral_const_mul, pulseScale, div_mul_cancel₀ _ h.ne']

/-- For real `A`, the ring coupling is the `2π`-periodic kernel `(1 + A cos x)/(2π)`.

Sources: Laing and Omel'chenko (2023), Eq. (3). -/
def cosineKernel (A : ℝ) : {K : ℝ → ℝ // Function.Periodic K (2 * π)} :=
  ⟨fun x ↦ (1 + A * Real.cos x) / (2 * π), fun x ↦ by simp only [Real.cos_add_two_pi]⟩

/-- For a ring of `N` cells, real location `η₀` and positive half-width `γ`, the law of the
excitability vector is the product of `N` Cauchy laws with location `η₀` and scale `γ`.

Hypotheses:
* The Lorentzian half-width is strictly positive.

Sources: Laing and Omel'chenko (2023), §1, Lorentzian density between Eqs. (2) and (3). -/
def excitabilityLaw (N : ℕ) (η₀ : ℝ) (γ : {r : ℝ // 0 < r}) : Measure (Fin N → ℝ) :=
  Measure.pi fun _ ↦ cauchyMeasure η₀ ⟨γ.val, γ.property.le⟩

/-- For `N > 0` equally spaced cells, a `2π`-periodic kernel `K`, natural exponent `n`, real
phases `θ`, and cell `j`, the unscaled input is `(2π/N) ∑ₖ K(2π(j−k)/N) Pₙ(θₖ)`.

Hypotheses:
* The kernel is `2π`-periodic.
* The distinguished cell `j : Fin N` entails `N > 0`.

Sources: Laing and Omel'chenko (2023), Eq. (2) and the definition of `Kⱼₖ` before Eq. (3). -/
def ringInput {N : ℕ} (K : {f : ℝ → ℝ // Function.Periodic f (2 * π)}) (n : ℕ)
    (θ : Fin N → ℝ) (j : Fin N) : ℝ :=
  (2 * π / N) * ∑ k, K.val (2 * π * ((j.val : ℝ) - k.val) / N) * pulse n (θ k)

/-- For a nonempty ring indexed by `Fin N`, with periodic kernel `K`, exponent `n`, real coupling
`κ`, and fixed excitabilities `η`, the time-dependent real phase lifts `θ` solve the network if
each `θⱼ` has derivative `1 − cos θⱼ + (1 + cos θⱼ)(ηⱼ + κ Iⱼ)` at every time.

Hypotheses:
* The kernel is `2π`-periodic.

Sources: Laing and Omel'chenko (2023), Eqs. (1)–(3). -/
def IsRingSolution {N : ℕ} (K : {f : ℝ → ℝ // Function.Periodic f (2 * π)}) (n : ℕ)
    (κ : ℝ) (η : Fin N → ℝ) (θ : ℝ → Fin N → ℝ) : Prop :=
  0 < N ∧ ∀ t j, HasDerivAt (fun s ↦ θ s j)
    (1 - Real.cos (θ t j) + (1 + Real.cos (θ t j)) * (η j + κ * ringInput K n (θ t) j)) t

/-- Given `N` ring phases and a finite neighborhood `s`, the empirical local order parameter is
`|s|⁻¹ ∑ⱼ∈ₛ exp(iθⱼ)`. It is zero on the empty neighborhood by the finite-mean convention.

Sources: Laing and Omel'chenko (2023), §1 after Eq. (5), local average of the unit phasors. -/
def neighborhoodOrder {N : ℕ} (θ : Fin N → ℝ) (s : Finset (Fin N)) : ℂ :=
  s.expect fun j ↦ exp (θ j * I)

/-- For any finite neighborhood of any ring of `N` phases, its empirical order parameter has
norm at most one. This includes a fully synchronized neighborhood and the empty neighborhood.

Sources: Laing and Omel'chenko (2023), §1 after Eq. (5); finite bound derived here. -/
theorem norm_neighborhoodOrder_le_one {N : ℕ} (θ : Fin N → ℝ) (s : Finset (Fin N)) :
    ‖neighborhoodOrder θ s‖ ≤ 1 := by
  rw [neighborhoodOrder, Finset.expect_eq_sum_div_card, norm_div, norm_natCast]
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  simpa only [norm_exp_ofReal_mul_I, Finset.sum_const, nsmul_eq_mul, mul_one] using
    norm_sum_le s (fun j ↦ exp (θ j * I))

/-- For a real angular density `ρ`, its local complex order parameter is the first moment
`∫₀²π ρ(θ) exp(iθ) dθ`. It is a phase average when `ρ` is a probability density.

Sources: Laing and Omel'chenko (2023), §1, interpretation of `z` after Eq. (5). -/
def localOrder (ρ : ℝ → ℝ) : ℂ := ∫ θ in (0 : ℝ)..2 * π, (ρ θ : ℂ) * exp (θ * I)

/-- For natural `n` and integer `k`, the holomorphic polynomial extending the cosine mode of the
pulse has base `z^|k|`; each step subtracts half the sum of the two adjacent modes. Its real
part at `exp(iθ)` is `(1−cos θ)ⁿ cos(kθ)`.

Sources: Laing and Omel'chenko (2023), Fourier expansion after Eq. (5); recurrence derived here. -/
def pulseMode : ℕ → ℤ → ℂ → ℂ
  | 0, k, z => z ^ k.natAbs
  | n + 1, k, z => pulseMode n k z - (pulseMode n (k + 1) z + pulseMode n (k - 1) z) / 2

private theorem mode_diff (n : ℕ) (k : ℤ) : Differentiable ℂ (pulseMode n k) := by
  induction n generalizing k with
  | zero => exact differentiable_id.pow _
  | succ n ih => exact (ih k).sub (((ih (k + 1)).add (ih (k - 1))).div_const 2)

private theorem mode_circle (n : ℕ) (k : ℤ) (θ : ℝ) :
    (pulseMode n k (exp (θ * I))).re = (1 - Real.cos θ) ^ n * Real.cos (k * θ) := by
  induction n generalizing k with
  | zero =>
    have h (m : ℕ) : (exp (θ * I) ^ m).re = Real.cos ((m : ℝ) * θ) := by
      rw [← exp_nat_mul, ← mul_assoc, ← ofReal_natCast, ← ofReal_mul, exp_ofReal_mul_I_re]
    simp only [pulseMode, h, pow_zero, one_mul]
    cases k with
    | ofNat m => simp [Int.natAbs]
    | negSucc m =>
      simp only [Int.natAbs_negSucc, Nat.cast_succ, Int.cast_negSucc]
      rw [neg_mul, Real.cos_neg]
  | succ n ih =>
    simp only [pulseMode, sub_re, div_ofNat_re, add_re, ih, Int.cast_add, Int.cast_one,
      Int.cast_sub, add_mul, sub_mul, one_mul, Real.cos_add, Real.cos_sub, pow_succ]
    ring

/-- For natural `n`, `Hₙ(z)` is the real polynomial obtained by extending the normalized pulse
from the circle: replace each Fourier cosine `cos(kθ)` by `Re(z^|k|)`. The formula includes
fully synchronized boundary states, not just points admitting a Poisson density.

Sources: Laing and Omel'chenko (2023), §1, finite Fourier expansion following Eq. (5). -/
def meanPulse (n : ℕ) (z : ℂ) : ℝ := pulseScale n * (pulseMode n 0 z).re

/-- For every exponent and real angle, the pulse polynomial at `z = exp(iθ)` is the pulse at
that phase, including at the firing phase `π`.

Sources: Laing and Omel'chenko (2023), §1 after Eqs. (2), (5); boundary identity derived here. -/
theorem meanPulse_on_circle (n : ℕ) (θ : ℝ) : meanPulse n (exp (θ * I)) = pulse n θ := by
  simp [meanPulse, mode_circle, pulse]

private theorem raw_poisson_average (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    (∫ θ in (0 : ℝ)..2 * π,
      poissonDensity ((starRingEnd ℂ) z) θ * (1 - Real.cos θ) ^ n) = (pulseMode n 0 z).re := by
  have hh : InnerProductSpace.HarmonicOnNhd (fun w ↦ (pulseMode n 0 w).re)
      (closedBall (0 : ℂ) 1) := fun w _ ↦ ((mode_diff n 0).analyticAt w).harmonicAt_re
  have h := hh.circleAverage_poissonKernel_smul (mem_ball_zero_iff.mpr hz)
  have hc (θ : ℝ) : circleMap (0 : ℂ) 1 θ = exp (θ * I) := by simp [circleMap]
  rw [Real.circleAverage_def, ← intervalIntegral.integral_smul] at h
  simpa only [poissonDensity, conj_conj, Pi.smul_apply', smul_eq_mul, hc, mode_circle,
    Int.cast_zero, zero_mul, Real.cos_zero, mul_one, div_eq_inv_mul, mul_assoc] using h

/-- For any natural exponent and any `z` strictly inside the disk, the angular integral of `Pₙ`
against the unit-mass Poisson density with first moment `z` equals `Hₙ(z)`.

Hypotheses:
* `‖z‖ < 1`.

Sources: Laing and Omel'chenko (2023), §1, expression for `Hₙ` after Eq. (5). -/
theorem integral_pulse_poissonDensity (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    (∫ θ in (0 : ℝ)..2 * π, poissonDensity ((starRingEnd ℂ) z) θ * pulse n θ) =
      meanPulse n z := by
  simp only [pulse, meanPulse, mul_left_comm (poissonDensity _ _) (pulseScale n),
    intervalIntegral.integral_const_mul, raw_poisson_average n hz]

private theorem scale_two : pulseScale 2 = 2 / 3 := by
  have h := raw_poisson_average 2 (z := 0) (by simp)
  have hd (θ : ℝ) : poissonDensity 0 θ = (2 * π)⁻¹ := by
    simp [poissonDensity_eq_div_norm_sq, one_div]
  simp only [map_zero, hd, intervalIntegral.integral_const_mul] at h
  have hm : (pulseMode 2 0 0).re = 3 / 2 := by
    norm_num [pulseMode, div_ofNat_re, sub_re, add_re]
  rw [hm] at h
  unfold pulseScale
  have hp : 2 * π ≠ 0 := by positivity
  have h' : (∫ θ in (0 : ℝ)..2 * π, (1 - Real.cos θ) ^ 2) = 2 * π * (3 / 2) := by
    calc
      _ = (2 * π) * ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, (1 - Real.cos θ) ^ 2) := by
        rw [← mul_assoc, mul_inv_cancel₀ hp, one_mul]
      _ = _ := by rw [h]
  rw [h']
  field_simp

/-- For every complex `z`, the quadratic pulse polynomial, viewed as a complex number, is
`(2/3)[3/2 − (z + conj z) + (z² + conj(z)²)/4]`.

Sources: Laing and Omel'chenko (2023), §1, explicit `n = 2` formula after Eq. (5). -/
theorem meanPulse_two (z : ℂ) : (meanPulse 2 z : ℂ) =
    (2 / 3 : ℂ) * (3 / 2 - (z + (starRingEnd ℂ) z) + (z ^ 2 + (starRingEnd ℂ) z ^ 2) / 4) := by
  apply Complex.ext <;>
    norm_num [meanPulse, scale_two, pulseMode, sub_re, add_re, sub_im, add_im, div_ofNat_re,
      div_ofNat_im, mul_re, mul_im, pow_two] <;> ring

/-- For a periodic coupling kernel `K` and real spatial activity `u`, the ring convolution at
`x` is `∫₀²π K(x−y)u(y) dy` (no extra factor `1/(2π)`).

Hypotheses:
* The kernel is `2π`-periodic.

Sources: Laing and Omel'chenko (2023), Eq. (5). -/
def ringConvolution (K : {f : ℝ → ℝ // Function.Periodic f (2 * π)}) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..2 * π, K.val (x - y) * u y

/-- For real `η₀, κ`, positive Lorentzian half-width `γ`, natural pulse exponent `n`, a periodic
kernel `K`, and a spatial order profile `z`, the continuum drift at `x`, writing `a = z(x)` and
`J = (K ∗ Hₙ(z))(x)`, is `((iη₀−γ)(1+a)²−i(1−a)²)/2 + iκ(1+a)²J/2`.

Hypotheses:
* The kernel is `2π`-periodic.
* The Lorentzian half-width is strictly positive.

Sources: Laing and Omel'chenko (2023), Eqs. (4)–(5). -/
def field (K : {f : ℝ → ℝ // Function.Periodic f (2 * π)}) (n : ℕ) (η₀ κ : ℝ)
    (γ : {r : ℝ // 0 < r}) (z : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((I * η₀ - γ.val) * (1 + z x) ^ 2 - I * (1 - z x) ^ 2) / 2 +
    I * κ / 2 * (1 + z x) ^ 2 * ringConvolution K (fun y ↦ meanPulse n (z y)) x

/-- For periodic `K`, natural `n`, real `η₀, κ`, positive `γ`, the order field `z(t,x)` is a
physical solution when each spatial profile is `2π`-periodic and disk-valued, each convolution
integrand is integrable over one turn, and the time derivative at every `t,x` equals the
nonlocal drift.

Hypotheses:
* The kernel is `2π`-periodic.
* The Lorentzian half-width is strictly positive.

Sources: Laing and Omel'chenko (2023), Eqs. (4)–(5) and the closed-disk condition following them. -/
def IsFieldSolution (K : {f : ℝ → ℝ // Function.Periodic f (2 * π)}) (n : ℕ) (η₀ κ : ℝ)
    (γ : {r : ℝ // 0 < r}) (z : ℝ → ℝ → ℂ) : Prop :=
  ∀ t, Function.Periodic (z t) (2 * π) ∧ ∀ x, ‖z t x‖ ≤ 1 ∧
    IntervalIntegrable (fun y ↦ K.val (x - y) * meanPulse n (z t y)) volume 0 (2 * π) ∧
    HasDerivAt (fun s ↦ z s x) (field K n η₀ κ γ (z t) x) t

-- The holomorphic polynomial interpolating d(exp(iθ))/dt on the phase circle.
private def lifted (η z : ℂ) : ℂ := I / 2 * (η * (1 + z) ^ 2 - (1 - z) ^ 2)

private theorem lifted_circle (η : ℂ) (θ : ℝ) : lifted η (exp (θ * I)) =
    I * exp (θ * I) * (1 - (Real.cos θ : ℂ) + (1 + (Real.cos θ : ℂ)) * η) := by
  let e := exp (θ * I)
  have he : (starRingEnd ℂ) e * e = 1 := by simp [conj_mul', e, norm_exp_ofReal_mul_I]
  have hc : e + (starRingEnd ℂ) e = 2 * (Real.cos θ : ℂ) := by
    rw [Complex.add_conj, show e.re = Real.cos θ from exp_ofReal_mul_I_re θ,
      ofReal_mul, ofReal_ofNat]
  have h : e ^ 2 + 1 = 2 * (Real.cos θ : ℂ) * e := by
    rw [← hc, add_mul, he, pow_two]
  change I / 2 * (η * (1 + e) ^ 2 - (1 - e) ^ 2) =
    I * e * (1 - (Real.cos θ : ℂ) + (1 + (Real.cos θ : ℂ)) * η)
  linear_combination (I * η / 2 - I / 2) * h

/-- On a nonempty finite ring solution, each phasor `exp(iθⱼ)` has the quadratic lifted
derivative `i[(ηⱼ+κIⱼ)(1+exp(iθⱼ))² − (1−exp(iθⱼ))²]/2` at every time.

Hypotheses:
* The kernel is `2π`-periodic.
* The phases solve the nonempty finite ring system for the given excitabilities and coupling.

Sources: Laing and Omel'chenko (2023), Eqs. (1)–(2); phasor identity derived here. -/
theorem ring_phasor_derivative {N : ℕ} {K : {f : ℝ → ℝ // Function.Periodic f (2 * π)}}
    {n : ℕ} {κ : ℝ} {η : Fin N → ℝ} {θ : ℝ → Fin N → ℝ} (hθ : IsRingSolution K n κ η θ)
    (t : ℝ) (j : Fin N) :
    let e := exp ((θ t j : ℂ) * I)
    HasDerivAt (fun s ↦ exp ((θ s j : ℂ) * I))
      (I / 2 * (((η j + κ * ringInput K n (θ t) j : ℝ) : ℂ) * (1 + e) ^ 2 - (1 - e) ^ 2)) t := by
  change HasDerivAt _ (lifted _ _) _
  rw [lifted_circle]
  convert ((hθ.2 t j).ofReal_comp.mul_const I).cexp using 1
  push_cast
  ring

/-- For a periodic kernel `K`, natural `n`, real `η₀,κ`, positive `γ` and `‖z(x)‖ < 1`,
averaging the lifted phase velocity at `x` against its Poisson density at the upper pole
`η₀+iγ` gives exactly the Ott–Antonsen field, with input `J = (K ∗ Hₙ(z))(x)`.
This is an identity on the ansatz, not convergence of finite rings to that ansatz.

Hypotheses:
* The kernel is `2π`-periodic.
* The Lorentzian half-width is strictly positive.
* `‖z x‖ < 1` at the point of evaluation.

Sources: Laing and Omel'chenko (2023), §1, Eqs. (1)–(5); angular integral derived here. -/
theorem poisson_average_drift (K : {f : ℝ → ℝ // Function.Periodic f (2 * π)})
    (n : ℕ) (η₀ κ : ℝ) (γ : {r : ℝ // 0 < r}) (z : ℝ → ℂ) (x : ℝ) (hz : ‖z x‖ < 1) :
    let a : ℂ := η₀ + (γ.val : ℂ) * I + κ * ringConvolution K (fun y ↦ meanPulse n (z y)) x
    (∫ θ in (0 : ℝ)..2 * π, (poissonDensity ((starRingEnd ℂ) (z x)) θ : ℂ) *
      (I * exp (θ * I) * (1 - (Real.cos θ : ℂ) + (1 + (Real.cos θ : ℂ)) * a))) =
      field K n η₀ κ γ z x := by
  intro a
  simp_rw [← lifted_circle]
  have hd : Differentiable ℂ (lifted a) := by unfold lifted; fun_prop
  have h := hd.diffContOnCl.circleAverage_poissonKernel_smul (mem_ball_zero_iff.mpr hz)
  have hc (θ : ℝ) : circleMap (0 : ℂ) 1 θ = exp (θ * I) := by simp [circleMap]
  rw [Real.circleAverage_def, ← intervalIntegral.integral_smul] at h
  have hav : (∫ θ in (0 : ℝ)..2 * π, (poissonDensity ((starRingEnd ℂ) (z x)) θ : ℂ) *
      lifted a (exp (θ * I))) = lifted a (z x) := by
    simpa only [poissonDensity, conj_conj, Pi.smul_apply', hc, div_eq_inv_mul,
      Complex.real_smul, ofReal_mul, mul_assoc] using h
  rw [hav]
  dsimp [lifted, field, a]
  linear_combination (γ.val : ℂ) * (1 + z x) ^ 2 / 2 * I_sq

/-- The algebraic coordinate `W = (1−conj z)/(1+conj z)` is defined by total division.
For `‖z‖ < 1`, `Re W / π` is the strictly positive firing flux and `Im W` the principal-value
mean voltage. At a synchronized phase other than `−1`, `W` is purely imaginary. The totalized
value at the pole `−1` and values outside the closed disk have no firing-rate interpretation.

Sources: Laing and Omel'chenko (2023), §1 after Eq. (5). -/
def rateVoltage (z : ℂ) : ℂ := (1 - (starRingEnd ℂ) z) / (1 + (starRingEnd ℂ) z)

/-- At every complex `z`, the real and imaginary parts of the totalized coordinate are
`(1−|z|²)/|1+z|²` and `2 Im(z)/|1+z|²`. The positive firing-flux interpretation requires `‖z‖ < 1`.

Sources: Laing and Omel'chenko (2023), §1 after Eq. (5); component formulas derived here. -/
theorem rateVoltage_components (z : ℂ) : (rateVoltage z).re = (1 - ‖z‖ ^ 2) / ‖1 + z‖ ^ 2 ∧
    (rateVoltage z).im = 2 * z.im / ‖1 + z‖ ^ 2 := by
  simp only [rateVoltage, Complex.div_re, Complex.div_im, ← normSq_eq_norm_sq, normSq_apply,
    add_re, sub_re, add_im, sub_im, conj_re, conj_im, one_re, one_im, zero_add, zero_sub]
  constructor <;> ring

/-- For `‖z‖ < 1`, flux through the firing phase is its velocity `2` times the local angular
Poisson density there. This equals `Re(W)/π`, and `Re(W)` is strictly positive.

Hypotheses:
* `‖z‖ < 1`.

Sources: Laing and Omel'chenko (2023), §1 after Eq. (5), firing-rate interpretation. -/
theorem firing_flux {z : ℂ} (hz : ‖z‖ < 1) :
    2 * poissonDensity ((starRingEnd ℂ) z) π = (rateVoltage z).re / π ∧ 0 < (rateVoltage z).re := by
  have hn : 1 + z ≠ 0 := by
    intro h
    have : z = -1 := by linear_combination h
    simp [this] at hz
  rw [(rateVoltage_components z).1, poissonDensity_eq_div_norm_sq, exp_pi_mul_I, norm_conj]
  have he : 1 - (starRingEnd ℂ) z * -1 = (starRingEnd ℂ) (1 + z) := by simp
  rw [he, norm_conj]
  constructor
  · field_simp
  · exact div_pos (by nlinarith [norm_nonneg z]) (sq_pos_of_pos (norm_pos_iff.mpr hn))

/-- For a solution of the periodic disk-valued field with integrable coupling, real `κ,η₀` and
positive `γ`, at any `(t,x)` with `z(t,x) ≠ −1`, the voltage coordinate has time derivative
`γ + i[η₀ + κ(K ∗ Hₙ)(x) − W²]` (the QIF Riccati equation).

Hypotheses:
* The kernel is `2π`-periodic.
* The Lorentzian half-width is strictly positive.
* `z` solves the disk-valued field equation with periodic profiles and integrable input.
* `z t x ≠ −1`.

Sources: Laing and Omel'chenko (2023), §1, Eqs. (4)–(5) and the coordinate `W`;
transformed equation derived here. -/
theorem rateVoltage_derivative {K : {f : ℝ → ℝ // Function.Periodic f (2 * π)}} {n : ℕ}
    {η₀ κ : ℝ} {γ : {r : ℝ // 0 < r}} {z : ℝ → ℝ → ℂ} (hs : IsFieldSolution K n η₀ κ γ z)
    (t x : ℝ) (hz : z t x ≠ -1) : HasDerivAt (fun s ↦ rateVoltage (z s x))
      (γ.val + I * (η₀ + κ * ringConvolution K (fun y ↦ meanPulse n (z t y)) x -
        rateVoltage (z t x) ^ 2)) t := by
  have hc : HasDerivAt (fun s ↦ (starRingEnd ℂ) (z s x))
      ((starRingEnd ℂ) (field K n η₀ κ γ (z t) x)) t :=
    conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t ((hs t).2 x).2.2
  have hden : 1 + (starRingEnd ℂ) (z t x) ≠ 0 := by
    intro h
    have h' := congrArg (starRingEnd ℂ) h
    simp only [map_add, map_one, conj_conj, map_zero] at h'
    exact hz (by linear_combination h')
  apply ((hc.const_sub 1).fun_div (hc.const_add 1) hden).congr_deriv
  simp only [rateVoltage, field, map_add, map_div₀, map_sub, map_mul, map_pow, map_one,
    map_ofNat, conj_ofReal, conj_I]
  field_simp [hden]
  ring

private theorem phasor_voltage (v : ℝ) :
    exp (((2 * Real.arctan v : ℝ) : ℂ) * I) * (1 - v * I) = 1 + v * I := by
  have hs : Real.sin (Real.arctan v) = v * Real.cos (Real.arctan v) := by
    apply (div_eq_iff (Real.cos_arctan_pos v).ne').mp
    simpa only [← Real.tan_eq_sin_div_cos] using Real.tan_arctan v
  have hu := Real.sin_sq_add_cos_sq (Real.arctan v)
  rw [hs] at hu
  apply Complex.ext <;>
    simp only [mul_re, mul_im, sub_re, sub_im, add_re, add_im, one_re, one_im, I_re, I_im,
      ofReal_re, ofReal_im, mul_zero, zero_add, add_zero, sub_zero, zero_sub,
      mul_one, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_two_mul,
      Real.sin_two_mul, hs] <;> nlinarith

/-- For every finite real voltage `v`, complete synchronization at `θ = 2 arctan v` gives
`W = i v`, hence zero firing rate and exactly that voltage. The missing circle point is `−1`.

Sources: Laing and Omel'chenko (2023), §1 after Eq. (5); synchronized case derived here. -/
theorem rateVoltage_synchronized (v : ℝ) :
    rateVoltage (exp (((2 * Real.arctan v : ℝ) : ℂ) * I)) = v * I := by
  let e := exp (((2 * Real.arctan v : ℝ) : ℂ) * I)
  let q : ℂ := v * I
  have hc := congrArg (starRingEnd ℂ) (phasor_voltage v)
  change (starRingEnd ℂ) (e * (1 - q)) = (starRingEnd ℂ) (1 + q) at hc
  have hq : (starRingEnd ℂ) q = -q := by simp [q]
  simp only [map_mul, map_sub, map_one, map_add, hq, sub_neg_eq_add] at hc
  have hden : 1 + (starRingEnd ℂ) e ≠ 0 := by
    intro h
    have ht : (2 : ℂ) = 0 := by linear_combination (1 + q) * h - hc
    exact two_ne_zero ht
  apply (div_eq_iff hden).mpr
  linear_combination -hc

/-- For the QIF coordinate `v = tan(θ/2)`, the angular density at `θ = 2 arctan v` times the
Jacobian `2/(1+v²)` gives the voltage density when `‖z‖ < 1`.

Sources: Laing and Omel'chenko (2023), §1 after Eq. (5); change of coordinates derived here. -/
def voltageDensity (z : ℂ) (v : ℝ) : ℝ :=
  poissonDensity ((starRingEnd ℂ) z) (2 * Real.arctan v) * (2 / (1 + v ^ 2))

/-- For `‖z‖ < 1`, the voltage density is Lorentzian with location `Im W` and positive width
`Re W`, where `W = (1−conj z)/(1+conj z)`. This is a density identity for every real voltage.

Hypotheses:
* `‖z‖ < 1`.

Sources: Laing and Omel'chenko (2023), §1 after Eq. (5); density identity derived here. -/
theorem voltageDensity_eq_cauchy {z : ℂ} (hz : ‖z‖ < 1) (v : ℝ) :
    voltageDensity z v = cauchyPDFReal (rateVoltage z).im
      ⟨(rateVoltage z).re, (firing_flux hz).2.le⟩ v := by
  let W := rateVoltage z
  let U := (starRingEnd ℂ) W
  let q : ℂ := v * I
  let e := exp (((2 * Real.arctan v : ℝ) : ℂ) * I)
  have he : e * (1 - q) = 1 + q := phasor_voltage v
  have hq : 1 - q ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [q] at this
  have hz' : 1 + z ≠ 0 := by
    intro h
    have : z = -1 := by linear_combination h
    simp [this] at hz
  have hU : U * (1 + z) = 1 - z := by
    simp only [U, W, rateVoltage, map_div₀, map_sub, map_add, map_one, conj_conj,
      div_mul_cancel₀ _ hz']
  have hUq : U + q ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    apply (firing_flux hz).2.ne'
    simpa [U, q, W] using h'
  have hnum : (e + z) * (1 - q) = (1 + q * U) * (1 + z) := by
    linear_combination he - q * hU
  have hden : (e - z) * (1 - q) = (U + q) * (1 + z) := by
    linear_combination he - hU
  have hfrac : (e + z) / (e - z) = q + ((1 + v ^ 2 : ℝ) : ℂ) / (U + q) := by
    calc
      _ = ((e + z) * (1 - q)) / ((e - z) * (1 - q)) := (mul_div_mul_right _ _ hq).symm
      _ = (1 + q * U) / (U + q) := by rw [hnum, hden, mul_div_mul_right _ _ hz']
      _ = _ := by
        field_simp [hUq]
        dsimp [q]
        push_cast
        linear_combination -(v : ℂ) ^ 2 * I_sq
  have hr : ((e + z) / (e - z)).re =
      (1 + v ^ 2) * W.re / ((v - W.im) ^ 2 + W.re ^ 2) := by
    rw [hfrac]
    simp only [q, U, add_re, mul_I_re, ofReal_im, neg_zero, zero_add, Complex.div_re,
      ofReal_re, conj_re, mul_I_im, add_im, conj_im, normSq_apply, zero_mul, zero_div, add_zero]
    ring
  calc
    voltageDensity z v = ((e + z) / (e - z)).re / (2 * π) * (2 / (1 + v ^ 2)) := by
      simp only [voltageDensity, poissonDensity, conj_conj, poissonKernel_eq_re_herglotzRieszKernel,
        Function.comp_apply, herglotzRieszKernel_def, sub_zero, e]
    _ = π⁻¹ * W.re * ((v - W.im) ^ 2 + W.re ^ 2)⁻¹ := by
      rw [hr]
      field_simp [show 1 + v ^ 2 ≠ 0 by positivity]
    _ = _ := rfl

-- The centered part of v times a Cauchy density has a logarithmic primitive. At symmetric
-- endpoints the difference of logarithms tends to zero, even for a nonzero location.
private theorem cauchy_pv (b : ℝ) (a : ℝ≥0) (ha : 0 < a) :
    Filter.Tendsto (fun R : ℝ ↦ ∫ v in -R..R, v * cauchyPDFReal b a v)
      Filter.atTop (nhds b) := by
  let D := fun v : ℝ ↦ (v - b) ^ 2 + (a : ℝ) ^ 2
  have ha' : 0 < (a : ℝ) := ha
  have hD (v : ℝ) : 0 < D v := by dsimp [D]; positivity
  let L := fun v : ℝ ↦ (a : ℝ) / (2 * π) * Real.log (D v)
  have hL (v : ℝ) : HasDerivAt L ((v - b) * cauchyPDFReal b a v) v := by
    have hd := ((((hasDerivAt_id' v).sub_const b).pow 2).add_const ((a : ℝ) ^ 2)).log (hD v).ne'
    convert hd.const_mul ((a : ℝ) / (2 * π)) using 1
    simp only [cauchyPDFReal_def, Pi.pow_apply]
    norm_num
    ring
  have hcont : Continuous (cauchyPDFReal b a) := by
    unfold cauchyPDFReal
    exact continuous_const.mul (by exact (by fun_prop : Continuous D).inv₀ fun v ↦ (hD v).ne')
  have hint (R : ℝ) : (∫ v in -R..R, v * cauchyPDFReal b a v) =
      b * (∫ v in -R..R, cauchyPDFReal b a v) + (a : ℝ) / (2 * π) * Real.log (D R / D (-R)) := by
    have heq (v : ℝ) : v * cauchyPDFReal b a v =
        b * cauchyPDFReal b a v + (v - b) * cauchyPDFReal b a v := by ring
    have hi₁ : IntervalIntegrable (fun v ↦ b * cauchyPDFReal b a v) volume (-R) R :=
      (continuous_const.mul hcont).intervalIntegrable ..
    have hi₂ : IntervalIntegrable (fun v ↦ (v - b) * cauchyPDFReal b a v) volume (-R) R :=
      ((continuous_id.sub continuous_const).mul hcont).intervalIntegrable ..
    simp_rw [heq]
    rw [intervalIntegral.integral_add hi₁ hi₂,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hL v) hi₂,
      Real.log_div (hD R).ne' (hD (-R)).ne']
    dsimp [L]
    ring
  have hmass := intervalIntegral_tendsto_integral (integrable_cauchyPDFReal (γ := a) b)
    (Filter.tendsto_neg_atTop_atBot : Filter.Tendsto (fun R : ℝ ↦ -R) _ _) Filter.tendsto_id
  rw [integral_cauchyPDFReal_eq_one b ha.ne'] at hmass
  have hid : Filter.Tendsto (fun R : ℝ ↦ R) Filter.atTop Filter.atTop := Filter.tendsto_id
  have ha0 := hid.const_div_atTop (a : ℝ)
  have hb0 := hid.const_div_atTop b
  have hrat : Filter.Tendsto (fun R : ℝ ↦ D R / D (-R)) Filter.atTop (nhds 1) := by
    have H := (((hb0.const_sub 1).pow 2).add (ha0.pow 2)).div
      (((hb0.const_sub (-1)).pow 2).add (ha0.pow 2)) (by norm_num)
    apply Filter.Tendsto.congr' _ (by simpa using H)
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    dsimp [D]
    field_simp [hR.ne']
  simp_rw [hint]
  simpa using (hmass.const_mul b).add ((hrat.log one_ne_zero).const_mul ((a : ℝ) / (2 * π)))

/-- For `‖z‖ < 1`, the mean voltage equals `Im W` in the symmetric principal-value sense:
`∫₋ᴿᴿ v p(v) dv → Im W` as `R → ∞`, with `p` the transformed angular density. No ordinary
expectation of a Cauchy random variable is asserted.

Hypotheses:
* `‖z‖ < 1`.

Sources: Laing and Omel'chenko (2023), §1 after Eq. (5), mean voltage; limit derived here. -/
theorem mean_voltage {z : ℂ} (hz : ‖z‖ < 1) :
    Filter.Tendsto (fun R : ℝ ↦ ∫ v in -R..R, v * voltageDensity z v)
      Filter.atTop (nhds (rateVoltage z).im) := by
  simp_rw [voltageDensity_eq_cauchy hz]
  exact cauchy_pv _ _ ((firing_flux hz).2 : 0 < (rateVoltage z).re)

/-! ### Averaging over the excitability distribution -/

/-- The Lorentzian frequency coordinate is `w(ξ) = (iγ − (ξ−b))/(iγ + (ξ−b))`.
The real frequency line maps to the unit circle, and the upper pole `b+iγ` maps to its center.

Hypotheses:
* `b` is the real location and `γ > 0` the Lorentzian half-width.

Sources: Laing and Omel'chenko (2023), §1, Lorentzian distribution and Eq. (4);
Cayley parametrization used here to evaluate the integral. -/
def frequencyDisk (b : ℝ) (γ : {r : ℝ // 0 < r}) (ξ : ℂ) : ℂ :=
  (I * γ.val - (ξ - b)) / (I * γ.val + (ξ - b))

private theorem freq_den (b : ℝ) (γ : {r : ℝ // 0 < r}) (η : ℝ) :
    I * γ.val + ((η : ℂ) - b) ≠ 0 := by
  intro h
  apply γ.property.ne'
  simpa using congrArg Complex.im h

private theorem freq_real (b : ℝ) (γ : {r : ℝ // 0 < r}) (η : ℝ) :
    frequencyDisk b γ η = circleMap 0 1 (2 * Real.arctan ((η - b) / γ.val)) := by
  let u : ℝ := (η - b) / γ.val
  have hu : (u : ℂ) * γ.val = (η : ℂ) - b := by
    exact_mod_cast div_mul_cancel₀ (η - b) γ.property.ne'
  let e := exp (((2 * Real.arctan u : ℝ) : ℂ) * I)
  have he : e * (1 - u * I) = 1 + u * I := phasor_voltage u
  have hp : (1 + u * I) * (I * γ.val) = I * γ.val - ((η : ℂ) - b) := by
    calc
      _ = I * γ.val + ((u : ℂ) * γ.val) * I ^ 2 := by ring
      _ = _ := by rw [hu, I_sq]; ring
  have hm : (1 - u * I) * (I * γ.val) = I * γ.val + ((η : ℂ) - b) := by
    calc
      _ = I * γ.val - ((u : ℂ) * γ.val) * I ^ 2 := by ring
      _ = _ := by rw [hu, I_sq]; ring
  rw [circleMap_zero, ofReal_one, one_mul]
  apply (div_eq_iff (freq_den b γ η)).mpr
  change _ = e * _
  rw [← hp, ← hm, ← he, mul_assoc]

private theorem freq_pole (b : ℝ) (γ : {r : ℝ // 0 < r}) :
    frequencyDisk b γ (b + I * γ.val) = 0 := by simp [frequencyDisk]

-- The real Lorentzian measure becomes uniform angle measure. The Jacobian theorem is used on
-- the entire real line; the omitted circle point has zero angular measure.
private theorem cauchy_circle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : ℝ) (γ : {r : ℝ // 0 < r}) (G : ℂ → E) :
    (∫ η : ℝ, cauchyPDFReal b γ.val.toNNReal η • G (frequencyDisk b γ η)) =
      Real.circleAverage G 0 1 := by
  let θ := fun η : ℝ ↦ 2 * Real.arctan ((η - b) / γ.val)
  let d := fun η : ℝ ↦ 2 * π * cauchyPDFReal b γ.val.toNNReal η
  have hd (η : ℝ) : HasDerivAt θ (d η) η := by
    have h := (Real.hasDerivAt_arctan ((η - b) / γ.val)).comp η
      (((hasDerivAt_id' η).sub_const b).div_const γ.val)
    apply (h.const_mul 2).congr_deriv
    change 2 * (1 / (1 + ((η - b) / γ.val) ^ 2) * (1 / γ.val)) =
      2 * π * (π⁻¹ * (γ.val.toNNReal : ℝ) * ((η - b) ^ 2 + (γ.val.toNNReal : ℝ) ^ 2)⁻¹)
    rw [Real.coe_toNNReal _ γ.property.le]
    field_simp [γ.property.ne']
    ring
  have hm : Monotone θ := by
    intro u v huv
    exact mul_le_mul_of_nonneg_left (Real.arctan_mono
      (div_le_div_of_nonneg_right (sub_le_sub_right huv b) γ.property.le)) (by norm_num)
  have hi : θ '' Set.univ = Set.Ioo (-π) π := by
    ext y
    constructor
    · rintro ⟨η, _, rfl⟩
      have h := Real.arctan_mem_Ioo ((η - b) / γ.val)
      exact ⟨by dsimp [θ]; linarith [h.1], by dsimp [θ]; linarith [h.2]⟩
    · intro hy
      refine ⟨b + Real.tan (y / 2) * γ.val, Set.mem_univ _, ?_⟩
      simp only [θ, add_sub_cancel_left, mul_div_cancel_right₀ _ γ.property.ne']
      rw [Real.arctan_tan (by linarith [hy.1]) (by linarith [hy.2])]
      ring
  let g := fun s : ℝ ↦ G (circleMap 0 1 s)
  have hsub := integral_image_eq_integral_deriv_smul_of_monotoneOn MeasurableSet.univ
    (fun η _ ↦ (hd η).hasDerivWithinAt) (hm.monotoneOn _) (fun s ↦ (2 * π)⁻¹ • g s)
  rw [hi, Measure.restrict_univ] at hsub
  have hmass (η : ℝ) : d η * (2 * π)⁻¹ = cauchyPDFReal b γ.val.toNNReal η := by
    dsimp [d]
    field_simp
  simp only [smul_smul, hmass] at hsub
  have hp : Function.Periodic g (2 * π) := fun s ↦ congrArg G (periodic_circleMap 0 1 s)
  have hper := hp.intervalIntegral_add_eq (-π) 0
  rw [zero_add, show -π + 2 * π = π by ring] at hper
  calc
    _ = ∫ η : ℝ, cauchyPDFReal b γ.val.toNNReal η • g (θ η) := by simp only [g, θ, freq_real]
    _ = ∫ s in Set.Ioo (-π) π, (2 * π)⁻¹ • g s := hsub.symm
    _ = (2 * π)⁻¹ • ∫ s in (-π)..π, g s := by
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        intervalIntegral.integral_smul]
    _ = Real.circleAverage G 0 1 := by rw [hper]; rfl

/-- The population order for a frequency profile `F` in disk coordinates is its average over
real excitabilities: `∫ g(η) F(w(η)) dη`, with `g` the Lorentzian density of location `b` and
half-width `γ`. No pole value occurs in the definition.

Hypotheses:
* `γ > 0`.

Sources: Laing and Omel'chenko (2023), §1, Lorentzian law and local order in Eqs. (1)–(5). -/
def populationOrder (b : ℝ) (γ : {r : ℝ // 0 < r}) (F : ℂ → ℂ) : ℂ :=
  ∫ η : ℝ, cauchyPDFReal b γ.val.toNNReal η • F (frequencyDisk b γ η)

/-- The real-excitability Lorentzian average is the profile evaluated at the upper pole
`b+iγ`, in the frequency coordinate `w`. This is Cauchy evaluation, not a prescribed residue.

Hypotheses:
* `γ > 0`.
* `F` is holomorphic on the open disk and continuous on its closure: in upper-half-plane
  frequency coordinates the profile is holomorphic inside and has continuous boundary values,
  including a common finite limit at infinity.

Sources: Laing and Omel'chenko (2023), §1, Lorentzian reduction (4); the disk mean-value formula. -/
theorem populationOrder_eq_upper_pole (b : ℝ) (γ : {r : ℝ // 0 < r}) {F : ℂ → ℂ}
    (hF : DiffContOnCl ℂ F (ball 0 1)) :
    populationOrder b γ F = F (frequencyDisk b γ (b + I * γ.val)) := by
  rw [freq_pole, populationOrder, cauchy_circle]
  exact (show DiffContOnCl ℂ F (ball 0 |(1 : ℝ)|) by simpa using hF).circleAverage

private theorem pulse_lorentzian (b : ℝ) (γ : {r : ℝ // 0 < r}) (n : ℕ) {F : ℂ → ℂ}
    (hF : DiffContOnCl ℂ F (ball 0 1)) :
    (∫ η : ℝ, cauchyPDFReal b γ.val.toNNReal η * meanPulse n (F (frequencyDisk b γ η))) =
      meanPulse n (F 0) := by
  let f := pulseMode n 0 ∘ F
  have hf : DiffContOnCl ℂ f (ball 0 1) := (mode_diff n 0).comp_diffContOnCl hF
  have hint : CircleIntegrable f 0 1 :=
    (hf.continuousOn_ball.mono sphere_subset_closedBall).circleIntegrable zero_le_one
  have hav : Real.circleAverage f 0 1 = f 0 :=
    (show DiffContOnCl ℂ f (ball 0 |(1 : ℝ)|) by simpa using hf).circleAverage
  have hre := reCLM.circleAverage_comp_comm hint
  calc
    _ = Real.circleAverage (fun w ↦ pulseScale n • (f w).re) 0 1 :=
      cauchy_circle b γ (fun w ↦ pulseScale n • (f w).re)
    _ = pulseScale n • (f 0).re := by
      rw [Real.circleAverage_fun_smul, ← hav]
      exact congrArg (fun r : ℝ ↦ pulseScale n • r) hre
    _ = _ := rfl

/-- Averaging the conditional Poisson densities first in phase and then over real Lorentzian
excitabilities gives the population order for the first phasor moment and `Hₙ` of that order
for the pulse moment. Thus the input in the field is an actual two-variable average.

Hypotheses:
* The Lorentzian half-width is positive.
* The conditional order profile is disk-holomorphic and continuous on the closed disk.
* For every real excitability its conditional order has norm strictly less than one, so its
  phase law is a Poisson density rather than a synchronized point mass.

Sources: Laing and Omel'chenko (2023), §1, Eqs. (4)–(5); Ott and Antonsen (2008), Eqs. (7)–(8). -/
theorem lorentzian_conditional_moments (b : ℝ) (γ : {r : ℝ // 0 < r}) (n : ℕ) {F : ℂ → ℂ}
    (hF : DiffContOnCl ℂ F (ball 0 1)) (hρ : ∀ η : ℝ, ‖F (frequencyDisk b γ η)‖ < 1) :
    let ρ := fun η : ℝ ↦ poissonDensity ((starRingEnd ℂ) (F (frequencyDisk b γ η)))
    (∫ η : ℝ, cauchyPDFReal b γ.val.toNNReal η • localOrder (ρ η)) = populationOrder b γ F ∧
      (∫ η : ℝ, cauchyPDFReal b γ.val.toNNReal η *
        ∫ θ in (0 : ℝ)..2 * π, ρ η θ * pulse n θ) = meanPulse n (populationOrder b γ F) := by
  intro ρ
  constructor
  · apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro η
    apply congrArg (fun a : ℂ ↦ cauchyPDFReal b γ.val.toNNReal η • a)
    simpa only [localOrder, ρ, conj_conj] using
      (Domains.Biology.Neuroscience.OttAntonsenDensity.poissonDensity_moments
        ((starRingEnd ℂ) (F (frequencyDisk b γ η))) (by simpa using hρ η)).2.2
  · simp only [ρ, integral_pulse_poissonDensity n (hρ _), pulse_lorentzian b γ n hF,
      populationOrder_eq_upper_pole b γ hF, freq_pole]

/-- Equation (4) **for the integral over real excitabilities**. In Cayley frequency coordinates,
let `Z(s,y)` be the Lorentzian average of the profile `F(s,y,w)`, and `P(y)` the Lorentzian
average of `Hₙ(F(t,y,w))`. If the profile follows the theta-neuron ansatz with input `K ∗ P`
at real excitabilities, the time derivative of `Z(s,x)` at `t` is the closed field using
`K ∗ Hₙ(Z)`. No evolution law at the complex pole is assumed.

For the physical interpretation, suppose `‖F(s,y,w(η))‖ < 1` for every real excitability `η`
at the times and positions in question. Then `F` is the conditional first phasor moment and `P`
is the pulse average of the conditional Poisson densities, as in `lorentzian_conditional_moments`.
The analytic derivative identity does not require this disk bound.

Hypotheses:
* The kernel is `2π`-periodic and `γ > 0`.
* Each frequency profile is holomorphic in the disk and continuous on its closure.
* At `t,x`, the time derivative multiplied by `1+w` extends to a disk-holomorphic profile `B`
  continuous up to the circle, allowing at most a first-order pole at frequency infinity.
* For each real excitability, the profile satisfies the lifted phase equation at `t,x` with
  the convolution of the excitability-averaged pulse.

Sources: Laing and Omel'chenko (2023), §1, Eqs. (1)–(5); regularity and proof derived here. -/
theorem lorentzian_field_derivative (K : {f : ℝ → ℝ // Function.Periodic f (2 * π)})
    (n : ℕ) (b κ : ℝ) (γ : {r : ℝ // 0 < r}) (F : ℝ → ℝ → ℂ → ℂ) (B : ℂ → ℂ) (t x : ℝ)
    (hF : ∀ s y, DiffContOnCl ℂ (F s y) (ball 0 1)) (hB : DiffContOnCl ℂ B (ball 0 1))
    (ht : ∀ w ∈ closedBall (0 : ℂ) 1, w ≠ -1 →
      HasDerivAt (fun s ↦ F s x w) (B w / (1 + w)) t)
    (hθ : ∀ η : ℝ, let w := frequencyDisk b γ η
      let P := fun y ↦ ∫ u : ℝ, cauchyPDFReal b γ.val.toNNReal u *
        meanPulse n (F t y (frequencyDisk b γ u))
      HasDerivAt (fun s ↦ F s x w) (I / 2 * (((η + κ * ringConvolution K P x : ℝ) : ℂ) *
        (1 + F t x w) ^ 2 - (1 - F t x w) ^ 2)) t) :
    HasDerivAt (fun s ↦ populationOrder b γ (F s x))
      (field K n b κ γ (fun y ↦ populationOrder b γ (F t y)) x) t := by
  have hz (s y : ℝ) : populationOrder b γ (F s y) = F s y 0 := by
    rw [populationOrder_eq_upper_pole b γ (hF s y), freq_pole]
  let J := ringConvolution K (fun y ↦ meanPulse n (F t y 0)) x
  let A := F t x
  let Q := fun w : ℂ ↦ I / 2 *
    ((((b + κ * J : ℝ) : ℂ) * (1 + w) + I * γ.val * (1 - w)) * (1 + A w) ^ 2 -
      (1 + w) * (1 - A w) ^ 2)
  have hQ : DiffContOnCl ℂ Q (ball 0 1) := by
    constructor
    · have h : DifferentiableOn ℂ A (ball 0 1) := (hF t x).1
      dsimp only [Q]
      fun_prop
    · have h : ContinuousOn A (closure (ball 0 1)) := (hF t x).2
      dsimp only [Q]
      fun_prop
  have hbq (η : ℝ) : B (frequencyDisk b γ η) = Q (frequencyDisk b γ η) := by
    let w := frequencyDisk b γ η
    have hw : w ∈ closedBall (0 : ℂ) 1 := by
      rw [show w = _ from freq_real b γ η]
      exact sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one _)
    have hd := freq_den b γ η
    have hrel : w * (I * γ.val + ((η : ℂ) - b)) = I * γ.val - ((η : ℂ) - b) :=
      div_mul_cancel₀ _ hd
    have hgn : (γ.val : ℂ) ≠ 0 := ofReal_ne_zero.mpr γ.property.ne'
    have hne : w ≠ -1 := by
      intro heq
      rw [heq] at hrel
      have hzero : 2 * I * (γ.val : ℂ) = 0 := by linear_combination -hrel
      exact (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hgn) hzero
    have hn : 1 + w ≠ 0 := fun h ↦ hne (by linear_combination h)
    have hreal := hθ η
    simp only [pulse_lorentzian b γ n (hF t _)] at hreal
    have hder := (ht w hw hne).unique hreal
    have hmul := (div_eq_iff hn).mp hder
    change B w = Q w
    rw [hmul]
    dsimp only [Q, A]
    change I / 2 * (((η + κ * J : ℝ) : ℂ) * (1 + F t x w) ^ 2 - (1 - F t x w) ^ 2) *
      (1 + w) = _
    push_cast
    linear_combination I / 2 * (1 + F t x w) ^ 2 * hrel
  have h0 : B 0 = Q 0 := by
    have eq : populationOrder b γ B = populationOrder b γ Q := by
      simp only [populationOrder, hbq]
    rwa [populationOrder_eq_upper_pole b γ hB, populationOrder_eq_upper_pole b γ hQ,
      freq_pole] at eq
  simp_rw [hz]
  apply (ht 0 (by simp) (by norm_num)).congr_deriv
  rw [h0]
  dsimp [Q, A, J, field]
  push_cast
  linear_combination (γ.val : ℂ) * (1 + F t x 0) ^ 2 / 2 * I_sq

end

end Domains.Biology.Neuroscience.ThetaNeuronOttAntonsen
