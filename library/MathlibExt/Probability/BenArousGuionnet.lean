/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.GaussianBetaEnsemble
public import MathlibExt.Probability.Distributions.Semicircle
import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Log
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The semicircle law is the unique zero of the Ben Arous–Guionnet rate function

For `β > 0`, the rate function `I_β = benArousGuionnetRate β` vanishes at a probability measure
`μ` on `ℝ` exactly when `μ` is the semicircle law `σ` (`benArousGuionnetRate_eq_zero_iff`). Since
`I_β(μ) = (β/2) ∫∫ g dμ dμ - (β/2)(1/4 + log 2)` with the nonnegative kernel `g = logEnergyKernel`,
this says that `∫∫ g dμ dμ ≤ 1/4 + log 2` holds only for `μ = σ`, where it is an equality. That the
zero is the semicircle law also when `β ∉ {1, 2, 4}` is derived here.

## Proof

Write `U(x) = ∫ log |x - y| dσ(y)` for the logarithmic potential of `σ`.

* **The potential of `σ`.** In the angle variables `x = 2 cos θ` and `y = 2 cos φ`, the logarithm
  `log |x - y|` splits as `log 4` plus the logarithms of two sines, and the substitutions
  `u = (φ ± θ)/2` turn `∫₀^π sin² φ · log |x - 2 cos φ| dφ` into integrals of `log (sin u)`
  against `1`, `cos 4u` and `sin 4u` over one period. This gives `U(x) = x²/4 - 1/2` on `[-2, 2]`.
  For `x > 2`, the tangent line of `log` at `2 - y` gives `U(x) ≤ x - 3/2 ≤ x²/4 - 1/2`, and `U`
  is even, so `U(x) ≤ x²/4 - 1/2` everywhere.
* **Expansion around `σ`.** If `∫∫ g dμ dμ < ∞`, then `μ` has no atoms and a finite second
  moment, `log |x - y|` is integrable for `μ ⊗ μ`, `μ ⊗ σ`, `σ ⊗ μ` and `σ ⊗ σ`, and
  `∫∫ g dμ dμ = E(μ - σ) + 2 ∫ (x²/4 - 1/2 - U(x)) dμ(x) + 1/4 + log 2`, where the energy
  `E(μ - σ) = -∫∫ log |x - y| d(μ - σ)(x) d(μ - σ)(y)` is written out over the four products.
  The middle term is nonnegative by the bound on `U`, and both terms vanish at `μ = σ`.
* **Positive definiteness of `E`.** Frullani's integral gives
  `-log |u| = ∫₀^∞ (e^{-t u²} - e^{-t}) / (2t) dt` for `u ≠ 0`, and `e^{-t u²}` is the
  characteristic function at `u` of the centred Gaussian law `γ_{2t}` of variance `2t`. By
  Fubini's theorem, `E(μ - σ) = ∫₀^∞ (2t)⁻¹ ∫ |μ̂(ξ) - σ̂(ξ)|² dγ_{2t}(ξ) dt ≥ 0`, and if it
  vanishes, the characteristic functions of `μ` and `σ` agree, so `μ = σ`.

This follows the proof of Lemma 2.6.2(d, e) in Anderson, Guionnet and Zeitouni's book, which
expands the rate function around its minimiser and writes `log |x - y|` as an integral of Gaussian
kernels ((2.6.19), the formula above up to sign after the substitution `t ↦ 1/(2t)`), together
with their Exercise 2.6.4, which reduces identifying the minimiser for the potential `βx²/4` with
`σ` to the bound on `U` with equality on `[-2, 2]`. The Lean proof computes `U` in angle variables
rather than through the Stieltjes transform of `σ`, expands around `σ` itself, and uses no strict
convexity, compactness or existence of a minimiser.

## References

* [A. Guionnet, *Large deviations and stochastic calculus for large random matrices*
  (Theorem 3.1(1e), for `β = 1, 2, 4`)][guionnet2004largedeviations]
* [G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*
  (Lemma 2.6.2(d, e) and its proof, (2.6.19); Exercise 2.6.4)][anderson2009randommatrices]
-/

open MeasureTheory Filter
open scoped ENNReal

namespace MathlibExt.Probability.BenArousGuionnetWanted

section Proof

open Real Set ProbabilityTheory
open scoped Topology ComplexConjugate

/-- Integrals against the semicircle law in the angle variable `x = 2 cos φ`, `φ ∈ [0, π]`. -/
private lemma integral_semicircleReal_eq_angle (g : ℝ → ℝ) :
    ∫ x, g x ∂semicircleReal = 2 / π * ∫ φ in (0 : ℝ)..π, sin φ ^ 2 * g (2 * cos φ) := by
  rw [integral_semicircleReal]
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (a := 0) (b := π)
    (f := fun φ => 2 * cos φ) (f' := fun φ => -(2 * sin φ))
    (g := fun x => semicirclePDFReal x * g x) (by fun_prop)
    (fun φ _ => by simpa using (hasDerivAt_cos φ).const_mul 2)
    (fun φ hφ => by
      rw [min_eq_left pi_pos.le, max_eq_right pi_pos.le] at hφ
      have := sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
      linarith)
  simp only [cos_zero, cos_pi, mul_one, mul_neg, Function.comp_apply,
    intervalIntegral.integral_neg] at h
  rw [intervalIntegral.integral_symm (-2 : ℝ) 2, neg_inj] at h
  rw [← h, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun φ hφ => ?_
  rw [uIcc_of_le pi_pos.le] at hφ
  have hs : 0 ≤ sin φ := sin_nonneg_of_mem_Icc hφ
  have hsq : √(4 - (2 * cos φ) ^ 2) = 2 * sin φ := by
    rw [show 4 - (2 * cos φ) ^ 2 = (2 * sin φ) ^ 2 by nlinarith [sin_sq_add_cos_sq φ]]
    exact sqrt_sq (by positivity)
  simp only [semicirclePDFReal, hsq]
  field_simp

private lemma intervalIntegrable_mul_log_sin {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable (fun u => f u * log (sin u)) volume a b :=
  (intervalIntegrable_log_sin (a := a) (b := b)).continuousOn_mul hf.continuousOn

private lemma sin_four_mul_pi : sin (4 * π) = 0 := by
  rw [show (4 : ℝ) * π = ((4 : ℕ) : ℝ) * π by norm_num]
  exact Real.sin_nat_mul_pi 4

private lemma cos_four_mul_pi : cos (4 * π) = 1 := by
  rw [show (4 : ℝ) * π = ((2 : ℕ) : ℝ) * (2 * π) by push_cast; ring]
  exact Real.cos_nat_mul_two_pi 2

/-- `∫₀^π cos 4u · log (sin u) du = -π/4`, from an antiderivative that is continuous on `[0, π]`
because `x log x → 0` as `x → 0`. -/
private lemma integral_cos_four_mul_log_sin :
    ∫ u in (0 : ℝ)..π, cos (4 * u) * log (sin u) = -(π / 4) := by
  set F : ℝ → ℝ := fun u => cos u * cos (2 * u) * (sin u * log (sin u)) - u / 4 -
    sin (2 * u) / 4 - sin (4 * u) / 16 with hF
  have hcont : Continuous F := by
    have := Real.continuous_mul_log.comp continuous_sin
    simp only [Function.comp_def] at this
    rw [hF]; fun_prop
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) π, HasDerivAt F (cos (4 * u) * log (sin u)) u := by
    intro u hu
    have hs : sin u ≠ 0 := (sin_pos_of_pos_of_lt_pi hu.1 hu.2).ne'
    have h2 := ((hasDerivAt_id' u).const_mul 2).cos
    have h3 : HasDerivAt (fun u => sin u * log (sin u))
        (cos u * log (sin u) + sin u * (cos u / sin u)) u :=
      (hasDerivAt_sin u).mul ((hasDerivAt_sin u).log hs)
    have h4 := ((hasDerivAt_id' u).const_mul 2).sin
    have h5 := ((hasDerivAt_id' u).const_mul 4).sin
    have h6 := ((((hasDerivAt_cos u).mul h2).mul h3).sub ((hasDerivAt_id' u).div_const 4)).sub
      (h4.div_const 4) |>.sub (h5.div_const 16)
    convert h6 using 1
    simp only [Pi.mul_apply]
    rw [mul_div_cancel₀ _ hs, show 4 * u = 2 * (2 * u) by ring, cos_two_mul (2 * u),
      sin_two_mul, cos_two_mul]
    linear_combination ((6 * cos u ^ 2 - 1) * log (sin u)) * (sin_sq_add_cos_sq u)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le pi_pos.le hcont.continuousOn hderiv
    (intervalIntegrable_mul_log_sin (by fun_prop) 0 π)]
  simp [hF, sin_four_mul_pi]

/-- `∫₀^π sin 4u · log (sin u) du = 0`, by the symmetry `u ↦ π - u`. -/
private lemma integral_sin_four_mul_log_sin :
    ∫ u in (0 : ℝ)..π, sin (4 * u) * log (sin u) = 0 := by
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := π)
    (fun u => sin (4 * u) * log (sin u)) π
  simp only [sub_self, sub_zero] at h
  have hsym : ∀ x : ℝ, sin (4 * (π - x)) * log (sin (π - x)) = -(sin (4 * x) * log (sin x)) := by
    intro x
    rw [sin_pi_sub, show 4 * (π - x) = 4 * π - 4 * x by ring, sin_sub, cos_four_mul_pi,
      sin_four_mul_pi]
    ring
  simp only [hsym, intervalIntegral.integral_neg] at h
  linarith

private lemma intervalIntegrable_mul_log {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : ∀ x, AnalyticAt ℝ g x) (a b : ℝ) :
    IntervalIntegrable (fun u => f u * log (g u)) volume a b :=
  (MeromorphicOn.intervalIntegrable_log (fun x _ => (hg x).meromorphicAt)).continuousOn_mul
    hf.continuousOn

/-- The splitting `log |2 cos θ - 2 cos φ| = log 4 + log sin ((φ + θ)/2) + log |sin ((θ - φ)/2)|`
for `θ ≠ φ` in `[0, π]`. -/
private lemma log_abs_two_cos_sub_two_cos {θ φ : ℝ} (hθ : θ ∈ Icc 0 π) (hφ : φ ∈ Icc 0 π)
    (hne : φ ≠ θ) :
    log |2 * cos θ - 2 * cos φ| =
      log 4 + log (sin (φ / 2 + θ / 2)) + log (sin (θ / 2 - φ / 2)) := by
  obtain ⟨hθ0, hθπ⟩ := hθ
  obtain ⟨hφ0, hφπ⟩ := hφ
  have h1 : sin (φ / 2 + θ / 2) ≠ 0 := by
    refine (sin_pos_of_pos_of_lt_pi ?_ ?_).ne'
    · rcases lt_or_gt_of_ne hne with h | h <;> linarith
    · rcases lt_or_gt_of_ne hne with h | h <;> linarith
  have h2 : sin (θ / 2 - φ / 2) ≠ 0 := by
    intro h
    rw [sin_eq_zero_iff_of_lt_of_lt (by linarith [pi_pos]) (by linarith [pi_pos])] at h
    exact hne (by linarith)
  have hsplit : 2 * cos θ - 2 * cos φ = -(4 * sin (φ / 2 + θ / 2) * sin (θ / 2 - φ / 2)) := by
    rw [show 2 * cos θ - 2 * cos φ = 2 * (cos θ - cos φ) by ring, cos_sub_cos]
    ring_nf
  rw [log_abs, hsplit, log_neg_eq_log, log_mul (by positivity) h2, log_mul (by norm_num) h1]

/-- The `π`-periodic integrand left after substituting `u = (φ ± θ)/2`. -/
private noncomputable def potentialIntegrand (θ u : ℝ) : ℝ := sin (2 * u - θ) ^ 2 * log (sin u)

private lemma intervalIntegrable_potentialIntegrand (θ a b : ℝ) :
    IntervalIntegrable (potentialIntegrand θ) volume a b :=
  intervalIntegrable_mul_log_sin (f := fun u => sin (2 * u - θ) ^ 2) (by fun_prop) a b

private lemma periodic_potentialIntegrand (θ : ℝ) : Function.Periodic (potentialIntegrand θ) π := by
  intro u
  simp only [potentialIntegrand]
  rw [show 2 * (u + π) - θ = 2 * u - θ + 2 * π by ring, sin_add_two_pi, sin_add_pi,
    log_neg_eq_log]

private lemma integral_potentialIntegrand (θ : ℝ) :
    ∫ u in (0 : ℝ)..π, potentialIntegrand θ u = -(π * log 2) / 2 + π / 8 * cos (2 * θ) := by
  have hpt : ∀ u, potentialIntegrand θ u = 1 / 2 * log (sin u) -
      cos (2 * θ) / 2 * (cos (4 * u) * log (sin u)) -
      sin (2 * θ) / 2 * (sin (4 * u) * log (sin u)) := by
    intro u
    simp only [potentialIntegrand]
    rw [sin_sq, cos_sq, show 2 * (2 * u - θ) = 4 * u - 2 * θ by ring, cos_sub]
    ring
  simp only [hpt]
  have hl : IntervalIntegrable (fun u => log (sin u)) volume 0 π :=
    intervalIntegrable_log_sin
  rw [intervalIntegral.integral_sub
      ((hl.const_mul _).sub ((intervalIntegrable_mul_log_sin (by fun_prop) 0 π).const_mul _))
      ((intervalIntegrable_mul_log_sin (by fun_prop) 0 π).const_mul _),
    intervalIntegral.integral_sub (hl.const_mul _)
      ((intervalIntegrable_mul_log_sin (by fun_prop) 0 π).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_log_sin_zero_pi, integral_cos_four_mul_log_sin,
    integral_sin_four_mul_log_sin]
  ring

/-- **Key trigonometric integral.** For `θ ∈ [0, π]`,
`∫₀^π sin² φ · log |2 cos θ - 2 cos φ| dφ = (π/4) cos 2θ`. -/
private lemma integral_sin_sq_mul_log_abs_two_cos_sub {θ : ℝ} (hθ : θ ∈ Icc 0 π) :
    ∫ φ in (0 : ℝ)..π, sin φ ^ 2 * log |2 * cos θ - 2 * cos φ| = π / 4 * cos (2 * θ) := by
  have hae : ∀ᵐ φ ∂volume, φ ∈ uIoc (0 : ℝ) π →
      sin φ ^ 2 * log |2 * cos θ - 2 * cos φ| = sin φ ^ 2 * log 4 +
        potentialIntegrand θ (φ / 2 + θ / 2) + potentialIntegrand θ (θ / 2 - φ / 2) := by
    filter_upwards [(Set.countable_singleton θ).ae_notMem volume] with φ hφθ hφ
    rw [uIoc_of_le pi_pos.le] at hφ
    rw [log_abs_two_cos_sub_two_cos hθ (Ioc_subset_Icc_self hφ) hφθ]
    simp only [potentialIntegrand]
    rw [show 2 * (φ / 2 + θ / 2) - θ = φ by ring, show 2 * (θ / 2 - φ / 2) - θ = -φ by ring,
      sin_neg, neg_sq]
    ring
  have hA : IntervalIntegrable (fun φ => potentialIntegrand θ (φ / 2 + θ / 2))
      volume 0 π :=
    intervalIntegrable_mul_log (f := fun φ => sin (2 * (φ / 2 + θ / 2) - θ) ^ 2)
      (g := fun φ => sin (φ / 2 + θ / 2)) (by fun_prop) (fun _ => by fun_prop) 0 π
  have hB : IntervalIntegrable (fun φ => potentialIntegrand θ (θ / 2 - φ / 2))
      volume 0 π :=
    intervalIntegrable_mul_log (f := fun φ => sin (2 * (θ / 2 - φ / 2) - θ) ^ 2)
      (g := fun φ => sin (θ / 2 - φ / 2)) (by fun_prop) (fun _ => by fun_prop) 0 π
  rw [intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_add (((by fun_prop : Continuous fun φ : ℝ =>
      sin φ ^ 2 * log 4).intervalIntegrable 0 π).add hA) hB,
    intervalIntegral.integral_add ((by fun_prop : Continuous fun φ : ℝ =>
      sin φ ^ 2 * log 4).intervalIntegrable 0 π) hA,
    intervalIntegral.integral_comp_div_add (potentialIntegrand θ) two_ne_zero,
    intervalIntegral.integral_comp_sub_div (potentialIntegrand θ) two_ne_zero,
    intervalIntegral.integral_mul_const, integral_sin_sq]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_potentialIntegrand θ (θ / 2 - π / 2) (θ / 2))
    (intervalIntegrable_potentialIntegrand θ (θ / 2) (θ / 2 + π / 2))
  have hper := (periodic_potentialIntegrand θ).intervalIntegral_add_eq (θ / 2 - π / 2) 0
  rw [show θ / 2 - π / 2 + π = θ / 2 + π / 2 by ring, zero_add] at hper
  simp only [zero_div, zero_add, sub_zero, smul_eq_mul, sin_zero, sin_pi, cos_zero, cos_pi]
  rw [add_comm (π / 2) (θ / 2)]
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; ring
  rw [h4]
  linear_combination (2 : ℝ) * hadj + 2 * hper + 2 * integral_potentialIntegrand θ

/-- The logarithmic potential `U(x) = ∫ log |x - y| dσ(y)` of the semicircle law `σ`. -/
private noncomputable def semicirclePotential (x : ℝ) : ℝ := ∫ y, log |x - y| ∂semicircleReal

private lemma semicirclePotential_eq_angle (x : ℝ) :
    semicirclePotential x = 2 / π * ∫ φ in (0 : ℝ)..π, sin φ ^ 2 * log |x - 2 * cos φ| :=
  integral_semicircleReal_eq_angle _

private lemma intervalIntegrable_sin_sq_mul_log_abs (x a b : ℝ) :
    IntervalIntegrable (fun φ => sin φ ^ 2 * log |x - 2 * cos φ|) volume a b := by
  simpa only [log_abs] using intervalIntegrable_mul_log (f := fun φ => sin φ ^ 2)
    (g := fun φ => x - 2 * cos φ) (by fun_prop) (fun _ => by fun_prop) a b

/-- On `[-2, 2]` the semicircle potential is `U(x) = x²/4 - 1/2`. -/
private lemma semicirclePotential_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (-2 : ℝ) 2) :
    semicirclePotential x = x ^ 2 / 4 - 1 / 2 := by
  have h1 : -1 ≤ x / 2 := by linarith [hx.1]
  have h2 : x / 2 ≤ 1 := by linarith [hx.2]
  set θ := arccos (x / 2) with hθ
  have hθI : θ ∈ Icc 0 π := ⟨arccos_nonneg _, arccos_le_pi _⟩
  have hcos : 2 * cos θ = x := by rw [hθ, cos_arccos h1 h2]; ring
  rw [semicirclePotential_eq_angle, ← hcos, integral_sin_sq_mul_log_abs_two_cos_sub hθI,
    cos_two_mul]
  field_simp
  ring

private lemma semicirclePotential_neg (x : ℝ) :
    semicirclePotential (-x) = semicirclePotential x := by
  rw [semicirclePotential_eq_angle, semicirclePotential_eq_angle]
  congr 1
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := π)
    (fun φ => sin φ ^ 2 * log |x - 2 * cos φ|) π
  simp only [sub_self, sub_zero, sin_pi_sub, cos_pi_sub] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun φ _ => ?_
  rw [show x - 2 * -cos φ = -(-x - 2 * cos φ) by ring, abs_neg]

private lemma semicirclePotential_le_of_two_le {x : ℝ} (hx : 2 ≤ x) :
    semicirclePotential x ≤ x ^ 2 / 4 - 1 / 2 := by
  have hmono : ∫ φ in (0 : ℝ)..π, sin φ ^ 2 * log |x - 2 * cos φ| ≤
      ∫ φ in (0 : ℝ)..π, (sin φ ^ 2 * log |2 * cos 0 - 2 * cos φ| +
        (x - 2) * ((1 + cos φ) / 2)) := by
    refine intervalIntegral.integral_mono_on pi_pos.le
      (intervalIntegrable_sin_sq_mul_log_abs x 0 π)
      ((intervalIntegrable_sin_sq_mul_log_abs (2 * cos 0) 0 π).add
        ((by fun_prop : Continuous fun φ : ℝ => (x - 2) * ((1 + cos φ) / 2)).intervalIntegrable
          0 π)) fun φ _ => ?_
    rw [cos_zero, mul_one]
    have hc : cos φ ≤ 1 := cos_le_one φ
    have hc' : -1 ≤ cos φ := neg_one_le_cos φ
    rcases hc.lt_or_eq with hlt | heq
    · have ha : 0 < 2 - 2 * cos φ := by linarith
      have hb : 0 < x - 2 * cos φ := by linarith
      have hlog : log (x - 2 * cos φ) ≤ log (2 - 2 * cos φ) + (x - 2) / (2 - 2 * cos φ) := by
        have := Real.log_le_sub_one_of_pos (div_pos hb ha)
        rw [log_div hb.ne' ha.ne'] at this
        have heq : (x - 2 * cos φ) / (2 - 2 * cos φ) - 1 = (x - 2) / (2 - 2 * cos φ) := by
          field_simp; ring
        linarith
      have hsin : sin φ ^ 2 * ((x - 2) / (2 - 2 * cos φ)) = (x - 2) * ((1 + cos φ) / 2) := by
        rw [sin_sq]; field_simp; ring
      rw [abs_of_pos hb, abs_of_pos ha]
      nlinarith [sq_nonneg (sin φ)]
    · have hs : sin φ ^ 2 = 0 := by rw [sin_sq, heq]; norm_num
      rw [hs, heq]
      nlinarith
  have hint2 : ∫ φ in (0 : ℝ)..π, (sin φ ^ 2 * log |2 * cos 0 - 2 * cos φ| +
      (x - 2) * ((1 + cos φ) / 2)) = π / 4 + (x - 2) * (π / 2) := by
    rw [intervalIntegral.integral_add (intervalIntegrable_sin_sq_mul_log_abs (2 * cos 0) 0 π)
      ((by fun_prop : Continuous fun φ : ℝ => (x - 2) * ((1 + cos φ) / 2)).intervalIntegrable
        0 π),
      integral_sin_sq_mul_log_abs_two_cos_sub ⟨le_refl 0, pi_pos.le⟩,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
      intervalIntegral.integral_add intervalIntegrable_const
        (continuous_cos.intervalIntegrable 0 π), integral_cos]
    simp
  rw [semicirclePotential_eq_angle]
  have hπ : 0 < π := pi_pos
  calc 2 / π * ∫ φ in (0 : ℝ)..π, sin φ ^ 2 * log |x - 2 * cos φ|
      ≤ 2 / π * (π / 4 + (x - 2) * (π / 2)) := by
        rw [← hint2]; exact mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = 1 / 2 + (x - 2) := by field_simp; ring
    _ ≤ x ^ 2 / 4 - 1 / 2 := by nlinarith [sq_nonneg (x - 2)]

/-- The semicircle potential satisfies `U(x) ≤ x²/4 - 1/2` everywhere. -/
private lemma semicirclePotential_le (x : ℝ) : semicirclePotential x ≤ x ^ 2 / 4 - 1 / 2 := by
  rcases le_or_gt x 2 with h2 | h2
  · rcases le_or_gt (-2) x with h2' | h2'
    · exact (semicirclePotential_of_mem_Icc ⟨h2', h2⟩).le
    · rw [← semicirclePotential_neg, ← neg_sq]
      exact semicirclePotential_le_of_two_le (by linarith)
  · exact semicirclePotential_le_of_two_le h2.le

private lemma semicirclePDFReal_le (x : ℝ) : semicirclePDFReal x ≤ 1 / π := by
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact sqrt_sq (by norm_num)
  have h : √(4 - x ^ 2) ≤ 2 := h4 ▸ Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
  unfold semicirclePDFReal
  rw [div_le_div_iff₀ (by positivity) pi_pos]
  nlinarith [pi_pos]

private lemma semicircleReal_absolutelyContinuous : semicircleReal ≪ volume :=
  (withDensity_absolutelyContinuous _ _).trans
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

private lemma semicircleReal_singleton (x : ℝ) : semicircleReal {x} = 0 :=
  semicircleReal_absolutelyContinuous (Real.volume_singleton)

private lemma ae_mem_Icc_semicircleReal : ∀ᵐ y ∂semicircleReal, y ∈ Icc (-2 : ℝ) 2 :=
  ae_iff.mpr semicircleReal_compl_Icc

/-- Integrals of nonnegative measurable functions against `σ` are at most `1/π` times their
Lebesgue integrals over `ℝ`. -/
private lemma lintegral_semicircleReal_le {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ y, h y ∂semicircleReal ≤ ENNReal.ofReal (1 / π) * ∫⁻ y, h y := by
  rw [semicircleReal, lintegral_withDensity_eq_lintegral_mul _
    continuous_semicirclePDFReal.measurable.ennreal_ofReal hh]
  calc ∫⁻ y in Icc (-2 : ℝ) 2, ((fun x => ENNReal.ofReal (semicirclePDFReal x)) * h) y
      ≤ ∫⁻ y in Icc (-2 : ℝ) 2, ENNReal.ofReal (1 / π) * h y :=
        lintegral_mono fun y => mul_le_mul_left (ENNReal.ofReal_le_ofReal
          (semicirclePDFReal_le y)) _
    _ ≤ ∫⁻ y, ENNReal.ofReal (1 / π) * h y := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (1 / π) * ∫⁻ y, h y := lintegral_const_mul _ hh

private lemma eNorm_log_abs_le (u : ℝ) :
    ‖log |u|‖ₑ ≤ ENNReal.ofReal |u| + (Icc (-1 : ℝ) 1).indicator (fun v => ‖log v‖ₑ) u := by
  by_cases hu : u ∈ Icc (-1 : ℝ) 1
  · rw [indicator_of_mem hu, log_abs]
    exact le_add_self
  · rw [indicator_of_notMem hu, add_zero]
    have h1 : 1 < |u| := by
      simp only [mem_Icc, not_and_or, not_le] at hu
      rcases hu with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; exact h
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (log_nonneg h1.le)]
    exact ENNReal.ofReal_le_ofReal (log_le_self (abs_nonneg u))

private lemma lintegral_indicator_eNorm_log_lt_top :
    ∫⁻ u, (Icc (-1 : ℝ) 1).indicator (fun v => ‖log v‖ₑ) u < ⊤ := by
  rw [lintegral_indicator measurableSet_Icc]
  exact ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp
    (intervalIntegral.intervalIntegrable_log' (a := -1) (b := 1))).hasFiniteIntegral

/-- `∫ |log |x - y|| dσ(y) ≤ |x| + 2 + C` for a constant `C < ∞`. -/
private lemma lintegral_eNorm_log_abs_sub_le (x : ℝ) :
    ∫⁻ y, ‖log |x - y|‖ₑ ∂semicircleReal ≤ ENNReal.ofReal (|x| + 2) +
      ENNReal.ofReal (1 / π) * ∫⁻ u, (Icc (-1 : ℝ) 1).indicator (fun v => ‖log v‖ₑ) u := by
  have hmeas : Measurable fun y => (Icc (-1 : ℝ) 1).indicator (fun v => ‖log v‖ₑ) (x - y) :=
    ((Real.measurable_log.eNorm).indicator measurableSet_Icc).comp
      (measurable_const.sub measurable_id)
  calc ∫⁻ y, ‖log |x - y|‖ₑ ∂semicircleReal
      ≤ ∫⁻ y, (ENNReal.ofReal (|x| + 2) +
          (Icc (-1 : ℝ) 1).indicator (fun v => ‖log v‖ₑ) (x - y)) ∂semicircleReal := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_mem_Icc_semicircleReal] with y hy
        refine (eNorm_log_abs_le (x - y)).trans (add_le_add_left ?_ _)
        apply ENNReal.ofReal_le_ofReal
        have : |y| ≤ 2 := abs_le.mpr hy
        calc |x - y| ≤ |x| + |y| := abs_sub _ _
          _ ≤ |x| + 2 := by linarith
    _ = ENNReal.ofReal (|x| + 2) + ∫⁻ y, (Icc (-1 : ℝ) 1).indicator (fun v => ‖log v‖ₑ) (x - y)
          ∂semicircleReal := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ _ := by
        gcongr
        refine (lintegral_semicircleReal_le hmeas).trans_eq ?_
        rw [lintegral_sub_left_eq_self
          (fun u => (Icc (-1 : ℝ) 1).indicator (fun v => ‖log v‖ₑ) u) x]

private lemma measurable_log_abs_sub : Measurable fun p : ℝ × ℝ => log |p.1 - p.2| :=
  Real.measurable_log.comp (measurable_fst.sub measurable_snd).abs

/-- `log |x - y|` is integrable for `ν ⊗ σ` when `ν` is a probability measure with finite first
absolute moment. -/
private lemma integrable_log_abs_sub_prod_semicircleReal (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : Integrable (fun x => x) ν) :
    Integrable (fun p : ℝ × ℝ => log |p.1 - p.2|) (ν.prod semicircleReal) := by
  refine ⟨measurable_log_abs_sub.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ measurable_log_abs_sub.eNorm.aemeasurable]
  set C := ENNReal.ofReal (1 / π) *
    ∫⁻ u, (Icc (-1 : ℝ) 1).indicator (fun v => ‖log v‖ₑ) u
  have hCt : C < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    lintegral_indicator_eNorm_log_lt_top
  calc ∫⁻ x, ∫⁻ y, ‖log |(x, y).1 - (x, y).2|‖ₑ ∂semicircleReal ∂ν
      ≤ ∫⁻ x, (ENNReal.ofReal (|x| + 2) + C) ∂ν :=
        lintegral_mono fun x => lintegral_eNorm_log_abs_sub_le x
    _ = ∫⁻ x, ENNReal.ofReal (|x| + 2) ∂ν + C := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ < ⊤ := ENNReal.add_lt_top.mpr
        ⟨(hν.abs.add (integrable_const (2 : ℝ))).lintegral_lt_top, hCt⟩

private lemma integrable_log_abs_sub_semicircleReal_prod (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : Integrable (fun x => x) ν) :
    Integrable (fun p : ℝ × ℝ => log |p.1 - p.2|) (semicircleReal.prod ν) := by
  have h := (integrable_log_abs_sub_prod_semicircleReal ν hν).swap
  refine h.congr (Eventually.of_forall fun p => ?_)
  simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap, abs_sub_comm]

private lemma integrable_id_semicircleReal : Integrable (fun x : ℝ => x) semicircleReal := by
  simpa using integrable_pow_semicircleReal 1

/-- The diagonal is null for `α ⊗ β` when `β` has no atoms. -/
private lemma ae_ne_prod (α β : Measure ℝ) [SFinite β] (hβ : ∀ x, β {x} = 0) :
    ∀ᵐ p ∂(α.prod β), p.1 ≠ p.2 := by
  rw [ae_iff]
  simp only [ne_eq, not_not]
  rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
  have h : ∀ x : ℝ, Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := fun x => by
    ext y; simp [eq_comm]
  simp only [h, hβ, lintegral_zero]

private lemma abs_exp_neg_sub_exp_neg_le {b t : ℝ} (ht : 0 < t) :
    |exp (-(1 * t)) - exp (-(b * t))| ≤ t * (|1 - b| * exp (-min 1 b * t)) := by
  rcases le_total b 1 with hb1 | hb1
  · rw [min_eq_right hb1, abs_of_nonneg (by linarith : 0 ≤ 1 - b)]
    have h2 : exp (-(1 * t)) = exp (-(b * t)) * exp (-((1 - b) * t)) := by
      rw [← exp_add]; ring_nf
    have h3 : 1 - (1 - b) * t ≤ exp (-((1 - b) * t)) := by
      linarith [add_one_le_exp (-((1 - b) * t))]
    have h4 : 0 < exp (-(b * t)) := exp_pos _
    have h5 : exp (-(1 * t)) ≤ exp (-(b * t)) := exp_le_exp.mpr (by nlinarith)
    rw [abs_of_nonpos (by linarith), h2, show -b * t = -(b * t) by ring]
    nlinarith [mul_le_mul_of_nonneg_left h3 h4.le]
  · rw [min_eq_left hb1, abs_of_nonpos (by linarith : 1 - b ≤ 0)]
    have h2 : exp (-(b * t)) = exp (-(1 * t)) * exp (-((b - 1) * t)) := by
      rw [← exp_add]; ring_nf
    have h3 : 1 - (b - 1) * t ≤ exp (-((b - 1) * t)) := by
      linarith [add_one_le_exp (-((b - 1) * t))]
    have h4 : 0 < exp (-(1 * t)) := exp_pos _
    have h5 : exp (-(b * t)) ≤ exp (-(1 * t)) := exp_le_exp.mpr (by nlinarith)
    rw [abs_of_nonneg (by linarith), h2, show -1 * t = -(1 * t) by ring]
    nlinarith [mul_le_mul_of_nonneg_left h3 h4.le]

/-- Frullani's integral for `exp (-x)` and `b > 0`: `∫₀^∞ t⁻¹ (e^{-t} - e^{-bt}) dt = log b`. -/
private lemma frullani_exp {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t⁻¹ • (exp (-(1 * t)) - exp (-(b * t)))) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t⁻¹ • (exp (-(1 * t)) - exp (-(b * t))) = log b := by
  have hint : IntegrableOn (fun t : ℝ => t⁻¹ • (exp (-(1 * t)) - exp (-(b * t)))) (Ioi 0) := by
    have hm : 0 < min 1 b := lt_min one_pos hb
    have hmeas : Measurable fun t : ℝ => t⁻¹ • (exp (-(1 * t)) - exp (-(b * t))) := by fun_prop
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hm).const_mul |1 - b|)
      hmeas.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_))
    have ht' : 0 < t := ht
    rw [smul_eq_mul, norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht',
      inv_mul_le_iff₀ ht']
    exact abs_exp_neg_sub_exp_neg_le ht'
  refine ⟨hint, ?_⟩
  have hf : LocallyIntegrableOn (fun x : ℝ => exp (-x)) (Ioi 0) :=
    (by fun_prop : Continuous fun x : ℝ => exp (-x)).continuousOn.locallyIntegrableOn
      measurableSet_Ioi
  have hL : Tendsto (fun x : ℝ => exp (-x)) (𝓝[>] 0) (𝓝 1) := by
    have := (by fun_prop : Continuous fun x : ℝ => exp (-x)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have h := Frullani.integral_Ioi_eq (f := fun x : ℝ => exp (-x)) (a := 1) (b := b) hf one_pos hb
    hL Real.tendsto_exp_neg_atTop_nhds_zero hint
  rw [div_one, sub_zero, smul_eq_mul, mul_one] at h
  exact h

/-- The Gaussian kernel whose integral over `t > 0` is `-log |u|` for `u ≠ 0`. -/
private noncomputable def gaussKernel (t u : ℝ) : ℝ := (exp (-(t * u ^ 2)) - exp (-t)) / (2 * t)

private lemma gaussKernel_eq (t u : ℝ) :
    gaussKernel t u = -(1 / 2) * (t⁻¹ • (exp (-(1 * t)) - exp (-(u ^ 2 * t)))) := by
  rw [gaussKernel, smul_eq_mul, one_mul, mul_comm t (u ^ 2), div_eq_mul_inv, mul_inv]
  ring

private lemma integrableOn_gaussKernel {u : ℝ} (hu : u ≠ 0) :
    IntegrableOn (fun t => gaussKernel t u) (Ioi 0) := by
  simp_rw [gaussKernel_eq]
  exact (frullani_exp (by positivity : (0 : ℝ) < u ^ 2)).1.const_mul _

private lemma integral_gaussKernel {u : ℝ} (hu : u ≠ 0) :
    ∫ t in Ioi (0 : ℝ), gaussKernel t u = -log |u| := by
  simp_rw [gaussKernel_eq]
  rw [integral_const_mul, (frullani_exp (by positivity : (0 : ℝ) < u ^ 2)).2, Real.log_pow,
    Real.log_abs]
  push_cast
  ring

private lemma integral_norm_gaussKernel {u : ℝ} (hu : u ≠ 0) :
    ∫ t in Ioi (0 : ℝ), ‖gaussKernel t u‖ = ‖log |u|‖ := by
  rw [Real.norm_eq_abs]
  rcases le_total (u ^ 2) 1 with h | h
  · have hnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ gaussKernel t u := fun t ht => by
      have ht' : 0 < t := ht
      unfold gaussKernel
      refine div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr ?_)) (by linarith)
      nlinarith
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => Real.norm_of_nonneg (hnn t ht)),
      integral_gaussKernel hu, abs_of_nonpos (log_nonpos (abs_nonneg u)
        ((sq_le_one_iff_abs_le_one u).mp h))]
  · have hnp : ∀ t ∈ Ioi (0 : ℝ), gaussKernel t u ≤ 0 := fun t ht => by
      have ht' : 0 < t := ht
      unfold gaussKernel
      refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (exp_le_exp.mpr ?_)) (by linarith)
      nlinarith
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => Real.norm_of_nonpos (hnp t ht)),
      integral_neg, integral_gaussKernel hu, neg_neg, abs_of_nonneg (log_nonneg
        ((one_le_sq_iff_one_le_abs u).mp h))]

/-- `∫∫ exp (-t (x - y)²) dα(x) dβ(y)`. -/
private noncomputable def gaussPair (t : ℝ) (α β : Measure ℝ) : ℝ :=
  ∫ p, exp (-(t * (p.1 - p.2) ^ 2)) ∂(α.prod β)

private lemma integrable_exp_neg_mul_sq {t : ℝ} (ht : 0 ≤ t) (α β : Measure ℝ)
    [IsFiniteMeasure α] [IsFiniteMeasure β] :
    Integrable (fun p : ℝ × ℝ => exp (-(t * (p.1 - p.2) ^ 2))) (α.prod β) := by
  refine Integrable.of_bound (by fun_prop : Measurable fun p : ℝ × ℝ =>
    exp (-(t * (p.1 - p.2) ^ 2))).aestronglyMeasurable 1 (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff]
  nlinarith [sq_nonneg (p.1 - p.2)]

/-- The integrand `(∫∫ e^{-t(x-y)²} dα dβ - e^{-t})/(2t)` of the Frullani representation. -/
private noncomputable def gaussEnergy (t : ℝ) (α β : Measure ℝ) : ℝ :=
  (gaussPair t α β - exp (-t)) / (2 * t)

/-- **Frullani–Fubini step**: `-∫∫ log |x - y| dα dβ = ∫₀^∞ (∫∫ e^{-t(x-y)²} dα dβ - e^{-t})/(2t)`
for probability measures `α`, `β` when the diagonal is `α ⊗ β`-null and `log |x - y|` is
`α ⊗ β`-integrable. -/
private lemma neg_integral_log_abs_sub_eq (α β : Measure ℝ) [IsProbabilityMeasure α]
    [IsProbabilityMeasure β] (hdiag : ∀ᵐ p ∂(α.prod β), p.1 ≠ p.2)
    (hL : Integrable (fun p : ℝ × ℝ => log |p.1 - p.2|) (α.prod β)) :
    IntegrableOn (fun t => gaussEnergy t α β) (Ioi 0) ∧
      -∫ p, log |p.1 - p.2| ∂(α.prod β) = ∫ t in Ioi (0 : ℝ), gaussEnergy t α β := by
  have hmeas : Measurable (Function.uncurry fun (t : ℝ) (p : ℝ × ℝ) =>
      gaussKernel t (p.1 - p.2)) := by
    unfold gaussKernel; simp only [Function.uncurry_def]; fun_prop
  have hint : Integrable (Function.uncurry fun (t : ℝ) (p : ℝ × ℝ) => gaussKernel t (p.1 - p.2))
      ((volume.restrict (Ioi 0)).prod (α.prod β)) := by
    rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
    simp only [Function.uncurry_apply_pair]
    refine ⟨?_, ?_⟩
    · filter_upwards [hdiag] with p hp
      exact integrableOn_gaussKernel (sub_ne_zero.mpr hp)
    · refine hL.norm.congr ?_
      filter_upwards [hdiag] with p hp
      rw [integral_norm_gaussKernel (sub_ne_zero.mpr hp)]
  have hinner : ∀ t ∈ Ioi (0 : ℝ),
      ∫ p, gaussKernel t (p.1 - p.2) ∂(α.prod β) = gaussEnergy t α β := by
    intro t ht
    simp only [gaussKernel, gaussEnergy]
    rw [integral_div, integral_sub (integrable_exp_neg_mul_sq (le_of_lt ht) α β)
      (integrable_const _), integral_const]
    simp [gaussPair]
  have houter : ∫ p, (∫ t in Ioi (0 : ℝ), gaussKernel t (p.1 - p.2)) ∂(α.prod β) =
      -∫ p, log |p.1 - p.2| ∂(α.prod β) := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hdiag] with p hp
    exact integral_gaussKernel (sub_ne_zero.mpr hp)
  refine ⟨?_, ?_⟩
  · refine hint.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hinner t ht
  · rw [← houter, ← integral_integral_swap hint]
    exact setIntegral_congr_fun measurableSet_Ioi hinner

private lemma integrable_charFun_mul_conj (γ : Measure ℝ) [IsProbabilityMeasure γ]
    (α β : Measure ℝ) [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
    Integrable (fun ξ => charFun α ξ * conj (charFun β ξ)) γ := by
  refine Integrable.of_bound (((continuous_charFun (μ := α)).mul
    (continuous_charFun (μ := β)).star).aestronglyMeasurable) 1
    (Eventually.of_forall fun ξ => ?_)
  rw [norm_mul, Complex.norm_conj]
  exact (mul_le_mul (norm_charFun_le_one ξ) (norm_charFun_le_one ξ) (norm_nonneg _)
    zero_le_one).trans_eq (one_mul 1)

/-- The Gaussian kernel as a positive-definite form: for probability measures `α`, `β` and `t > 0`,
`∫∫ e^{-t(x-y)²} dα dβ = ∫ α̂(ξ) conj (β̂(ξ)) dγ_{2t}(ξ)`. -/
private lemma gaussPair_eq_integral_charFun {t : ℝ} (ht : 0 < t) (α β : Measure ℝ)
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
    (gaussPair t α β : ℂ) =
      ∫ ξ, charFun α ξ * conj (charFun β ξ) ∂(gaussianReal 0 (2 * t).toNNReal) := by
  have hcf : ∀ u : ℝ, ((exp (-(t * u ^ 2)) : ℝ) : ℂ) =
      ∫ ξ, Complex.exp (↑u * ↑ξ * Complex.I) ∂(gaussianReal 0 (2 * t).toNNReal) := by
    intro u
    rw [← charFun_apply_real, charFun_gaussianReal, Real.coe_toNNReal _ (by positivity)]
    push_cast
    congr 1
    ring
  have hint : Integrable (Function.uncurry fun (p : ℝ × ℝ) (ξ : ℝ) =>
      Complex.exp (↑(p.1 - p.2) * ↑ξ * Complex.I))
      ((α.prod β).prod (gaussianReal 0 (2 * t).toNNReal)) := by
    refine Integrable.of_bound (by fun_prop : Continuous (Function.uncurry fun (p : ℝ × ℝ)
      (ξ : ℝ) => Complex.exp (↑(p.1 - p.2) * ↑ξ * Complex.I))).aestronglyMeasurable 1
      (Eventually.of_forall fun z => ?_)
    simp only [Function.uncurry_def]
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  calc (gaussPair t α β : ℂ)
      = ∫ p, ((exp (-(t * (p.1 - p.2) ^ 2)) : ℝ) : ℂ) ∂(α.prod β) := integral_ofReal.symm
    _ = ∫ p, ∫ ξ, Complex.exp (↑(p.1 - p.2) * ↑ξ * Complex.I)
          ∂(gaussianReal 0 (2 * t).toNNReal) ∂(α.prod β) := by
        simp_rw [hcf]
    _ = ∫ ξ, ∫ p, Complex.exp (↑(p.1 - p.2) * ↑ξ * Complex.I) ∂(α.prod β)
          ∂(gaussianReal 0 (2 * t).toNNReal) := integral_integral_swap hint
    _ = ∫ ξ, charFun α ξ * conj (charFun β ξ) ∂(gaussianReal 0 (2 * t).toNNReal) := by
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        simp only
        rw [← charFun_neg, charFun_apply_real, charFun_apply_real, ← integral_prod_mul]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        simp only
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring

/-- `∫ |α̂ - β̂|² dγ_{2t}`. -/
private noncomputable def charFunGap (t : ℝ) (α β : Measure ℝ) : ℝ :=
  ∫ ξ, ‖charFun α ξ - charFun β ξ‖ ^ 2 ∂(gaussianReal 0 (2 * t).toNNReal)

private lemma charFunGap_nonneg (t : ℝ) (α β : Measure ℝ) : 0 ≤ charFunGap t α β :=
  integral_nonneg fun _ => by positivity

private lemma integral_norm_charFun_sub_sq (γ : Measure ℝ) [IsProbabilityMeasure γ]
    (α β : Measure ℝ) [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
    ∫ ξ, ((‖charFun α ξ - charFun β ξ‖ ^ 2 : ℝ) : ℂ) ∂γ =
      (∫ ξ, charFun α ξ * conj (charFun α ξ) ∂γ) - (∫ ξ, charFun α ξ * conj (charFun β ξ) ∂γ) -
        (∫ ξ, charFun β ξ * conj (charFun α ξ) ∂γ) + ∫ ξ, charFun β ξ * conj (charFun β ξ) ∂γ := by
  have h1 := integrable_charFun_mul_conj γ α α
  have h2 := integrable_charFun_mul_conj γ α β
  have h3 := integrable_charFun_mul_conj γ β α
  have h4 := integrable_charFun_mul_conj γ β β
  have e1 : ∫ ξ, (charFun α ξ * conj (charFun α ξ) - charFun α ξ * conj (charFun β ξ)) ∂γ =
      (∫ ξ, charFun α ξ * conj (charFun α ξ) ∂γ) - ∫ ξ, charFun α ξ * conj (charFun β ξ) ∂γ :=
    integral_sub h1 h2
  have e2 : ∫ ξ, (charFun α ξ * conj (charFun α ξ) - charFun α ξ * conj (charFun β ξ) -
      charFun β ξ * conj (charFun α ξ)) ∂γ =
      (∫ ξ, (charFun α ξ * conj (charFun α ξ) - charFun α ξ * conj (charFun β ξ)) ∂γ) -
        ∫ ξ, charFun β ξ * conj (charFun α ξ) ∂γ :=
    integral_sub (h1.sub h2) h3
  have e3 : ∫ ξ, (charFun α ξ * conj (charFun α ξ) - charFun α ξ * conj (charFun β ξ) -
      charFun β ξ * conj (charFun α ξ) + charFun β ξ * conj (charFun β ξ)) ∂γ =
      (∫ ξ, (charFun α ξ * conj (charFun α ξ) - charFun α ξ * conj (charFun β ξ) -
        charFun β ξ * conj (charFun α ξ)) ∂γ) + ∫ ξ, charFun β ξ * conj (charFun β ξ) ∂γ :=
    integral_add ((h1.sub h2).sub h3) h4
  rw [← e1, ← e2, ← e3]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub]
  ring

private lemma gaussPair_sub_add_eq_charFunGap {t : ℝ} (ht : 0 < t) (α β : Measure ℝ)
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
    gaussPair t α α - gaussPair t α β - gaussPair t β α + gaussPair t β β =
      charFunGap t α β := by
  apply Complex.ofReal_injective
  push_cast
  rw [gaussPair_eq_integral_charFun ht α α, gaussPair_eq_integral_charFun ht α β,
    gaussPair_eq_integral_charFun ht β α, gaussPair_eq_integral_charFun ht β β, charFunGap,
    ← integral_complex_ofReal, integral_norm_charFun_sub_sq]

/-- For probability measures `α`, `β` and `t > 0`, if `∫ |α̂ - β̂|² dγ_{2t} = 0`, then `α = β`: the
integrand is continuous and `γ_{2t}` charges every nonempty open set. -/
private lemma eq_of_charFunGap_eq_zero {t : ℝ} (ht : 0 < t) {α β : Measure ℝ}
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] (h : charFunGap t α β = 0) : α = β := by
  have hv : (2 * t).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; linarith
  have hcont : Continuous fun ξ => ‖charFun α ξ - charFun β ξ‖ ^ 2 :=
    ((continuous_charFun (μ := α)).sub (continuous_charFun (μ := β))).norm.pow 2
  have hint : Integrable (fun ξ => ‖charFun α ξ - charFun β ξ‖ ^ 2)
      (gaussianReal 0 (2 * t).toNNReal) := by
    refine Integrable.of_bound hcont.aestronglyMeasurable 4 (Eventually.of_forall fun ξ => ?_)
    have hα1 : ‖charFun α ξ‖ ≤ 1 := norm_charFun_le_one ξ
    have hβ1 : ‖charFun β ξ‖ ≤ 1 := norm_charFun_le_one ξ
    have h1 : ‖charFun α ξ - charFun β ξ‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [norm_nonneg (charFun α ξ - charFun β ξ)]
  rw [charFunGap, integral_eq_zero_iff_of_nonneg (fun ξ => by positivity) hint] at h
  have h' := (gaussianReal_absolutelyContinuous' 0 hv).ae_eq h
  rw [Continuous.ae_eq_iff_eq volume hcont continuous_zero] at h'
  refine Measure.ext_of_charFun (funext fun ξ => ?_)
  have := congrFun h' ξ
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff,
    norm_eq_zero] at this
  exact sub_eq_zero.mp this

/-- **Positive definiteness of the logarithmic energy.** For probability measures `α`, `β` on `ℝ`
without atoms, with `log |x - y|` integrable for the four products, the energy of `α - β`,
`-∫∫ log |x - y| d(α - β) d(α - β)`, is nonnegative, and it vanishes only if `α = β`. -/
private lemma logEnergyGap_nonneg_and_eq (α β : Measure ℝ) [IsProbabilityMeasure α]
    [IsProbabilityMeasure β] (hα : ∀ x, α {x} = 0) (hβ : ∀ x, β {x} = 0)
    (hαα : Integrable (fun p : ℝ × ℝ => log |p.1 - p.2|) (α.prod α))
    (hαβ : Integrable (fun p : ℝ × ℝ => log |p.1 - p.2|) (α.prod β))
    (hβα : Integrable (fun p : ℝ × ℝ => log |p.1 - p.2|) (β.prod α))
    (hββ : Integrable (fun p : ℝ × ℝ => log |p.1 - p.2|) (β.prod β)) :
    0 ≤ -(∫ p, log |p.1 - p.2| ∂(α.prod α)) + (∫ p, log |p.1 - p.2| ∂(α.prod β)) +
        (∫ p, log |p.1 - p.2| ∂(β.prod α)) - ∫ p, log |p.1 - p.2| ∂(β.prod β) ∧
      (-(∫ p, log |p.1 - p.2| ∂(α.prod α)) + (∫ p, log |p.1 - p.2| ∂(α.prod β)) +
        (∫ p, log |p.1 - p.2| ∂(β.prod α)) - ∫ p, log |p.1 - p.2| ∂(β.prod β) = 0 → α = β) := by
  obtain ⟨i1, e1⟩ := neg_integral_log_abs_sub_eq α α (ae_ne_prod α α hα) hαα
  obtain ⟨i2, e2⟩ := neg_integral_log_abs_sub_eq α β (ae_ne_prod α β hβ) hαβ
  obtain ⟨i3, e3⟩ := neg_integral_log_abs_sub_eq β α (ae_ne_prod β α hα) hβα
  obtain ⟨i4, e4⟩ := neg_integral_log_abs_sub_eq β β (ae_ne_prod β β hβ) hββ
  have hGeq : EqOn (fun t => gaussEnergy t α α - gaussEnergy t α β - gaussEnergy t β α +
      gaussEnergy t β β) (fun t => charFunGap t α β / (2 * t)) (Ioi 0) := by
    intro t ht
    simp only [gaussEnergy]
    rw [← gaussPair_sub_add_eq_charFunGap ht]
    ring
  have hint : IntegrableOn (fun t => charFunGap t α β / (2 * t)) (Ioi 0) :=
    (((i1.sub i2).sub i3).add i4).congr_fun hGeq measurableSet_Ioi
  have s1 : ∫ t in Ioi (0 : ℝ), (gaussEnergy t α α - gaussEnergy t α β) =
      (∫ t in Ioi (0 : ℝ), gaussEnergy t α α) - ∫ t in Ioi (0 : ℝ), gaussEnergy t α β :=
    integral_sub i1 i2
  have s2 : ∫ t in Ioi (0 : ℝ), (gaussEnergy t α α - gaussEnergy t α β - gaussEnergy t β α) =
      (∫ t in Ioi (0 : ℝ), (gaussEnergy t α α - gaussEnergy t α β)) -
        ∫ t in Ioi (0 : ℝ), gaussEnergy t β α :=
    integral_sub (i1.sub i2) i3
  have s3 : ∫ t in Ioi (0 : ℝ), (gaussEnergy t α α - gaussEnergy t α β - gaussEnergy t β α +
      gaussEnergy t β β) = (∫ t in Ioi (0 : ℝ), (gaussEnergy t α α - gaussEnergy t α β -
        gaussEnergy t β α)) + ∫ t in Ioi (0 : ℝ), gaussEnergy t β β :=
    integral_add ((i1.sub i2).sub i3) i4
  have hE : -(∫ p, log |p.1 - p.2| ∂(α.prod α)) + (∫ p, log |p.1 - p.2| ∂(α.prod β)) +
      (∫ p, log |p.1 - p.2| ∂(β.prod α)) - ∫ p, log |p.1 - p.2| ∂(β.prod β) =
      ∫ t in Ioi (0 : ℝ), charFunGap t α β / (2 * t) := by
    rw [← setIntegral_congr_fun measurableSet_Ioi hGeq, s3, s2, s1, ← e1, ← e2, ← e3, ← e4]
    ring
  have hnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ charFunGap t α β / (2 * t) := fun t ht =>
    div_nonneg (charFunGap_nonneg t α β) (by have : (0 : ℝ) < t := ht; linarith)
  refine ⟨hE ▸ setIntegral_nonneg measurableSet_Ioi hnn, fun h0 => ?_⟩
  rw [hE] at h0
  have hae := (integral_eq_zero_iff_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioi).mpr
    (Eventually.of_forall hnn)) hint).mp h0
  have hne : volume.restrict (Ioi (0 : ℝ)) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioi]; exact ENNReal.top_ne_zero
  have := ae_neBot.mpr hne
  obtain ⟨t, ht, ht0⟩ := ((ae_restrict_mem measurableSet_Ioi).and hae).exists
  have ht' : (0 : ℝ) < t := ht
  have hgap : charFunGap t α β = 0 := by
    simp only [Pi.zero_apply] at ht0
    rcases div_eq_zero_iff.mp ht0 with h | h
    · exact h
    · linarith
  exact eq_of_charFunGap_eq_zero ht' hgap

/-- The real kernel `log |x - y|⁻¹ + (x² + y²)/4 - (1/2 - log 2)` behind `logEnergyKernel`. -/
private noncomputable def kernelReal (p : ℝ × ℝ) : ℝ :=
  Real.log |p.1 - p.2|⁻¹ + (p.1 ^ 2 + p.2 ^ 2) / 4 - (1 / 2 - Real.log 2)

private lemma measurable_kernelReal : Measurable kernelReal := by
  unfold kernelReal; fun_prop

private lemma logEnergyKernel_of_ne {x y : ℝ} (h : x ≠ y) :
    logEnergyKernel x y = ENNReal.ofReal (kernelReal (x, y)) := by
  simp [logEnergyKernel, kernelReal, h]

private lemma kernelReal_eq (p : ℝ × ℝ) :
    kernelReal p = -log |p.1 - p.2| + (p.1 ^ 2 + p.2 ^ 2) / 4 - (1 / 2 - log 2) := by
  rw [kernelReal, Real.log_inv]

private lemma kernelReal_eq_fun : (kernelReal : ℝ × ℝ → ℝ) =
    fun p => -log |p.1 - p.2| + (p.1 ^ 2 + p.2 ^ 2) / 4 - (1 / 2 - log 2) :=
  funext kernelReal_eq

/-- Off the diagonal the kernel is nonnegative: with `d = |x - y|`,
`log d⁻¹ + (x² + y²)/4 - (1/2 - log 2) ≥ (d - 2)²/8`. -/
private lemma kernelReal_nonneg {p : ℝ × ℝ} (h : p.1 ≠ p.2) : 0 ≤ kernelReal p := by
  rw [kernelReal_eq]
  have hd0 : 0 < |p.1 - p.2| := abs_pos.mpr (sub_ne_zero.mpr h)
  have hlog : log (|p.1 - p.2| / 2) ≤ |p.1 - p.2| / 2 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [log_div hd0.ne' two_ne_zero] at hlog
  have hsq : (p.1 - p.2) ^ 2 / 8 ≤ (p.1 ^ 2 + p.2 ^ 2) / 4 := by
    nlinarith [sq_nonneg (p.1 + p.2)]
  have hd2 : |p.1 - p.2| ^ 2 = (p.1 - p.2) ^ 2 := sq_abs _
  nlinarith [sq_nonneg (|p.1 - p.2| - 2)]

private lemma kernelReal_lower (p : ℝ × ℝ) : (p.1 ^ 2 + p.2 ^ 2) / 8 ≤ kernelReal p + 5 := by
  rw [kernelReal_eq]
  have h1 : log |p.1 - p.2| ≤ |p.1 - p.2| := log_le_self (abs_nonneg _)
  have h2 : |p.1 - p.2| ≤ |p.1| + |p.2| := abs_sub _ _
  have h3 : |p.1| ≤ p.1 ^ 2 / 8 + 2 := by nlinarith [sq_nonneg (|p.1| - 4), sq_abs p.1]
  have h4 : |p.2| ≤ p.2 ^ 2 / 8 + 2 := by nlinarith [sq_nonneg (|p.2| - 4), sq_abs p.2]
  have h5 : 0 < log 2 := log_pos one_lt_two
  linarith

/-- A finite energy rules out atoms: an atom at `a` puts mass `ν {a}² > 0` on the value
`logEnergyKernel a a = ∞`. -/
private lemma measure_singleton_eq_zero_of_ne_top {ν : Measure ℝ}
    (h : ∫⁻ x, ∫⁻ y, logEnergyKernel x y ∂ν ∂ν ≠ ⊤) (a : ℝ) : ν {a} = 0 := by
  by_contra ha
  apply h
  have h1 : ∫⁻ y, logEnergyKernel a y ∂ν = ⊤ := by
    refine top_unique (le_trans (le_of_eq ?_) (setLIntegral_le_lintegral {a} _))
    rw [lintegral_singleton]
    simp [logEnergyKernel, ENNReal.top_mul ha]
  refine top_unique (le_trans (le_of_eq ?_) (setLIntegral_le_lintegral {a} _))
  rw [lintegral_singleton, h1, ENNReal.top_mul ha]

private lemma lintegral_logEnergyKernel_eq {ν : Measure ℝ} [SFinite ν] (hν : ∀ x, ν {x} = 0) :
    ∫⁻ x, ∫⁻ y, logEnergyKernel x y ∂ν ∂ν =
      ∫⁻ p, ENNReal.ofReal (kernelReal p) ∂(ν.prod ν) := by
  rw [lintegral_prod _ measurable_kernelReal.ennreal_ofReal.aemeasurable]
  refine lintegral_congr fun x => lintegral_congr_ae ?_
  have hx : ∀ᵐ y ∂ν, y ≠ x := by
    rw [ae_iff]; simpa using hν x
  filter_upwards [hx] with y hy
  exact logEnergyKernel_of_ne hy.symm

private lemma integrable_kernelReal {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ x, ν {x} = 0) (h : ∫⁻ x, ∫⁻ y, logEnergyKernel x y ∂ν ∂ν ≠ ⊤) :
    Integrable kernelReal (ν.prod ν) := by
  have hnn : 0 ≤ᵐ[ν.prod ν] kernelReal := by
    filter_upwards [ae_ne_prod ν ν hν] with p hp using kernelReal_nonneg hp
  refine ⟨measurable_kernelReal.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).mpr ?_⟩
  rw [← lintegral_logEnergyKernel_eq hν]
  exact lt_top_iff_ne_top.mpr h

private lemma lintegral_logEnergyKernel_eq_ofReal {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ x, ν {x} = 0) (hk : Integrable kernelReal (ν.prod ν)) :
    ∫⁻ x, ∫⁻ y, logEnergyKernel x y ∂ν ∂ν = ENNReal.ofReal (∫ p, kernelReal p ∂(ν.prod ν)) := by
  rw [lintegral_logEnergyKernel_eq hν, ofReal_integral_eq_lintegral_ofReal hk]
  filter_upwards [ae_ne_prod ν ν hν] with p hp using kernelReal_nonneg hp

private lemma integrable_sq_of_integrable_kernelReal {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hk : Integrable kernelReal (ν.prod ν)) : Integrable (fun x => x ^ 2) ν := by
  have h : Integrable (fun p : ℝ × ℝ => p.1 ^ 2) (ν.prod ν) := by
    refine Integrable.mono' ((hk.add (integrable_const 5)).const_mul 8)
      (by fun_prop : Measurable fun p : ℝ × ℝ => p.1 ^ 2).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    change ‖p.1 ^ 2‖ ≤ 8 * (kernelReal p + 5)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [kernelReal_lower p, sq_nonneg p.2]
  exact h.of_comp_fst (IsProbabilityMeasure.ne_zero ν)

private lemma integrable_log_of_integrable_kernelReal {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hk : Integrable kernelReal (ν.prod ν)) :
    Integrable (fun p : ℝ × ℝ => log |p.1 - p.2|) (ν.prod ν) := by
  have h2 := integrable_sq_of_integrable_kernelReal hk
  have hfst : Integrable (fun p : ℝ × ℝ => p.1 ^ 2) (ν.prod ν) := h2.comp_fst ν
  have hsnd : Integrable (fun p : ℝ × ℝ => p.2 ^ 2) (ν.prod ν) := h2.comp_snd ν
  have heq : (fun p : ℝ × ℝ => log |p.1 - p.2|) =
      fun p => (p.1 ^ 2 + p.2 ^ 2) / 4 - (1 / 2 - log 2) - kernelReal p := by
    funext p; rw [kernelReal_eq]; ring
  rw [heq]
  exact (((hfst.add hsnd).div_const 4).sub (integrable_const _)).sub hk

private lemma integrable_id_of_integrable_sq {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h2 : Integrable (fun x => x ^ 2) ν) : Integrable (fun x : ℝ => x) ν :=
  ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr h2).integrable one_le_two

private lemma integral_sq_semicircleReal : ∫ x, x ^ 2 ∂semicircleReal = 1 := by
  have h := integral_pow_two_mul_semicircleReal 1
  rw [mul_one, catalan_one, Nat.cast_one] at h
  exact h

private lemma integral_log_abs_sub_semicircleReal_prod_self :
    ∫ p, log |p.1 - p.2| ∂(semicircleReal.prod semicircleReal) = -(1 / 4) := by
  rw [integral_prod _ (integrable_log_abs_sub_prod_semicircleReal semicircleReal
    integrable_id_semicircleReal)]
  have hU : ∫ x, semicirclePotential x ∂semicircleReal =
      ∫ x, (x ^ 2 / 4 - 1 / 2) ∂semicircleReal := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_Icc_semicircleReal] with x hx
    exact semicirclePotential_of_mem_Icc hx
  change ∫ x, semicirclePotential x ∂semicircleReal = _
  rw [hU, integral_sub ((integrable_pow_semicircleReal 2).div_const 4) (integrable_const _),
    integral_div, integral_sq_semicircleReal, integral_const]
  simp only [one_div, probReal_univ, smul_eq_mul, one_mul]
  norm_num

/-- **Energy identity.** `∫∫ kernelReal dν dν = E(ν, σ) + 2 ∫ (x²/4 - U - 1/2) dν + 1/4 + log 2`,
where `E(ν, σ) = -∫∫ log |x - y| d(ν - σ) d(ν - σ)` and `U` is the semicircle potential, for a
probability law `ν` with finite second moment and integrable self and mixed logarithms. Under these
hypotheses, if `ν` is atomless, the left side equals `∫∫ g dν dν`. -/
private lemma integral_kernelReal_eq (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h2 : Integrable (fun x => x ^ 2) ν)
    (hνν : Integrable (fun p : ℝ × ℝ => log |p.1 - p.2|) (ν.prod ν))
    (hνσ : Integrable (fun p : ℝ × ℝ => log |p.1 - p.2|) (ν.prod semicircleReal))
    (hσν : Integrable (fun p : ℝ × ℝ => log |p.1 - p.2|) (semicircleReal.prod ν)) :
    ∫ p, kernelReal p ∂(ν.prod ν) =
      (-(∫ p, log |p.1 - p.2| ∂(ν.prod ν)) + (∫ p, log |p.1 - p.2| ∂(ν.prod semicircleReal)) +
        (∫ p, log |p.1 - p.2| ∂(semicircleReal.prod ν)) -
          ∫ p, log |p.1 - p.2| ∂(semicircleReal.prod semicircleReal)) +
      2 * ∫ x, (x ^ 2 / 4 - semicirclePotential x - 1 / 2) ∂ν + (1 / 4 + log 2) := by
  have hU : Integrable semicirclePotential ν := hνσ.integral_prod_left
  have hfst : Integrable (fun p : ℝ × ℝ => p.1 ^ 2) (ν.prod ν) := h2.comp_fst ν
  have hsnd : Integrable (fun p : ℝ × ℝ => p.2 ^ 2) (ν.prod ν) := h2.comp_snd ν
  have hq : Integrable (fun p : ℝ × ℝ => (p.1 ^ 2 + p.2 ^ 2) / 4) (ν.prod ν) :=
    (hfst.add hsnd).div_const 4
  have hνσ' : ∫ p, log |p.1 - p.2| ∂(ν.prod semicircleReal) = ∫ x, semicirclePotential x ∂ν :=
    integral_prod _ hνσ
  have hσν' : ∫ p, log |p.1 - p.2| ∂(semicircleReal.prod ν) = ∫ x, semicirclePotential x ∂ν := by
    rw [integral_prod_symm _ hσν]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [semicirclePotential, abs_sub_comm]
  have hk : ∫ p, kernelReal p ∂(ν.prod ν) =
      -(∫ p, log |p.1 - p.2| ∂(ν.prod ν)) + (1 / 2) * ∫ x, x ^ 2 ∂ν - (1 / 2 - log 2) := by
    have e1 : ∫ p, (-log |p.1 - p.2| + (p.1 ^ 2 + p.2 ^ 2) / 4 - (1 / 2 - log 2)) ∂(ν.prod ν) =
        (∫ p, (-log |p.1 - p.2| + (p.1 ^ 2 + p.2 ^ 2) / 4) ∂(ν.prod ν)) -
          ∫ _ : ℝ × ℝ, (1 / 2 - log 2) ∂(ν.prod ν) :=
      integral_sub (hνν.neg.add hq) (integrable_const _)
    have e2 : ∫ p, (-log |p.1 - p.2| + (p.1 ^ 2 + p.2 ^ 2) / 4) ∂(ν.prod ν) =
        (∫ p, -log |p.1 - p.2| ∂(ν.prod ν)) + ∫ p, (p.1 ^ 2 + p.2 ^ 2) / 4 ∂(ν.prod ν) :=
      integral_add hνν.neg hq
    have e3 : ∫ p, (p.1 ^ 2 + p.2 ^ 2) ∂(ν.prod ν) =
        (∫ p, p.1 ^ 2 ∂(ν.prod ν)) + ∫ p, p.2 ^ 2 ∂(ν.prod ν) :=
      integral_add hfst hsnd
    have e4 : ∫ p, (p.1 ^ 2 : ℝ) ∂(ν.prod ν) = ∫ x, x ^ 2 ∂ν := by
      rw [integral_fun_fst (fun x : ℝ => x ^ 2)]; simp
    have e5 : ∫ p, (p.2 ^ 2 : ℝ) ∂(ν.prod ν) = ∫ x, x ^ 2 ∂ν := by
      rw [integral_fun_snd (fun x : ℝ => x ^ 2)]; simp
    rw [kernelReal_eq_fun, e1, e2, integral_neg, integral_div, e3, e4, e5, integral_const]
    simp only [log_abs, probReal_univ, one_div, smul_eq_mul, one_mul, sub_left_inj,
      add_right_inj]
    ring
  have hA : ∫ x, (x ^ 2 / 4 - semicirclePotential x - 1 / 2) ∂ν =
      (1 / 4) * ∫ x, x ^ 2 ∂ν - ∫ x, semicirclePotential x ∂ν - 1 / 2 := by
    have e1 : ∫ x, (x ^ 2 / 4 - semicirclePotential x - 1 / 2) ∂ν =
        (∫ x, (x ^ 2 / 4 - semicirclePotential x) ∂ν) - ∫ _ : ℝ, (1 / 2 : ℝ) ∂ν :=
      integral_sub ((h2.div_const 4).sub hU) (integrable_const _)
    have e2 : ∫ x, (x ^ 2 / 4 - semicirclePotential x) ∂ν =
        (∫ x, x ^ 2 / 4 ∂ν) - ∫ x, semicirclePotential x ∂ν :=
      integral_sub (h2.div_const 4) hU
    rw [e1, e2, integral_div, integral_const]
    simp only [probReal_univ, one_div, smul_eq_mul, one_mul, sub_left_inj]
    ring
  rw [hk, hνσ', hσν', integral_log_abs_sub_semicircleReal_prod_self, hA]
  ring

/-- The forward direction: a probability law `ν` with energy at most `1/4 + log 2` equals `σ`. -/
private lemma eq_semicircleReal_of_lintegral_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h : ∫⁻ x, ∫⁻ y, logEnergyKernel x y ∂ν ∂ν ≤ ENNReal.ofReal (1 / 4 + log 2)) :
    ν = semicircleReal := by
  have hfin : ∫⁻ x, ∫⁻ y, logEnergyKernel x y ∂ν ∂ν ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hν := measure_singleton_eq_zero_of_ne_top hfin
  have hk := integrable_kernelReal hν hfin
  have h2 := integrable_sq_of_integrable_kernelReal hk
  have h1 := integrable_id_of_integrable_sq h2
  have hνν := integrable_log_of_integrable_kernelReal hk
  have hνσ := integrable_log_abs_sub_prod_semicircleReal ν h1
  have hσν := integrable_log_abs_sub_semicircleReal_prod ν h1
  have hσσ := integrable_log_abs_sub_prod_semicircleReal semicircleReal
    integrable_id_semicircleReal
  have hgap := logEnergyGap_nonneg_and_eq ν semicircleReal hν semicircleReal_singleton hνν hνσ
    hσν hσσ
  have hid := integral_kernelReal_eq ν h2 hνν hνσ hσν
  have hA : 0 ≤ ∫ x, (x ^ 2 / 4 - semicirclePotential x - 1 / 2) ∂ν :=
    integral_nonneg fun x => by
      change (0 : ℝ) ≤ _
      linarith [semicirclePotential_le x]
  have hc : 0 ≤ 1 / 4 + log 2 := by positivity
  rw [lintegral_logEnergyKernel_eq_ofReal hν hk, ENNReal.ofReal_le_ofReal_iff hc] at h
  exact hgap.2 (by linarith [hgap.1])

/-- The backward direction: the semicircle law has energy exactly `1/4 + log 2`. -/
private lemma lintegral_logEnergyKernel_semicircleReal :
    ∫⁻ x, ∫⁻ y, logEnergyKernel x y ∂semicircleReal ∂semicircleReal =
      ENNReal.ofReal (1 / 4 + log 2) := by
  have h2 : Integrable (fun x => x ^ 2) semicircleReal := integrable_pow_semicircleReal 2
  have hσσ := integrable_log_abs_sub_prod_semicircleReal semicircleReal
    integrable_id_semicircleReal
  have hk : Integrable kernelReal (semicircleReal.prod semicircleReal) := by
    rw [kernelReal_eq_fun]
    exact (hσσ.neg.add (((h2.comp_fst semicircleReal).add
      (h2.comp_snd semicircleReal)).div_const 4)).sub (integrable_const _)
  have hA : ∫ x, (x ^ 2 / 4 - semicirclePotential x - 1 / 2) ∂semicircleReal = 0 := by
    rw [← integral_zero ℝ ℝ]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_Icc_semicircleReal] with x hx
    rw [semicirclePotential_of_mem_Icc hx]
    simp
  rw [lintegral_logEnergyKernel_eq_ofReal semicircleReal_singleton hk,
    integral_kernelReal_eq semicircleReal h2 hσσ hσσ hσσ, hA]
  congr 1
  ring

end Proof

/-- **The semicircle law is the unique zero of the Ben Arous–Guionnet rate function** (Guionnet,
*Probability Surveys* 1 (2004), Theorem 3.1(1e); Anderson, Guionnet and Zeitouni (manuscript
numbering), Lemma 2.6.2(e)).
For `β > 0`, `I_β(μ) = 0` if and only if `μ` is the semicircle law on `[-2, 2]`. -/
public theorem benArousGuionnetRate_eq_zero_iff {β : ℝ} (hβ : 0 < β) (μ : ProbabilityMeasure ℝ) :
    benArousGuionnetRate β μ = 0 ↔ (μ : Measure ℝ) = ProbabilityTheory.semicircleReal := by
  have hβ2 : ENNReal.ofReal (β / 2) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  rw [benArousGuionnetRate, tsub_eq_zero_iff_le,
    show β / 8 + β / 2 * Real.log 2 = β / 2 * (1 / 4 + Real.log 2) by ring,
    ENNReal.ofReal_mul (by positivity), ENNReal.mul_le_mul_iff_right hβ2 ENNReal.ofReal_ne_top]
  refine ⟨eq_semicircleReal_of_lintegral_le (μ : Measure ℝ), fun h => ?_⟩
  rw [h, lintegral_logEnergyKernel_semicircleReal]

end MathlibExt.Probability.BenArousGuionnetWanted
