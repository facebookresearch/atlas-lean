/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open MeasureTheory ProbabilityTheory Real Finset WithLp

section Estimates

variable {ι : Type*} [Fintype ι]

/-- The norm of a standard Gaussian vector in a finite-dimensional Euclidean space is
integrable. -/
theorem integrable_norm_stdGaussian :
    Integrable (fun g : EuclideanSpace ℝ ι => ‖g‖) (stdGaussian (EuclideanSpace ℝ ι)) :=
  (IsGaussian.integrable_id (μ := stdGaussian (EuclideanSpace ℝ ι))).norm

/-- For a real function $c$ that is $L$-Lipschitz on a finite-dimensional Euclidean space, every
centre $x$, every real $\sigma$ and every vector $g$,
$|c(x+\sigma g)-c(x)|\le|\sigma|\,L\,\|g\|$. -/
theorem abs_lipschitz_add_smul_sub_le {c : EuclideanSpace ℝ ι → ℝ} {L : NNReal}
    (hc : LipschitzWith L c) (σ : ℝ) (x g : EuclideanSpace ℝ ι) :
    |c (x + σ • g) - c x| ≤ |σ| * (L : ℝ) * ‖g‖ := by
  simpa [Real.dist_eq, dist_eq_norm_sub, norm_smul, Real.norm_eq_abs, ← mul_assoc,
    mul_comm (L : ℝ) |σ|] using hc.dist_le_mul (x + σ • g) x

/-- For a real function $c$ that is $L$-Lipschitz on a finite-dimensional Euclidean space, every
centre $x$ and every real $\sigma$, the function $g\mapsto c(x+\sigma g)$ is integrable for the
standard Gaussian law. -/
theorem integrable_lipschitz_add_smul_stdGaussian {c : EuclideanSpace ℝ ι → ℝ} {L : NNReal}
    (hc : LipschitzWith L c) (σ : ℝ) (x : EuclideanSpace ℝ ι) :
    Integrable (fun g => c (x + σ • g)) (stdGaussian (EuclideanSpace ℝ ι)) := by
  have hi : Integrable (fun g : EuclideanSpace ℝ ι => |σ| * (L : ℝ) * ‖g‖ + |c x|)
      (stdGaussian (EuclideanSpace ℝ ι)) :=
    (integrable_norm_stdGaussian.const_mul (|σ| * (L : ℝ))).add (integrable_const _)
  refine hi.mono' (hc.continuous.comp (by fun_prop)).aestronglyMeasurable ?_
  refine ae_of_all _ fun g => ?_
  rw [Real.norm_eq_abs]
  calc
    |c (x + σ • g)| = |(c (x + σ • g) - c x) + c x| := by rw [sub_add_cancel]
    _ ≤ |c (x + σ • g) - c x| + |c x| := abs_add_le _ _
    _ ≤ _ := add_le_add_left (abs_lipschitz_add_smul_sub_le hc σ x g) _

/-- For a real function $c$ that is $L$-Lipschitz on a finite-dimensional Euclidean space, every
centre $x$ and every real $\sigma$, with $Z$ a standard Gaussian vector,
$|E[c(x+\sigma Z)]-c(x)|\le|\sigma|\,L\,E\|Z\|$. -/
theorem abs_integral_lipschitz_add_smul_sub_le {c : EuclideanSpace ℝ ι → ℝ} {L : NNReal}
    (hc : LipschitzWith L c) (σ : ℝ) (x : EuclideanSpace ℝ ι) :
    |(∫ g, c (x + σ • g) ∂stdGaussian (EuclideanSpace ℝ ι)) - c x| ≤
      |σ| * (L : ℝ) * ∫ g, ‖g‖ ∂stdGaussian (EuclideanSpace ℝ ι) := by
  have h := norm_integral_le_of_norm_le
    (integrable_norm_stdGaussian.const_mul (|σ| * (L : ℝ)))
    (f := fun g => c (x + σ • g) - c x)
    (ae_of_all _ fun g => by
      simpa only [Real.norm_eq_abs] using abs_lipschitz_add_smul_sub_le hc σ x g)
  rw [integral_sub (integrable_lipschitz_add_smul_stdGaussian hc σ x) (integrable_const _),
    Real.norm_eq_abs, integral_const_mul] at h
  simpa using h

end Estimates

/-- For a standard Gaussian vector $Z$ in Euclidean $n$-space, $E\|Z\|^2=n$. -/
theorem integral_norm_sq_stdGaussian (n : ℕ) :
    ∫ z : EuclideanSpace ℝ (Fin n), ‖z‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = n := by
  rw [← map_pi_eq_stdGaussian (ι := Fin n), integral_map (by fun_prop) (by fun_prop)]
  simp_rw [EuclideanSpace.real_norm_sq_eq]; rw [integral_finsetSum]
  · have mom : (∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1) = 1 := by
      have e := variance_eq_sub (μ := gaussianReal 0 1) IsGaussian.memLp_two_id
      simpa using e.symm
    have term (i : Fin n) :
        (∫ x : Fin n → ℝ, (x i) ^ 2 ∂Measure.pi (fun _ => gaussianReal 0 1)) = 1 :=
      (integral_comp_eval (μ := fun _ : Fin n => gaussianReal 0 1) (i := i)
        (f := fun x : ℝ => x ^ 2) (by fun_prop)).trans mom
    simp only [term, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  · intro i _; exact integrable_comp_eval (μ := fun _ : Fin n => gaussianReal 0 1)
      (i := i) (f := fun y : ℝ => y ^ 2)
      (IsGaussian.memLp_two_id (μ := gaussianReal 0 1)).integrable_sq

/-- For a standard Gaussian vector $Z$ in Euclidean $d$-space, $E\|Z\|\le\sqrt d$. -/
theorem integral_norm_stdGaussian_le_sqrt (d : ℕ) :
    ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤ sqrt d := by
  set μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have vn := variance_nonneg (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖) μ
  have norm2 : MemLp (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖) 2 μ :=
    (IsGaussian.memLp_two_id (μ := μ)).norm
  rw [variance_eq_sub norm2] at vn
  change 0 ≤ (∫ z, ‖z‖ ^ 2 ∂μ) - (∫ z, ‖z‖ ∂μ) ^ 2 at vn
  rw [integral_norm_sq_stdGaussian] at vn
  exact le_sqrt_of_sq_le (by linarith)

/-- **Distance to the evaluation point attains the worst Lipschitz error of Gaussian smoothing.**
Let $Z$ be standard Gaussian in Euclidean $d$-space. For $h\ge0$, replacing $f(x)$ by
$E[f(x+hZ)]$ causes error at most $h E\|Z\|$ for every real 1-Lipschitz test. The test
$z\mapsto\|z-x\|$ attains the bound. Moreover $E\|Z\|\le\sqrt d$, so the exact worst error is
at most $h\sqrt d$, including in dimension zero. No assertion about derivatives of the smoothed
test is made.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.39 and Proposition 11.79, p. 380, which ask for a smooth
approximation of a multidimensional Lipschitz test with uniform error and derivative bounds. For
standard Gaussian convolution the optimal uniform error over the Lipschitz class and the stated
square-root dimension upper bound are proved here; the higher derivative estimates are not
claimed. -/
theorem lipschitz_gaussian_smoothing_error (d : ℕ) (h : ℝ) (hh : 0 ≤ h)
    (x : EuclideanSpace ℝ (Fin d)) :
    let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
    let N := ∫ z, ‖z‖ ∂μ
    let err := fun f : EuclideanSpace ℝ (Fin d) → ℝ => |(∫ z, f (x+h • z) ∂μ)-f x|
    (∀ f, LipschitzWith 1 f → err f ≤ h*N) ∧ (∃ f,LipschitzWith 1 f ∧ err f=h*N) ∧
      N ≤ sqrt d := by
  intro μ N err
  have scale (z : EuclideanSpace ℝ (Fin d)) : ‖h • z‖=h*‖z‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hh]
  refine ⟨fun f hf => ?_, ?_, integral_norm_stdGaussian_le_sqrt d⟩
  · simpa [abs_of_nonneg hh] using abs_integral_lipschitz_add_smul_sub_le hf h x
  · refine ⟨fun z => dist z x, LipschitzWith.dist_left x,?_⟩
    have pos : 0 ≤ N := integral_nonneg fun _ => norm_nonneg _
    simp [err,dist_eq_norm,scale,N,integral_const_mul,abs_of_nonneg hh,abs_of_nonneg pos]

end MathlibExt.Complexity
