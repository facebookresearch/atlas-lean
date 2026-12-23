/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Gaussian-smoothed costs on the unit ball

An adversary chooses an input `x` in the closed Euclidean unit ball. Its cost is then averaged
at `x + σ • g`, where `g` has the standard Gaussian law. The cost is defined on the whole
space: noisy inputs need not stay in the ball. Both the expectation and the supremum are
extended nonnegative numbers, so divergence is not replaced by zero.

This is a fixed-scale normalized-input model inspired by Spielman and Teng's smoothed analysis.
Their general definition uses the input-dependent scale $\sigma\|x\|_*$; here the same scale is
used at every `x` in the closed unit ball. A real `σ` is allowed (the noise standard deviation
is `|σ|`).

For a globally Lipschitz nonnegative real cost, the Gaussian first norm moment bounds the
change in expected cost uniformly in `x`. The same error controls the difference between
the finite smoothed and worst-case suprema.

## References

* D. A. Spielman and S.-H. Teng, *Smoothed analysis of algorithms: Why the simplex algorithm
  usually takes polynomial time*, J. ACM **51** (3), 385–463 (2004), §1.2, equation (3), p. 389.
  [Paper](https://courses.cs.duke.edu/cps296.2/spring07/papers/p385-a_spielman.pdf)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Cslib.Algorithms.Lean.SmoothedComplexity

variable {ι : Type*} [Fintype ι]

/-- **Gaussian-perturbed expected cost.** For a measurable cost `c` valued in `[0, ∞]`, take the
extended expectation of `c (x + σ • g)` over a standard Gaussian input vector `g`. -/
noncomputable def gaussianExpectedCost (c : EuclideanSpace ℝ ι → ℝ≥0∞)
    (σ : ℝ) (x : EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  ∫⁻ g, c (x + σ • g) ∂(stdGaussian (EuclideanSpace ℝ ι))

/-- For a measurable cost, its Gaussian-perturbed expectation is measurable in the center. -/
theorem measurable_gaussianExpectedCost {c : EuclideanSpace ℝ ι → ℝ≥0∞} (hc : Measurable c)
    (σ : ℝ) : Measurable (gaussianExpectedCost c σ) := by
  unfold gaussianExpectedCost
  exact (hc.comp (show Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
    p.1 + σ • p.2) by fun_prop)).lintegral_prod_right'

/-- **Gaussian-smoothed cost on the closed unit ball.** Take the supremum, over all `x` with
`‖x‖ ≤ 1`, of the extended expected cost at `x + σ • g` for a standard Gaussian vector `g`. The
noise scale is fixed across the ball, and the cost `c` is measurable on the whole input space.

Source: Spielman and Teng, *Smoothed Analysis of Algorithms*, J. ACM 51(3), §1.2,
equation (3), p. 389 ([paper](https://courses.cs.duke.edu/cps296.2/spring07/papers/p385-a_spielman.pdf)).
Their general definition uses an input-dependent scale. -/
noncomputable def gaussianSmoothedCost (c : EuclideanSpace ℝ ι → ℝ≥0∞) (σ : ℝ) : ℝ≥0∞ :=
  ⨆ x : Metric.closedBall (0 : EuclideanSpace ℝ ι) 1, gaussianExpectedCost c σ x

/-- **Polynomial smoothed complexity.** The cost at each input size `n` is measurable, and
one polynomial in `n` and `1 / σ` bounds the Gaussian-smoothed cost on the closed unit ball
for every `n` and every positive noise scale `σ`. The coordinate type `I n` may vary with size.
Nonnegative coefficients suffice since taking absolute values only increases the bound on
nonnegative arguments. We use a fixed noise scale across the ball; the citation is background
on smoothed analysis, not a claim that the models coincide.

Source: [D. A. Spielman and S.-H. Teng, *Smoothed analysis of algorithms: Why the simplex
algorithm usually takes polynomial time*
(§1.2, equation (3), p. 389)][spielman2004smoothed] (not read; unverified). -/
def HasPolynomialSmoothedComplexity {I : ℕ → Type*} [∀ n, Fintype (I n)]
    (c : ∀ n, EuclideanSpace ℝ (I n) → ℝ≥0∞) : Prop :=
  (∀ n, Measurable (c n)) ∧
    ∃ p : MvPolynomial (Fin 2) ℝ≥0, ∀ (n : ℕ) (σ : ℝ≥0), 0 < σ →
      gaussianSmoothedCost (c n) σ ≤ ↑(MvPolynomial.eval ![(n : ℝ≥0), σ⁻¹] p)

/-- **Worst-case cost on the closed unit ball.** Take the supremum of the unperturbed costs `c x`
over all `x` with `‖x‖ ≤ 1`. -/
noncomputable def worstCaseCost (c : EuclideanSpace ℝ ι → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ x : Metric.closedBall (0 : EuclideanSpace ℝ ι) 1, c x

/-- Zero Gaussian noise leaves the expected cost equal to the cost at the original input. -/
@[simp] theorem gaussianExpectedCost_zero (c : EuclideanSpace ℝ ι → ℝ≥0∞)
    (x : EuclideanSpace ℝ ι) : gaussianExpectedCost c 0 x = c x := by
  simp [gaussianExpectedCost, lintegral_const]

/-- At noise scale zero, the Gaussian-smoothed cost equals the worst-case cost. -/
@[simp] theorem gaussianSmoothedCost_zero (c : EuclideanSpace ℝ ι → ℝ≥0∞) :
    gaussianSmoothedCost c 0 = worstCaseCost c := by
  simp [gaussianSmoothedCost, worstCaseCost]

/-- The smoothed supremum of a constant cost is that constant, even for an infinite cost. -/
@[simp] theorem gaussianSmoothedCost_const (a : ℝ≥0∞) (σ : ℝ) :
    gaussianSmoothedCost (fun _ : EuclideanSpace ℝ ι ↦ a) σ = a := by
  have := (Metric.nonempty_closedBall (x := (0 : EuclideanSpace ℝ ι)) (ε := 1)).2
    zero_le_one |>.to_subtype
  simp [gaussianSmoothedCost, gaussianExpectedCost, lintegral_const]

/-- In dimension zero the input and its perturbation are both zero, so the smoothed supremum
is the cost at zero at every noise scale. -/
@[simp] theorem gaussianSmoothedCost_of_isEmpty [IsEmpty ι] (c : EuclideanSpace ℝ ι → ℝ≥0∞)
    (σ : ℝ) : gaussianSmoothedCost c σ = c 0 := by
  have h : c = fun _ ↦ c 0 := by
    funext x
    congr 1
    ext i
    exact isEmptyElim i
  calc
    gaussianSmoothedCost c σ = gaussianSmoothedCost (fun _ : EuclideanSpace ℝ ι ↦ c 0) σ :=
      congrArg (gaussianSmoothedCost · σ) h
    _ = c 0 := gaussianSmoothedCost_const _ _

section Lipschitz

local notation "γ" => stdGaussian (EuclideanSpace ℝ ι)

variable {c : EuclideanSpace ℝ ι → ℝ} {L : ℝ≥0}

private theorem integrable_norm_stdGaussian : Integrable (fun g ↦ ‖g‖) γ :=
  (IsGaussian.integrable_id (μ := γ)).norm

private theorem abs_cost_add_smul_sub_le (hc : LipschitzWith L c) (σ : ℝ)
    (x g : EuclideanSpace ℝ ι) : |c (x + σ • g) - c x| ≤ |σ| * (L : ℝ) * ‖g‖ := by
  simpa [Real.dist_eq, dist_eq_norm_sub, norm_smul, Real.norm_eq_abs, ← mul_assoc,
    mul_comm (L : ℝ) |σ|] using hc.dist_le_mul (x + σ • g) x

/-- A globally Lipschitz real cost is integrable at every Gaussian-perturbed input: its norm
is bounded by `‖c x‖ + |σ| * L * ‖g‖`, and the Gaussian has a finite first norm moment. -/
theorem integrable_cost_add_smul (hc : LipschitzWith L c) (σ : ℝ) (x : EuclideanSpace ℝ ι) :
    Integrable (fun g ↦ c (x + σ • g)) γ := by
  have hi : Integrable (fun g ↦ |σ| * (L : ℝ) * ‖g‖ + |c x|) γ :=
    (integrable_norm_stdGaussian.const_mul (|σ| * (L : ℝ))).add (integrable_const _)
  refine hi.mono' (hc.continuous.comp (by fun_prop)).aestronglyMeasurable ?_
  refine ae_of_all _ fun g ↦ ?_
  rw [Real.norm_eq_abs]
  calc
    |c (x + σ • g)| = |(c (x + σ • g) - c x) + c x| := by rw [sub_add_cancel]
    _ ≤ |c (x + σ • g) - c x| + |c x| := abs_add_le _ _
    _ ≤ _ := add_le_add_left (abs_cost_add_smul_sub_le hc σ x g) _

/-- For a globally Lipschitz nonnegative real cost, the extended expectation is the image of
its finite real integral under `ENNReal.ofReal`. -/
theorem gaussianExpectedCost_eq_ofReal_integral (hc : LipschitzWith L c) (hn : ∀ x, 0 ≤ c x)
    (σ : ℝ) (x : EuclideanSpace ℝ ι) :
    gaussianExpectedCost (fun y ↦ ENNReal.ofReal (c y)) σ x =
      ENNReal.ofReal (∫ g, c (x + σ • g) ∂γ) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_cost_add_smul hc σ x)
    (ae_of_all _ fun g ↦ hn (x + σ • g))).symm

/-- For a nonnegative real cost with global Lipschitz constant `L`, the finite expected cost
at center `x` differs from `c x` by at most `|σ| * L * E ‖g‖`, where `g` has the standard
Gaussian law. The bound is uniform over all centers `x`. -/
theorem abs_gaussianExpectedCost_sub_le (hc : LipschitzWith L c) (hn : ∀ x, 0 ≤ c x)
    (σ : ℝ) (x : EuclideanSpace ℝ ι) :
    |(gaussianExpectedCost (fun y ↦ ENNReal.ofReal (c y)) σ x).toReal - c x| ≤
      |σ| * (L : ℝ) * ∫ g, ‖g‖ ∂γ := by
  rw [gaussianExpectedCost_eq_ofReal_integral hc hn, ENNReal.toReal_ofReal
    (integral_nonneg fun g ↦ hn (x + σ • g))]
  have h := norm_integral_le_of_norm_le
    (integrable_norm_stdGaussian.const_mul (|σ| * (L : ℝ)))
    (f := fun g ↦ c (x + σ • g) - c x)
    (ae_of_all _ fun g ↦ by
      simpa only [Real.norm_eq_abs] using abs_cost_add_smul_sub_le hc σ x g)
  rw [integral_sub (integrable_cost_add_smul hc σ x) (integrable_const _),
    Real.norm_eq_abs, integral_const_mul] at h
  simpa using h

/-- For a globally Lipschitz nonnegative real cost, the worst-case and Gaussian-smoothed
suprema are finite. Each is bounded by the other plus `|σ| * L * E ‖g‖`. -/
theorem gaussianSmoothedCost_bounds (hc : LipschitzWith L c) (hn : ∀ x, 0 ≤ c x) (σ : ℝ) :
    let cost := fun x ↦ ENNReal.ofReal (c x)
    let ε := ENNReal.ofReal (|σ| * (L : ℝ) * ∫ g, ‖g‖ ∂γ)
    worstCaseCost cost < ∞ ∧ gaussianSmoothedCost cost σ < ∞ ∧
      gaussianSmoothedCost cost σ ≤ worstCaseCost cost + ε ∧
      worstCaseCost cost ≤ gaussianSmoothedCost cost σ + ε := by
  let cost := fun x ↦ ENNReal.ofReal (c x)
  let ε := |σ| * (L : ℝ) * ∫ g, ‖g‖ ∂γ
  have hε : 0 ≤ ε := mul_nonneg (mul_nonneg (abs_nonneg _) L.coe_nonneg)
    (integral_nonneg fun _ ↦ norm_nonneg _)
  have hfin (x : EuclideanSpace ℝ ι) : gaussianExpectedCost cost σ x ≠ ∞ := by
    rw [gaussianExpectedCost_eq_ofReal_integral hc hn]
    exact ENNReal.ofReal_ne_top
  have hworst : worstCaseCost cost < ∞ := by
    refine lt_of_le_of_lt (b := ENNReal.ofReal (c 0 + (L : ℝ)))
      (iSup_le fun x ↦ ENNReal.ofReal_mono ?_) ENNReal.ofReal_lt_top
    have hx : ‖(x : EuclideanSpace ℝ ι)‖ ≤ 1 := by
      simpa only [dist_zero_right] using Metric.mem_closedBall.mp x.property
    have h := hc.dist_le_mul (x : EuclideanSpace ℝ ι) 0
    rw [dist_zero_right, Real.dist_eq] at h
    have h' := h.trans (mul_le_of_le_one_right L.coe_nonneg hx)
    exact sub_le_iff_le_add'.mp ((le_abs_self _).trans h')
  have := (Metric.nonempty_closedBall (x := (0 : EuclideanSpace ℝ ι)) (ε := 1)).2
    zero_le_one |>.to_subtype
  have hupper : gaussianSmoothedCost cost σ ≤ worstCaseCost cost + ENNReal.ofReal ε := by
    rw [gaussianSmoothedCost, worstCaseCost, ENNReal.iSup_add]
    refine iSup_le fun x ↦ le_iSup_of_le x ?_
    have h := (abs_le.mp (abs_gaussianExpectedCost_sub_le hc hn σ x)).2
    rw [← ENNReal.ofReal_toReal (hfin x), ← ENNReal.ofReal_add (hn x) hε]
    exact ENNReal.ofReal_mono (sub_le_iff_le_add'.mp h)
  have hlower : worstCaseCost cost ≤ gaussianSmoothedCost cost σ + ENNReal.ofReal ε := by
    rw [gaussianSmoothedCost, worstCaseCost, ENNReal.iSup_add]
    refine iSup_le fun x ↦ le_iSup_of_le x ?_
    have h := (abs_le.mp (abs_gaussianExpectedCost_sub_le hc hn σ x)).1
    rw [← ENNReal.ofReal_toReal (hfin x), ← ENNReal.ofReal_add ENNReal.toReal_nonneg hε]
    exact ENNReal.ofReal_mono (by linarith)
  exact ⟨hworst, hupper.trans_lt (ENNReal.add_lt_top.mpr ⟨hworst, ENNReal.ofReal_lt_top⟩),
    hupper, hlower⟩

end Lipschitz

end Cslib.Algorithms.Lean.SmoothedComplexity
