/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Fourier.FourierLaplace
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.Topology.Bornology.Basic

/-!
# Holomorphy and decay between two exponential tail rates

A target statement about the transform `F z = (2π)⁻¹ ∫ u x e^{-i x z} dx` of a function `u` on the
real line with exponential decay rates `a < b` on its two sides: it asks for absolute convergence
of the integral on the open strip `a < Im z < b`, holomorphy of `F` there, and decay of `F` at
infinity within every closed substrip `a + ε ≤ Im z ≤ b - ε`.

## Implementation notes

`F z` is written as `(2π)⁻¹ * Fourier.fourierLaplace u (z / (2π))`, that is, `(2π)⁻¹` times the
Fourier–Laplace transform `∫ u x e^{-2π i x w} dx` at `w = z / (2π)`; the first example below
checks that this is `(2π)⁻¹ ∫ u x e^{-i x z} dx`. Lebesgue measurability of `u` is
`AEStronglyMeasurable u volume`. The decay at infinity within the closed substrip is convergence
along the filter `Bornology.cobounded ℂ ⊓ 𝓟 {z | a + ε ≤ z.im ∧ z.im ≤ b - ε}`.

## References

* [V. Ivrii, *Partial Differential Equations*
  (Appendix 5.2.B, p. 191) (not read; unverified)][ivrii2021pde]
-/

@[expose] public section

namespace MathlibExt.Analysis.Fourier.ExponentialTailStripWanted

open MeasureTheory Filter Topology

/-- **Holomorphy and decay between two exponential tail rates.** Let $u : \mathbb R \to \mathbb C$
be Lebesgue measurable, and fix real rates $a < b$ and a constant $C > 0$ such that
$|u(x)| \le C e^{-ax}$ for $x \le 0$ and $|u(x)| \le C e^{-bx}$ for $x \ge 0$. Use the transform
$F(z) = (2\pi)^{-1} \int_{\mathbb R} u(x) e^{-ixz} \, dx$, that is, $(2\pi)^{-1}$ times the
Fourier–Laplace transform $\int_{\mathbb R} u(x) e^{-2\pi i x w} \, dx$ at $w = z / (2\pi)$.
V. Ivrii, *Partial Differential Equations* (Appendix 5.2.B, p. 191) (not read; unverified) states
that the integral converges and that $F$ is holomorphic on $a < \operatorname{Im} z < b$, and that
for every $\varepsilon > 0$ with $a + \varepsilon \le b - \varepsilon$, $F(z) \to 0$ as
$|z| \to \infty$ within $a + \varepsilon \le \operatorname{Im} z \le b - \varepsilon$. The target
statement also asks that the integral converge absolutely on that open strip, and it asserts no
convergence on either edge of the strip. Here measurable means almost everywhere strongly
measurable for Lebesgue measure.

Source: [V. Ivrii, *Partial Differential Equations* (Appendix 5.2.B, introduction (a),
(5.2.B.1)–(5.2.B.2) and the statement immediately following,
p. 191) (not read; unverified)][ivrii2021pde]. -/
theorem_wanted holomorphy_and_decay_between_exponential_tail_rates {u : ℝ → ℂ}
    (hu : AEStronglyMeasurable u volume) {a b C : ℝ} (hab : a < b) (hC : 0 < C)
    (hneg : ∀ x : ℝ, x ≤ 0 → ‖u x‖ ≤ C * Real.exp (-a * x))
    (hpos : ∀ x : ℝ, 0 ≤ x → ‖u x‖ ≤ C * Real.exp (-b * x)) :
    let F : ℂ → ℂ := fun z =>
      (2 * Real.pi : ℂ)⁻¹ * Fourier.fourierLaplace u (z / (2 * Real.pi))
    (∀ z : ℂ, a < z.im → z.im < b →
        Integrable (fun x : ℝ => u x * Complex.exp (-(Complex.I * x * z)))) ∧
      DifferentiableOn ℂ F {z : ℂ | a < z.im ∧ z.im < b} ∧
      ∀ ε : ℝ, 0 < ε → a + ε ≤ b - ε →
        Tendsto F (Bornology.cobounded ℂ ⊓ 𝓟 {z : ℂ | a + ε ≤ z.im ∧ z.im ≤ b - ε}) (𝓝 0)

/-- The transform in the statement has the normalization above:
`(2π)⁻¹ * Fourier.fourierLaplace u (z / (2π))` is `(2π)⁻¹ ∫ u x e^{-i x z} dx`. -/
example (u : ℝ → ℂ) (z : ℂ) :
    (2 * Real.pi : ℂ)⁻¹ * Fourier.fourierLaplace u (z / (2 * Real.pi)) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ x : ℝ, u x * Complex.exp (-(Complex.I * x * z)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  unfold Fourier.fourierLaplace
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  congr 2
  field_simp

/-- The indicator of `[0, 1]` meets the hypotheses with rates `0 < 1` and constant `e`. -/
example :
    let u : ℝ → ℂ := (Set.Icc (0 : ℝ) 1).indicator 1
    AEStronglyMeasurable u volume ∧
      (∀ x : ℝ, x ≤ 0 → ‖u x‖ ≤ Real.exp 1 * Real.exp (-0 * x)) ∧
      ∀ x : ℝ, 0 ≤ x → ‖u x‖ ≤ Real.exp 1 * Real.exp (-1 * x) := by
  intro u
  refine ⟨(measurable_const.indicator measurableSet_Icc).aestronglyMeasurable, fun x _ => ?_,
    fun x hx => ?_⟩
  · have h1 : ‖u x‖ ≤ 1 := by
      simp only [u, Set.indicator, Pi.one_apply]
      split_ifs <;> simp
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  · simp only [u, Set.indicator, Pi.one_apply]
    split_ifs with h
    · rw [norm_one, ← Real.exp_add]
      exact Real.one_le_exp (by linarith [h.2])
    · rw [norm_zero]
      positivity

end MathlibExt.Analysis.Fourier.ExponentialTailStripWanted
