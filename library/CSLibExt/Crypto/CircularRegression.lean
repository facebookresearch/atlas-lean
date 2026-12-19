/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Circular regression for one-dimensional LWE

The circular regression model of Lauter et al. for one-dimensional LWE samples
`bᵢ ≡ aᵢ s + eᵢ (mod p)`: angles of residues, the von Mises density and its grid normalization on
the `p` angle classes, the circular loss, its grid likelihood, the gradient iteration, its halting
predicate and its rounded output.

Sources: K. Lauter, C. Yuanchen Li, K. Maughan, R. Newton, and M. Srivastava, "Machine Learning
for Modular Multiplication", Research Directions in Number Theory, Association for Women in
Mathematics Series 39, Springer, 2026, https://doi.org/10.1007/978-3-032-11183-8_9, Section 2;
arXiv:2402.19254v1, https://arxiv.org/abs/2402.19254v1, Section 2.
-/

@[expose] public section

namespace Cslib.Crypto.CircularRegression

open scoped BigOperators

/-- **Angle of an integer modulo `p`.** The real number `2π z / p`, not reduced modulo `2π`. -/
noncomputable def angle (p : ℕ) (z : ℤ) : ℝ :=
  2 * Real.pi * (z : ℝ) / (p : ℝ)

/-- **Modified Bessel function of order zero.** `I₀(κ) = (1/2π) ∫ θ in -π..π, exp (κ cos θ)`. -/
noncomputable def besselI0 (κ : ℝ) : ℝ :=
  (∫ θ in -Real.pi..Real.pi, Real.exp (κ * Real.cos θ)) / (2 * Real.pi)

/-- **Von Mises density.** `exp (κ cos (θ - μ)) / (2π I₀(κ))`, with location `μ` and concentration
`κ`. -/
noncomputable def vonMisesDensity (μ κ θ : ℝ) : ℝ :=
  Real.exp (κ * Real.cos (θ - μ)) / (2 * Real.pi * besselI0 κ)

/-- **Normalizer of the von Mises grid model on `p` angle classes.** `∑ k < p, vonMisesDensity μ κ
(2π k / p)`. -/
noncomputable def gridNormalizer (p : ℕ) (κ μ : ℝ) : ℝ :=
  ∑ k : Fin p, vonMisesDensity μ κ (angle p (k.val : ℤ))

/-- **Von Mises grid mass of an angle.** `vonMisesDensity μ κ θ / gridNormalizer p κ μ`. -/
noncomputable def gridMass (p : ℕ) (κ μ θ : ℝ) : ℝ :=
  vonMisesDensity μ κ θ / gridNormalizer p κ μ

/-- **Circular regression loss.** `L(s) = -∑ᵢ cos (angle p bᵢ - (2π/p) aᵢ s)` at a real candidate
`s`. -/
noncomputable def loss {m : ℕ} (p : ℕ) (a b : Fin m → ℤ) (s : ℝ) : ℝ :=
  -∑ i, Real.cos (angle p (b i) - (2 * Real.pi / (p : ℝ)) * (a i : ℝ) * s)

/-- **Von Mises grid likelihood of an integer candidate.** `∏ᵢ gridMass p κ (angle p (aᵢ s))
(angle p bᵢ)`. -/
noncomputable def gridLikelihood {m : ℕ} (p : ℕ) (κ : ℝ) (a b : Fin m → ℤ) (s : ℤ) : ℝ :=
  ∏ i, gridMass p κ (angle p (a i * s)) (angle p (b i))

/-- **Circular regression iterates.** `s₀ = initial` and
`s_{t+1} = s_t + η (2π/p) ∑ᵢ aᵢ sin (angle p bᵢ - (2π/p) aᵢ s_t)`. -/
noncomputable def iterates {m : ℕ} (p : ℕ) (a b : Fin m → ℤ) (η initial : ℝ) : ℕ → ℝ
  | 0 => initial
  | t + 1 => iterates p a b η initial t +
      η * (2 * Real.pi / (p : ℝ)) *
        ∑ i, (a i : ℝ) * Real.sin
          (angle p (b i) - (2 * Real.pi / (p : ℝ)) * (a i : ℝ) * iterates p a b η initial t)

/-- **Halting step of the circular regression.** `t` is the first step whose loss is at most
`-m + ε`. -/
def haltsAt {m : ℕ} (p : ℕ) (a b : Fin m → ℤ) (η initial ε : ℝ) (t : ℕ) : Prop :=
  loss p a b (iterates p a b η initial t) ≤ -(m : ℝ) + ε ∧
    ∀ u : ℕ, u < t → ¬loss p a b (iterates p a b η initial u) ≤ -(m : ℝ) + ε

/-- **Rounded output of the circular regression.** `⌊s_t + 1/2⌋`, the integer in
`(s_t - 1/2, s_t + 1/2]`, so that half-integer ties round upward. -/
noncomputable def output {m : ℕ} (p : ℕ) (a b : Fin m → ℤ) (η initial : ℝ) (t : ℕ) : ℤ :=
  ⌊iterates p a b η initial t + 1 / 2⌋

/-- **The rounded output is the integer in `(s_t - 1/2, s_t + 1/2]`.** -/
theorem output_eq_iff {m : ℕ} (p : ℕ) (a b : Fin m → ℤ) (η initial : ℝ) (t : ℕ) (n : ℤ) :
    output p a b η initial t = n ↔
      iterates p a b η initial t - 1 / 2 < (n : ℝ) ∧
        (n : ℝ) ≤ iterates p a b η initial t + 1 / 2 := by
  rw [output, Int.floor_eq_iff]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

end Cslib.Crypto.CircularRegression
