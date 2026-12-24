/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.DiscreteDelay
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Juvenile–adult predator–prey equations with a maturation delay

The state is `(R, J, A)` for prey, juvenile predators and adult predators. The delayed
system starts at physical time `τ`. For predation by adults alone, the reduced characteristic
function has a necessary condition for imaginary roots, expressed by a real quartic.

The definitions follow the ATLAS page `af_db5a1b146aa1f921eaa6e2dc`, model and item 2.
Its reference is M. Mohr, M. V. Barbarossa and C. Kuttler, *Predator-Prey Interactions,
Age Structures and Delay Equations*, arXiv:1308.2532 (2013), sections Model derivation
and Analytical Results (not read; unverified).
-/

@[expose] public noncomputable section

open MathlibExt.Analysis.ODE.DiscreteDelay

namespace JuvenileAdultDelay

/-- Parameters of the delayed system: prey growth rate `r` and capacity `K`, mortalities
`μ₁, μ₂` of juveniles and adults, adult birth coefficient `b₂`, maturation age `τ` and
response `h(R,A)` in the per-adult birth rate. The formulas allow arbitrary real parameters;
the interpretation as a delay requires `τ ≥ 0` and as a carrying capacity `K > 0`. -/
structure Model where
  r : ℝ
  K : ℝ
  μ₁ : ℝ
  μ₂ : ℝ
  b₂ : ℝ
  τ : ℝ
  h : ℝ → ℝ → ℝ

variable (p : Model)

/-- Right-hand side at physical time `t`, with current state `x = (R,J,A)` and state `d ()`
one maturation age earlier. The prey loss is the functional response `g(t,x)` times `δ(J,A)`.
The juvenile class gains newborns at rate `b₂ h(R,A) A` and transfers the surviving delayed
births to the adult class. Each predator class also loses individuals at its own mortality
rate. The logistic term uses the convention `R / 0 = 0`. -/
def Model.field (g : ℝ → ℝ × ℝ × ℝ → ℝ) (δ : ℝ → ℝ → ℝ) (t : ℝ)
    (x : ℝ × ℝ × ℝ) (d : Unit → ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let births := fun z : ℝ × ℝ × ℝ => p.b₂ * p.h z.1 z.2.2 * z.2.2
  let maturation := births (d ()) * Real.exp (-(p.μ₁ * p.τ))
  (p.r * (1 - x.1 / p.K) * x.1 - g t x * δ x.2.1 x.2.2,
    -p.μ₁ * x.2.1 + births x - maturation, maturation - p.μ₂ * x.2.2)

/-- With `τ ≥ 0`, the trajectory `x` agrees with history `φ` on `[0,τ]`, is continuous
from time zero onwards and satisfies the delay equations with right derivatives at `t ≥ τ`.
Both paths use physical time; the discrete-delay solution uses time relative to `τ`. -/
def Model.IsSolution (g : ℝ → ℝ × ℝ × ℝ → ℝ) (δ : ℝ → ℝ → ℝ)
    (φ x : ℝ → ℝ × ℝ × ℝ) : Prop :=
  0 ≤ p.τ ∧ IsDelaySolution (fun s => p.field g δ (s + p.τ)) (fun _ => p.τ) p.τ
    (fun s => φ (s + p.τ)) (fun s => x (s + p.τ))

/-- At any current and delayed states, the two predator components sum to current births
minus juvenile and adult deaths, independently of the delayed state. -/
theorem Model.predator_balance (g : ℝ → ℝ × ℝ × ℝ → ℝ) (δ : ℝ → ℝ → ℝ) (t : ℝ)
    (x : ℝ × ℝ × ℝ) (d : Unit → ℝ × ℝ × ℝ) :
    (p.field g δ t x d).2.1 + (p.field g δ t x d).2.2 =
      p.b₂ * p.h x.1 x.2.2 * x.2.2 - p.μ₁ * x.2.1 - p.μ₂ * x.2.2 := by
  dsimp only [field]
  ring

/-- Real data for the reduced characteristic equation at a fixed delay: the maturation
age `τ`, juvenile and adult mortalities `μ₁, μ₂`, and coefficients `β, γ, ε`. -/
structure CharacteristicData where
  τ : ℝ
  μ₁ : ℝ
  μ₂ : ℝ
  β : ℝ
  γ : ℝ
  ε : ℝ

/-- Coefficients for prey loss `g(R,A) δ(A)` at prey and adult levels `R,A`, which may
depend on the delay. At coexistence these are the equilibrium levels. The three coefficients
are the negative prey growth derivative in `R`, the birth flux derivative in `A`, and the
product of the birth flux derivative in `R` with the prey loss derivative in `A`, respectively.
The formulas use `deriv` for each partial (zero when the slice is not differentiable) and
`x / 0 = 0`; their derivative interpretation assumes differentiability and `K > 0`. -/
def Model.adultCoefficients (g : ℝ → ℝ → ℝ) (δ : ℝ → ℝ) (R A : ℝ) : CharacteristicData where
  τ := p.τ
  μ₁ := p.μ₁
  μ₂ := p.μ₂
  β := 2 * p.r / p.K * R + deriv (fun x => g x A) R * δ A - p.r
  γ := p.b₂ * p.h R A + p.b₂ * deriv (p.h R) A * A
  ε := p.b₂ * deriv (fun x => p.h x A) R * A *
    (deriv (g R) A * δ A + g R A * deriv δ A)

namespace CharacteristicData

variable (c : CharacteristicData)

/-- The undelayed polynomial `P(z) = z² + (β + μ₂)z + μ₂β` for complex `z`. -/
def P (z : ℂ) : ℂ := z ^ 2 + (c.β + c.μ₂) * z + c.μ₂ * c.β

/-- The polynomial `Q(z) = -exp(-μ₁τ)(γz + γβ - ε)` multiplying the delay exponential. -/
def Q (z : ℂ) : ℂ := -Real.exp (-(c.μ₁ * c.τ)) * (c.γ * z + c.γ * c.β - c.ε)

/-- The reduced characteristic function `P(z) + Q(z) exp(-zτ)` for complex `z`. -/
def characteristic (z : ℂ) : ℂ := c.P z + c.Q z * Complex.exp (-z * c.τ)

/-- The coefficient `β² + μ₂² - exp(-2μ₁τ)γ²` of the squared frequency. -/
def M : ℝ := c.β ^ 2 + c.μ₂ ^ 2 - Real.exp (-2 * c.μ₁ * c.τ) * c.γ ^ 2

/-- The negative constant term `exp(-2μ₁τ)(γβ - ε)² - μ₂²β²` of the frequency quartic. -/
def N : ℝ := Real.exp (-2 * c.μ₁ * c.τ) * (c.γ * c.β - c.ε) ^ 2 - c.μ₂ ^ 2 * c.β ^ 2

/-- For every real frequency `y`, the difference of squared moduli of the two polynomials
at `iy` is `y⁴ + M y² - N`. -/
theorem normSq_sub_normSq (y : ℝ) :
    Complex.normSq (c.P (Complex.I * y)) - Complex.normSq (c.Q (Complex.I * y)) =
      y ^ 4 + c.M * y ^ 2 - c.N := by
  have h : Real.exp (-2 * c.μ₁ * c.τ) = Real.exp (-(c.μ₁ * c.τ)) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [M, N, h]
  simp only [P, Q, Complex.normSq_apply, pow_two, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The reduced characteristic equation has a zero root exactly when
`β(γ - μ₂ exp(μ₁τ)) = ε`. -/
theorem characteristic_zero_iff :
    c.characteristic 0 = 0 ↔ c.β * (c.γ - c.μ₂ * Real.exp (c.μ₁ * c.τ)) = c.ε := by
  have h : c.characteristic 0 =
      ((c.μ₂ * c.β - Real.exp (-(c.μ₁ * c.τ)) * (c.γ * c.β - c.ε) : ℝ) : ℂ) := by
    simp [characteristic, P, Q, sub_eq_add_neg]
  rw [h, Complex.ofReal_eq_zero, Real.exp_neg, sub_eq_zero, ← div_eq_inv_mul,
    eq_div_iff (Real.exp_pos _).ne']
  constructor <;> intro he <;> linarith

/-- Every imaginary root `iy` of the reduced characteristic equation, including zero,
satisfies `y⁴ + M y² - N = 0`. -/
theorem quartic_eq_zero {y : ℝ} (h : c.characteristic (Complex.I * y) = 0) :
    y ^ 4 + c.M * y ^ 2 - c.N = 0 := by
  rw [← c.normSq_sub_normSq, sub_eq_zero, ← Complex.sq_norm, ← Complex.sq_norm]
  rw [characteristic, add_eq_zero_iff_eq_neg] at h
  rw [h, norm_neg, norm_mul, Complex.norm_exp]
  simp

/-- If `β(γ - μ₂ exp(μ₁τ)) ≠ ε`, an imaginary root of the reduced equation requires
`M ≥ 0` and `N > 0`, or `M < 0` and `N ≥ -M²/4`. -/
theorem necessary_conditions {y : ℝ} (h : c.characteristic (Complex.I * y) = 0)
    (hne : c.β * (c.γ - c.μ₂ * Real.exp (c.μ₁ * c.τ)) ≠ c.ε) :
    (0 ≤ c.M ∧ 0 < c.N) ∨ (c.M < 0 ∧ -(c.M ^ 2) / 4 ≤ c.N) := by
  have hy : y ≠ 0 := by
    rintro rfl
    exact hne (c.characteristic_zero_iff.mp (by simpa using h))
  have hq := c.quartic_eq_zero h
  rcases le_or_gt 0 c.M with hm | hm
  · left
    exact ⟨hm, by linarith [pow_pos (sq_pos_of_ne_zero hy) 2, mul_nonneg hm (sq_nonneg y)]⟩
  · right
    exact ⟨hm, by linarith [sq_nonneg (2 * y ^ 2 + c.M)]⟩

end CharacteristicData

end JuvenileAdultDelay
