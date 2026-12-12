/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.Extr
public import MathlibExt.Analysis.Optimization.BoundedQuadratic
import Mathlib.Tactic.Ring

/-!
# Pointwise HJB feedback for stochastic harvesting

In the stock model with drift `f x * x - q * e * x` and diffusion coefficient `σ * x`,
the stock derivative of a candidate value enters the marginal return to effort. The noise
contributes a second derivative term to the HJB equation but does not enter the projection
that maximizes its right-hand side. These are pointwise results, not a verification theorem
identifying the candidate with the stochastic control value.
-/

@[expose] public section

namespace StochasticHarvesting

open Set

/-- Given a real candidate `V(t,x)`, per-capita growth `f(x)`, price `p`, catchability `q`,
costs `c₁,c₂`, volatility `σ`, discount `δ`, time `t`, stock `x` and effort `e`, the
HJB expression is the profit `pqex - c₁e - c₂e²` minus `δV`, plus the generator
`(f(x)x - qex)Vₓ + σ²x²Vₓₓ/2`. The expression uses Lean's total spatial derivative,
which is zero where the corresponding derivative does not exist.

Sources: The ATLAS page “HJB feedback harvesting effort under multiplicative environmental noise”
cites Pramanik and Johora, §2.4,
(7), <https://doi.org/10.3390/joi1010004>. -/
noncomputable def hjbIntegrand (V : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (p q c₁ c₂ σ δ t x e : ℝ) : ℝ :=
  p * q * e * x - c₁ * e - c₂ * e ^ 2 - δ * V t x +
    deriv (V t) x * (f x * x - q * e * x) + σ ^ 2 * x ^ 2 / 2 * deriv (deriv (V t)) x

/-- Given a candidate `V(t,x)`, real price `p`, catchability `q`, effort costs `c₁,c₂` and
`0 ≤ u`, the feedback effort at `(t,x)` is the projection onto `[0,u]` of
`(pqx - c₁ - qx Vₓ(t,x))/(2c₂)`. It is an admissible pointwise effort by construction;
`Vₓ` is the total spatial derivative and division by zero is totalized to zero. The
maximization result requires `c₂ > 0`.

Sources: The ATLAS page “HJB feedback harvesting effort under multiplicative environmental noise”
cites Pramanik and Johora, §2.4,
(9), <https://doi.org/10.3390/joi1010004>. -/
noncomputable def feedbackEffort (V : ℝ → ℝ → ℝ) (p q c₁ c₂ : ℝ) {u : ℝ} (hu : 0 ≤ u)
    (t x : ℝ) : Icc 0 u :=
  projIcc 0 u hu ((p * q * x - c₁ - q * x * deriv (V t) x) / (2 * c₂))

/-- Given any real candidate `V(t,x)`, price `p`, catchability `q`, linear cost `c₁`,
quadratic cost `c₂ > 0` and cap `u ≥ 0`, put `a = pqx - c₁ - qx Vₓ(t,x)` using the total
stock derivative. Effort is zero for `a ≤ 0`, equals `a/(2c₂)` for `0 < a < 2c₂u`, and is
`u` otherwise. In particular the upper threshold itself gives saturated effort.

Sources: The ATLAS page “HJB feedback harvesting effort under multiplicative environmental noise”
cites Pramanik and Johora, §2.4,
(9), <https://doi.org/10.3390/joi1010004>. -/
theorem feedbackEffort_eq_cases (V : ℝ → ℝ → ℝ) (p q c₁ t x : ℝ) {c₂ u : ℝ}
    (hc : 0 < c₂) (hu : 0 ≤ u) :
    let a := p * q * x - c₁ - q * x * deriv (V t) x
    (feedbackEffort V p q c₁ c₂ hu t x : ℝ) =
      if a ≤ 0 then 0 else if a < 2 * c₂ * u then a / (2 * c₂) else u := by
  dsimp only [feedbackEffort]
  set a := p * q * x - c₁ - q * x * deriv (V t) x
  have hc' : 0 < 2 * c₂ := mul_pos zero_lt_two hc
  split_ifs with h0 h1
  · exact congrArg Subtype.val (projIcc_of_le_left hu (div_nonpos_of_nonpos_of_nonneg h0 hc'.le))
  · exact congrArg Subtype.val (projIcc_of_mem hu
      ⟨div_nonneg (le_of_lt (lt_of_not_ge h0)) hc'.le,
        (div_le_iff₀ hc').2 (by simpa [mul_comm] using h1.le)⟩)
  · exact congrArg Subtype.val (projIcc_of_right_le hu
      ((le_div_iff₀ hc').2 (by simpa [mul_comm] using le_of_not_gt h1)))

private theorem split_integrand (V : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (p q c₁ c₂ σ δ t x e : ℝ) :
    hjbIntegrand V f p q c₁ c₂ σ δ t x e =
      (f x * x * deriv (V t) x + σ ^ 2 * x ^ 2 / 2 * deriv (deriv (V t)) x - δ * V t x) +
      ((p * q * x - c₁ - q * x * deriv (V t) x) * e - c₂ * e ^ 2) := by
  unfold hjbIntegrand
  ring

/-- For any real candidate `V(t,x)`, growth function `f`, price `p`, catchability `q`,
linear cost `c₁`, volatility `σ` and discount `δ`, suppose `c₂ > 0`, `u ≥ 0` and
`e ∈ [0,u]`. At time `t` and stock `x`, effort `e` maximizes the HJB integrand on `[0,u]`
if and only if it equals the feedback effort: the projection of `(pqx - c₁ - qxVₓ)/(2c₂)`.
This pointwise algebraic characterization uses the total spatial derivative, and needs no
sign assumptions on the coefficients other than `c₂` and the cap.

Sources: The ATLAS page “HJB feedback harvesting effort under multiplicative environmental noise”
cites Pramanik and Johora, §2.4,
(7)–(9), <https://doi.org/10.3390/joi1010004>. -/
theorem isMaxOn_iff_eq_feedback (V : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (p q c₁ σ δ t x : ℝ)
    {c₂ u e : ℝ} (hc : 0 < c₂) (hu : 0 ≤ u) (he : e ∈ Icc 0 u) :
    IsMaxOn (hjbIntegrand V f p q c₁ c₂ σ δ t x) (Icc 0 u) e ↔
      e = (feedbackEffort V p q c₁ c₂ hu t x : ℝ) := by
  let k := feedbackEffort V p q c₁ c₂ hu t x
  have hstrict (z : ℝ) (hz : z ∈ Icc 0 u) (hne : z ≠ (k : ℝ)) :
      hjbIntegrand V f p q c₁ c₂ σ δ t x z < hjbIntegrand V f p q c₁ c₂ σ δ t x k := by
    rw [split_integrand, split_integrand]
    exact add_lt_add_of_le_of_lt le_rfl (ConcaveQuadratic.lt_at_projIcc hc hu hz hne)
  constructor
  · intro h
    by_contra hne
    exact (hstrict e he hne).not_ge (isMaxOn_iff.mp h k k.property)
  · rintro rfl
    apply isMaxOn_iff.mpr
    intro z hz
    by_cases h : z = (k : ℝ)
    · exact h ▸ le_rfl
    · exact (hstrict z hz h).le

/-- At real time `t` and stock `x`, let `V` have time derivative `vt`, stock derivative `vx`
and second stock derivative `vxx`. For real growth `f`, price `p`, catchability `q`, linear
cost `c₁`, volatility `σ`, discount `δ`, quadratic cost `c₂ > 0` and effort cap `u ≥ 0`,
the unreduced HJB equation (the greatest right-hand side over `0 ≤ e ≤ u` is `-Vₜ`)
is equivalent to `-vt = f(x)x vx + σ²x² vxx/2 - δV + h(pqx - c₁ - qx vx)`. Here `h(a)`
is zero if `a ≤ 0`, is `a²/(4c₂)` if `0 < a < 2c₂u`, and is `au - c₂u²` otherwise.
This is a pointwise equivalence, not an existence claim for a solution of either PDE.

Sources: The ATLAS page “HJB feedback harvesting effort under multiplicative environmental noise”
cites Pramanik and Johora, §2.4,
(7) and (10), <https://doi.org/10.3390/joi1010004>. -/
theorem hjb_iff_reduced {V : ℝ → ℝ → ℝ} (f : ℝ → ℝ) (p q c₁ σ δ : ℝ)
    {c₂ u t x vt vx vxx : ℝ} (hc : 0 < c₂) (hu : 0 ≤ u)
    (ht : HasDerivAt (fun s ↦ V s x) vt t) (hx : HasDerivAt (V t) vx x)
    (hxx : HasDerivAt (deriv (V t)) vxx x) :
    IsGreatest (hjbIntegrand V f p q c₁ c₂ σ δ t x '' Icc 0 u) (-deriv (fun s ↦ V s x) t) ↔
      -vt = f x * x * vx + σ ^ 2 * x ^ 2 / 2 * vxx - δ * V t x +
        ConcaveQuadratic.boundedValue (p * q * x - c₁ - q * x * vx) c₂ u := by
  let a := p * q * x - c₁ - q * x * vx
  let b := f x * x * vx + σ ^ 2 * x ^ 2 / 2 * vxx - δ * V t x
  have hsplit (e : ℝ) : hjbIntegrand V f p q c₁ c₂ σ δ t x e = b + (a * e - c₂ * e ^ 2) := by
    rw [split_integrand, hxx.deriv, hx.deriv]
  obtain ⟨⟨k, hk, hval⟩, hbound⟩ := ConcaveQuadratic.isGreatest_image (a := a) hc hu
  have hgreat : IsGreatest (hjbIntegrand V f p q c₁ c₂ σ δ t x '' Icc 0 u)
      (b + ConcaveQuadratic.boundedValue a c₂ u) := by
    refine ⟨⟨k, hk, (hsplit k).trans (congrArg (b + ·) hval)⟩, ?_⟩
    rintro _ ⟨e, he, rfl⟩
    rw [hsplit]
    exact add_le_add le_rfl (hbound ⟨e, he, rfl⟩)
  rw [ht.deriv]
  exact ⟨fun h ↦ h.unique hgreat, fun h ↦ h ▸ hgreat⟩

end StochasticHarvesting
