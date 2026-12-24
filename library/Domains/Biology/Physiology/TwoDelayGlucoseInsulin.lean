/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Two-delay glucose–insulin model

The solution predicate of the two-delay glucose–insulin model of Li and Kuang: constant
histories, the prescribed initial values, and the two delay differential equations for
nonnegative time.
-/

@[expose] public section

namespace WantedExt.Biology.TwoDelayGlucoseInsulinWanted

open Filter Topology Set

/-- A response function `f` is regular when it is continuous on `[0, ∞)` and continuously
differentiable on `(0, ∞)`. -/
def IsResponseRegular (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ici 0) ∧ ContDiffOn ℝ 1 f (Ioi 0)

/-- The two-delay glucose–insulin model with constant histories and general response functions.
For admissible parameters and response functions, the requested predicate holds exactly when
`G` and `I` have the specified initial values and histories and satisfy
`G' = G_in - f₂(G) - f₃(G) * f₄(I) + f₅(I(t - τ₂))` and
`I' = f₁(G(t - τ₁)) - d_i * I` for nonnegative time. Derivatives at zero are taken within
`[0, ∞)`, allowing the constant negative-time histories. Positive infusion is a page restriction.
All response conditions, including strict derivative bounds and saturation limits, are hypotheses.
This requests a model predicate, without asserting existence of a solution.

Source: J. Li and Y. Kuang, "Analysis of a Model of the Glucose–Insulin Regulatory System with
Two Delays", SIAM Journal on Applied Mathematics 67(3) (2007), 757–776, Section 2, model (2.1),
initial conditions and conditions (i)–(iv), https://doi.org/10.1137/050634001.
The model was proposed in J. Li, Y. Kuang and C. C. Mason, "Modeling the glucose–insulin regulatory
system and ultradian insulin secretory oscillations with two explicit time delays", Journal of
Theoretical Biology 242(3) (2006), 722–735, https://doi.org/10.1016/j.jtbi.2006.04.002. -/
@[nolint unusedArguments]
public def twoDelayGlucoseInsulinModel
    (f₁ f₂ f₃ f₄ f₅ : ℝ → ℝ)
    (G_in d_i τ₁ τ₂ G₀ I₀ : ℝ)
    (m₁ M₁ M₁' M₂ M₂' k₃ m₄ M₄ M₄' M₅ M₅' : ℝ)
    (hG_in : 0 < G_in) (hd_i : 0 < d_i)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hG₀ : 0 < G₀) (hI₀ : 0 < I₀)
    (hregular₁ : IsResponseRegular f₁) (hregular₂ : IsResponseRegular f₂)
    (hregular₃ : IsResponseRegular f₃) (hregular₄ : IsResponseRegular f₄)
    (hregular₅ : IsResponseRegular f₅)
    (hf₁_pos : ∀ x : ℝ, 0 < x → 0 < f₁ x)
    (hf₁_deriv_pos : ∀ x : ℝ, 0 < x → 0 < deriv f₁ x)
    (hf₁_limit : Tendsto f₁ atTop (𝓝 M₁))
    (hM₁' : 0 < M₁')
    (hf₁_deriv_bound : ∀ x : ℝ, 0 < x → |deriv f₁ x| ≤ M₁')
    (hf₁_zero : f₁ 0 = m₁) (hm₁ : 0 < m₁)
    (hf₂_zero : f₂ 0 = 0)
    (hf₂_pos : ∀ x : ℝ, 0 < x → 0 < f₂ x)
    (hf₂_deriv_pos : ∀ x : ℝ, 0 < x → 0 < deriv f₂ x)
    (hf₂_limit : Tendsto f₂ atTop (𝓝 M₂))
    (hf₂_deriv_bound : ∀ x : ℝ, 0 < x → deriv f₂ x < M₂')
    (hf₃_zero : f₃ 0 = 0)
    (hf₃_deriv_pos : ∀ x : ℝ, 0 < x → 0 < deriv f₃ x)
    (hf₃_pos : ∀ x : ℝ, 0 < x → 0 < f₃ x)
    (hk₃ : 0 < k₃)
    (hf₃_growth : ∀ x : ℝ, 0 < x → f₃ x ≤ k₃ * x)
    (hf₄_zero : f₄ 0 = m₄) (hm₄ : 0 < m₄)
    (hf₄_pos : ∀ x : ℝ, 0 < x → 0 < f₄ x)
    (hf₄_deriv_pos : ∀ x : ℝ, 0 < x → 0 < deriv f₄ x)
    (hf₄_limit : Tendsto f₄ atTop (𝓝 M₄)) (hM₄ : 0 < M₄)
    (hM₄' : 0 < M₄')
    (hf₄_deriv_bound : ∀ x : ℝ, 0 < x → deriv f₄ x < M₄')
    (hf₅_zero_pos : 0 < f₅ 0)
    (hf₅_pos : ∀ x : ℝ, 0 < x → 0 < f₅ x)
    (hf₅_deriv_neg : ∀ x : ℝ, 0 < x → deriv f₅ x < 0)
    (hf₅_limit : Tendsto f₅ atTop (𝓝 0))
    (hM₅ : 0 < M₅) (hM₅' : 0 < M₅')
    (hf₅_bound : ∀ x : ℝ, 0 < x → f₅ x ≤ M₅)
    (hf₅_deriv_bound : ∀ x : ℝ, 0 < x → |deriv f₅ x| ≤ M₅') :
    { IsSolution : (ℝ → ℝ) → (ℝ → ℝ) → Prop //
      ∀ G I : ℝ → ℝ, IsSolution G I ↔
        G 0 = G₀ ∧ I 0 = I₀ ∧
        (∀ t : ℝ, t ∈ Icc (-τ₁) 0 → G t = G₀) ∧
        (∀ t : ℝ, t ∈ Icc (-τ₂) 0 → I t = I₀) ∧
        (∀ t : ℝ, 0 ≤ t →
          HasDerivWithinAt G
            (G_in - f₂ (G t) - f₃ (G t) * f₄ (I t) + f₅ (I (t - τ₂))) (Ici 0) t ∧
          HasDerivWithinAt I (f₁ (G (t - τ₁)) - d_i * I t) (Ici 0) t) } :=
  ⟨fun G I =>
      G 0 = G₀ ∧ I 0 = I₀ ∧
        (∀ t : ℝ, t ∈ Icc (-τ₁) 0 → G t = G₀) ∧
        (∀ t : ℝ, t ∈ Icc (-τ₂) 0 → I t = I₀) ∧
        (∀ t : ℝ, 0 ≤ t →
          HasDerivWithinAt G
            (G_in - f₂ (G t) - f₃ (G t) * f₄ (I t) + f₅ (I (t - τ₂))) (Ici 0) t ∧
          HasDerivWithinAt I (f₁ (G (t - τ₁)) - d_i * I t) (Ici 0) t),
    fun _ _ => Iff.rfl⟩

end WantedExt.Biology.TwoDelayGlucoseInsulinWanted
