/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Physiology.TwoDelayGlucoseInsulin
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Unique positive steady state of the two-delay glucose–insulin model

In the two-delay glucose–insulin model of Li and Kuang
(`WantedExt.Biology.TwoDelayGlucoseInsulinWanted.twoDelayGlucoseInsulinModel`), a steady state
`(G, I)` is a pair at which both right-hand sides vanish for constant histories
(`IsSteadyState`); by `isSolution_const_iff_isSteadyState` these are exactly the pairs whose
constant functions solve the model with initial values `G₀ = G` and `I₀ = I`. With

`H(x) = G_in - f₂(x) - f₃(x) f₄(f₁(x) / d_i) + f₅(f₁(x) / d_i)` (`steadyStateFunction`),

the theorem `existsUnique_positive_steadyState` states that if the monotone limit of `f₃` in
`[0, +∞]` exceeds `(G_in - M₂ + M₅) / m₄`, the model has exactly one steady state with positive
glucose and insulin; its glucose value `G*` is the unique root of `H` in `[0, ∞)` and its insulin
value is `I* = f₁(G*) / d_i`. Along the way `H` is strictly decreasing on `[0, ∞)`
(`strictAntiOn_steadyStateFunction`).

The theorems assume a subset of the model's standing hypotheses: the ones the argument uses.

## Main definitions

* `steadyStateFunction`: the function `H`.
* `IsSteadyState`: both right-hand sides of the model vanish at constant histories `(G, I)`.

## Main results

* `isSolution_const_iff_isSteadyState`: steady states are the constant solutions of the model.
* `strictAntiOn_steadyStateFunction`: `H` is strictly decreasing on `[0, ∞)`.
* `existsUnique_positive_steadyState`: the unique positive steady state.

## Proof

A positive steady state has `I = f₁(G) / d_i`, and then the glucose equation reads `H(G) = 0`.
The derivative of `H` at `x > 0` is a sum of negative terms, since `f₂', f₃', f₄', f₁' > 0`,
`f₅' < 0` and `f₃, f₄ > 0` there, so `H` is strictly decreasing on `[0, ∞)`. `H(0) = G_in +
f₅(f₁(0) / d_i) > 0`, and for large `x`, `H(x) ≤ G_in - f₂(x) - m₄ f₃(x) + M₅` is negative by the
limit condition, since `f₄ ≥ m₄` on `[0, ∞)`. The intermediate value theorem gives a root, strict
decrease makes it unique, and it is positive because `H(0) > 0`.

## References

* J. Li and Y. Kuang, *Analysis of a Model of the Glucose–Insulin Regulatory System with Two
  Delays*, SIAM Journal on Applied Mathematics 67(3) (2007), 757–776, Section 3,
  Proposition 3.2(i), and Appendix A (not read; unverified).
-/

namespace Domains.Biology.Physiology.TwoDelayGlucoseInsulinSteadyState

open Filter Topology Set
open WantedExt.Biology.TwoDelayGlucoseInsulinWanted

@[expose] public section

/-- **The steady-state function of the two-delay glucose–insulin model.**
`H(x) = G_in - f₂(x) - f₃(x) f₄(f₁(x) / d_i) + f₅(f₁(x) / d_i)`, the glucose right-hand side at the
insulin level `f₁(x) / d_i` that makes the insulin right-hand side vanish.

Source: J. Li and Y. Kuang, *Analysis of a Model of the Glucose–Insulin Regulatory System with Two
Delays*, SIAM Journal on Applied Mathematics 67(3) (2007), 757–776 (Appendix A, proof of
Proposition 3.2(i)) (not read; unverified). -/
noncomputable def steadyStateFunction (f₁ f₂ f₃ f₄ f₅ : ℝ → ℝ) (G_in d_i x : ℝ) : ℝ :=
  G_in - f₂ x - f₃ x * f₄ (f₁ x / d_i) + f₅ (f₁ x / d_i)

/-- **Steady states of the two-delay glucose–insulin model.** A pair `(G, I)` is a steady state
when both right-hand sides of the model vanish at the constant histories `G` and `I`:
`G_in - f₂(G) - f₃(G) f₄(I) + f₅(I) = 0` and `f₁(G) - d_i I = 0`.

Source: J. Li and Y. Kuang, *Analysis of a Model of the Glucose–Insulin Regulatory System with Two
Delays*, SIAM Journal on Applied Mathematics 67(3) (2007), 757–776 (Section 3, Proposition 3.2)
(not read; unverified). -/
def IsSteadyState (f₁ f₂ f₃ f₄ f₅ : ℝ → ℝ) (G_in d_i G I : ℝ) : Prop :=
  G_in - f₂ G - f₃ G * f₄ I + f₅ I = 0 ∧ f₁ G - d_i * I = 0

end

variable {f₁ f₂ f₃ f₄ f₅ : ℝ → ℝ} {G_in d_i : ℝ}

/-- A constant function has derivative `v` within `[0, ∞)` at `0` only for `v = 0`. -/
private theorem eq_zero_of_hasDerivWithinAt_const {c v : ℝ}
    (h : HasDerivWithinAt (fun _ : ℝ ↦ c) v (Ici 0) 0) : v = 0 :=
  (uniqueDiffOn_Ici 0 0 self_mem_Ici).eq_deriv _ h (hasDerivWithinAt_const 0 _ c)

/-- **Steady states are the constant solutions of the model.** Under the model's standing
hypotheses, with positive initial values `G₀ = G` and `I₀ = I`, the constant functions `G` and `I`
solve the two-delay glucose–insulin model (main's
`WantedExt.Biology.TwoDelayGlucoseInsulinWanted.twoDelayGlucoseInsulinModel`) if and only if
`(G, I)` is a steady state.

Source: J. Li and Y. Kuang, *Analysis of a Model of the Glucose–Insulin Regulatory System with Two
Delays*, SIAM Journal on Applied Mathematics 67(3) (2007), 757–776 (Section 2, model (2.1), and
Section 3) (not read; unverified). -/
public theorem isSolution_const_iff_isSteadyState
    (G_in d_i τ₁ τ₂ G I : ℝ)
    (m₁ M₁ M₁' M₂ M₂' k₃ m₄ M₄ M₄' M₅ M₅' : ℝ)
    (hG_in : 0 < G_in) (hd_i : 0 < d_i)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hG : 0 < G) (hI : 0 < I)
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
    (twoDelayGlucoseInsulinModel f₁ f₂ f₃ f₄ f₅ G_in d_i τ₁ τ₂ G I
      m₁ M₁ M₁' M₂ M₂' k₃ m₄ M₄ M₄' M₅ M₅' hG_in hd_i hτ₁ hτ₂ hG hI
      hregular₁ hregular₂ hregular₃ hregular₄ hregular₅
      hf₁_pos hf₁_deriv_pos hf₁_limit hM₁' hf₁_deriv_bound hf₁_zero hm₁
      hf₂_zero hf₂_pos hf₂_deriv_pos hf₂_limit hf₂_deriv_bound
      hf₃_zero hf₃_deriv_pos hf₃_pos hk₃ hf₃_growth
      hf₄_zero hm₄ hf₄_pos hf₄_deriv_pos hf₄_limit hM₄ hM₄' hf₄_deriv_bound
      hf₅_zero_pos hf₅_pos hf₅_deriv_neg hf₅_limit hM₅ hM₅' hf₅_bound
      hf₅_deriv_bound).1 (fun _ ↦ G) (fun _ ↦ I) ↔
      IsSteadyState f₁ f₂ f₃ f₄ f₅ G_in d_i G I := by
  rw [(twoDelayGlucoseInsulinModel f₁ f₂ f₃ f₄ f₅ G_in d_i τ₁ τ₂ G I
      m₁ M₁ M₁' M₂ M₂' k₃ m₄ M₄ M₄' M₅ M₅' hG_in hd_i hτ₁ hτ₂ hG hI
      hregular₁ hregular₂ hregular₃ hregular₄ hregular₅
      hf₁_pos hf₁_deriv_pos hf₁_limit hM₁' hf₁_deriv_bound hf₁_zero hm₁
      hf₂_zero hf₂_pos hf₂_deriv_pos hf₂_limit hf₂_deriv_bound
      hf₃_zero hf₃_deriv_pos hf₃_pos hk₃ hf₃_growth
      hf₄_zero hm₄ hf₄_pos hf₄_deriv_pos hf₄_limit hM₄ hM₄' hf₄_deriv_bound
      hf₅_zero_pos hf₅_pos hf₅_deriv_neg hf₅_limit hM₅ hM₅' hf₅_bound
      hf₅_deriv_bound).2]
  constructor
  · rintro ⟨-, -, -, -, h⟩
    obtain ⟨h₁, h₂⟩ := h 0 le_rfl
    exact ⟨eq_zero_of_hasDerivWithinAt_const h₁, eq_zero_of_hasDerivWithinAt_const h₂⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun t _ ↦ ⟨?_, ?_⟩⟩
    · rw [h₁]
      exact hasDerivWithinAt_const t _ G
    · rw [h₂]
      exact hasDerivWithinAt_const t _ I

/-- The insulin level `f₁(x) / d_i` is positive for `x ≥ 0`. -/
private theorem insulin_pos (hd_i : 0 < d_i) (hf₁_pos : ∀ x : ℝ, 0 < x → 0 < f₁ x)
    (hf₁_zero_pos : 0 < f₁ 0) {x : ℝ} (hx : 0 ≤ x) : 0 < f₁ x / d_i := by
  rcases hx.lt_or_eq with hx | rfl
  · exact div_pos (hf₁_pos x hx) hd_i
  · exact div_pos hf₁_zero_pos hd_i

/-- A function that is continuous on `[0, ∞)` with positive derivative on `(0, ∞)` is strictly
increasing on `[0, ∞)`. -/
private theorem strictMonoOn_Ici_of_regular {f : ℝ → ℝ} (hf : IsResponseRegular f)
    (hf' : ∀ x : ℝ, 0 < x → 0 < deriv f x) : StrictMonoOn f (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) hf.1 fun x hx ↦ by
    rw [interior_Ici] at hx
    exact hf' x hx

/-- A regular response function has a derivative at every positive point. -/
private theorem hasDerivAt_of_regular {f : ℝ → ℝ} (hf : IsResponseRegular f) {x : ℝ}
    (hx : 0 < x) : HasDerivAt f (deriv f x) x :=
  ((hf.2.differentiableOn (by simp) x hx).differentiableAt (Ioi_mem_nhds hx)).hasDerivAt

/-- **The steady-state function is strictly decreasing on `[0, ∞)`.** This assumes, from the
model's standing hypotheses, `d_i > 0`, the regularity of `f₁, …, f₅`, `f₁(0) > 0`, and for
`x > 0`: `f₁(x) > 0`, `f₁'(x) > 0`, `f₂'(x) > 0`, `f₃(x) > 0`, `f₃'(x) > 0`, `f₄(x) > 0`,
`f₄'(x) > 0` and `f₅'(x) < 0`.

Source: J. Li and Y. Kuang, *Analysis of a Model of the Glucose–Insulin Regulatory System with Two
Delays*, SIAM Journal on Applied Mathematics 67(3) (2007), 757–776 (Appendix A, proof of
Proposition 3.2(i)) (not read; unverified). -/
public theorem strictAntiOn_steadyStateFunction (hd_i : 0 < d_i)
    (hregular₁ : IsResponseRegular f₁) (hregular₂ : IsResponseRegular f₂)
    (hregular₃ : IsResponseRegular f₃) (hregular₄ : IsResponseRegular f₄)
    (hregular₅ : IsResponseRegular f₅)
    (hf₁_pos : ∀ x : ℝ, 0 < x → 0 < f₁ x)
    (hf₁_deriv_pos : ∀ x : ℝ, 0 < x → 0 < deriv f₁ x) (hf₁_zero_pos : 0 < f₁ 0)
    (hf₂_deriv_pos : ∀ x : ℝ, 0 < x → 0 < deriv f₂ x)
    (hf₃_deriv_pos : ∀ x : ℝ, 0 < x → 0 < deriv f₃ x)
    (hf₃_pos : ∀ x : ℝ, 0 < x → 0 < f₃ x)
    (hf₄_pos : ∀ x : ℝ, 0 < x → 0 < f₄ x)
    (hf₄_deriv_pos : ∀ x : ℝ, 0 < x → 0 < deriv f₄ x)
    (hf₅_deriv_neg : ∀ x : ℝ, 0 < x → deriv f₅ x < 0) :
    StrictAntiOn (steadyStateFunction f₁ f₂ f₃ f₄ f₅ G_in d_i) (Ici 0) := by
  have hg (x : ℝ) (hx : 0 ≤ x) := insulin_pos hd_i hf₁_pos hf₁_zero_pos hx
  have hgc : ContinuousOn (fun x ↦ f₁ x / d_i) (Ici 0) := hregular₁.1.div_const d_i
  have hmaps : MapsTo (fun x ↦ f₁ x / d_i) (Ici 0) (Ici 0) := fun x hx ↦ (hg x hx).le
  have hcont : ContinuousOn (steadyStateFunction f₁ f₂ f₃ f₄ f₅ G_in d_i) (Ici 0) := by
    unfold steadyStateFunction
    exact ((continuousOn_const.sub hregular₂.1).sub
      (hregular₃.1.mul (hregular₄.1.comp hgc hmaps))).add (hregular₅.1.comp hgc hmaps)
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) hcont fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hx' : 0 < x := hx
  set y := f₁ x / d_i with hy
  have hy0 : 0 < y := hg x hx'.le
  have h₁ := hasDerivAt_of_regular hregular₁ hx'
  have h₂ := hasDerivAt_of_regular hregular₂ hx'
  have h₃ := hasDerivAt_of_regular hregular₃ hx'
  have h₄ := hasDerivAt_of_regular hregular₄ hy0
  have h₅ := hasDerivAt_of_regular hregular₅ hy0
  have hgd : HasDerivAt (fun x ↦ f₁ x / d_i) (deriv f₁ x / d_i) x := h₁.div_const d_i
  have h₄g : HasDerivAt (fun x ↦ f₄ (f₁ x / d_i)) (deriv f₄ y * (deriv f₁ x / d_i)) x :=
    h₄.comp x hgd
  have h₅g : HasDerivAt (fun x ↦ f₅ (f₁ x / d_i)) (deriv f₅ y * (deriv f₁ x / d_i)) x :=
    h₅.comp x hgd
  have hH : HasDerivAt (steadyStateFunction f₁ f₂ f₃ f₄ f₅ G_in d_i)
      (0 - deriv f₂ x - (deriv f₃ x * f₄ y + f₃ x * (deriv f₄ y * (deriv f₁ x / d_i))) +
        deriv f₅ y * (deriv f₁ x / d_i)) x :=
    (((hasDerivAt_const x G_in).sub h₂).sub (h₃.mul h₄g)).add h₅g
  rw [hH.deriv]
  have e₁ : 0 < deriv f₁ x / d_i := div_pos (hf₁_deriv_pos x hx') hd_i
  have t₂ := hf₂_deriv_pos x hx'
  have t₃ : 0 < deriv f₃ x * f₄ y := mul_pos (hf₃_deriv_pos x hx') (hf₄_pos y hy0)
  have t₄ : 0 < f₃ x * (deriv f₄ y * (deriv f₁ x / d_i)) :=
    mul_pos (hf₃_pos x hx') (mul_pos (hf₄_deriv_pos y hy0) e₁)
  have t₅ : deriv f₅ y * (deriv f₁ x / d_i) < 0 := mul_neg_of_neg_of_pos (hf₅_deriv_neg y hy0) e₁
  linarith

/-- **Unique positive steady state of the two-delay glucose–insulin model.** Assume, from the
model's standing hypotheses, `G_in > 0`, `d_i > 0`, the regularity of `f₁, …, f₅` (continuous on
`[0, ∞)`, continuously differentiable on `(0, ∞)`), `f₁(0) = m₁ > 0`, `f₂(0) = 0`,
`f₂(x) → M₂`, `f₃(0) = 0` and `f₄(0) = m₄ > 0`, and for `x > 0`: `f₁(x) > 0`, `f₁'(x) > 0`,
`f₂'(x) > 0`, `f₃(x) > 0`, `f₃'(x) > 0`, `f₄(x) > 0`, `f₄'(x) > 0`, `f₅(x) > 0`, `f₅'(x) < 0`
and `f₅(x) ≤ M₅`. Let `f₃` tend to `L` in `[0, +∞]` (the page's monotone limit, taken in
`EReal`), and suppose `L > (G_in - M₂ + M₅) / m₄`. Then the model has exactly one
steady state `(G*, I*)` with `G* > 0` and `I* > 0`. Every such steady state has `H(G*) = 0`, `G*`
is the only root of `H` in `[0, ∞)`, and `I* = f₁(G*) / d_i`, where `H` is
`steadyStateFunction`.

Source: J. Li and Y. Kuang, *Analysis of a Model of the Glucose–Insulin Regulatory System with Two
Delays*, SIAM Journal on Applied Mathematics 67(3) (2007), 757–776 (Section 3, Proposition 3.2(i),
first part, and Appendix A) (not read; unverified). -/
public theorem existsUnique_positive_steadyState
    {m₁ M₂ m₄ M₅ : ℝ} (hG_in : 0 < G_in) (hd_i : 0 < d_i)
    (hregular₁ : IsResponseRegular f₁) (hregular₂ : IsResponseRegular f₂)
    (hregular₃ : IsResponseRegular f₃) (hregular₄ : IsResponseRegular f₄)
    (hregular₅ : IsResponseRegular f₅)
    (hf₁_pos : ∀ x : ℝ, 0 < x → 0 < f₁ x)
    (hf₁_deriv_pos : ∀ x : ℝ, 0 < x → 0 < deriv f₁ x)
    (hf₁_zero : f₁ 0 = m₁) (hm₁ : 0 < m₁)
    (hf₂_zero : f₂ 0 = 0)
    (hf₂_deriv_pos : ∀ x : ℝ, 0 < x → 0 < deriv f₂ x)
    (hf₂_limit : Tendsto f₂ atTop (𝓝 M₂))
    (hf₃_zero : f₃ 0 = 0)
    (hf₃_deriv_pos : ∀ x : ℝ, 0 < x → 0 < deriv f₃ x)
    (hf₃_pos : ∀ x : ℝ, 0 < x → 0 < f₃ x)
    (hf₄_zero : f₄ 0 = m₄) (hm₄ : 0 < m₄)
    (hf₄_pos : ∀ x : ℝ, 0 < x → 0 < f₄ x)
    (hf₄_deriv_pos : ∀ x : ℝ, 0 < x → 0 < deriv f₄ x)
    (hf₅_pos : ∀ x : ℝ, 0 < x → 0 < f₅ x)
    (hf₅_deriv_neg : ∀ x : ℝ, 0 < x → deriv f₅ x < 0)
    (hf₅_bound : ∀ x : ℝ, 0 < x → f₅ x ≤ M₅)
    {L : EReal} (hL : Tendsto (fun x ↦ (f₃ x : EReal)) atTop (𝓝 L))
    (hcond : (((G_in - M₂ + M₅) / m₄ : ℝ) : EReal) < L) :
    (∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧ IsSteadyState f₁ f₂ f₃ f₄ f₅ G_in d_i p.1 p.2) ∧
      ∀ G I : ℝ, 0 < G → 0 < I → IsSteadyState f₁ f₂ f₃ f₄ f₅ G_in d_i G I →
        steadyStateFunction f₁ f₂ f₃ f₄ f₅ G_in d_i G = 0 ∧
        (∀ x, 0 ≤ x → steadyStateFunction f₁ f₂ f₃ f₄ f₅ G_in d_i x = 0 → x = G) ∧
        I = f₁ G / d_i := by
  set H := steadyStateFunction f₁ f₂ f₃ f₄ f₅ G_in d_i with hHdef
  have hf₁0 : 0 < f₁ 0 := hf₁_zero ▸ hm₁
  have hanti : StrictAntiOn H (Ici 0) :=
    strictAntiOn_steadyStateFunction hd_i hregular₁ hregular₂ hregular₃ hregular₄ hregular₅
      hf₁_pos hf₁_deriv_pos hf₁0 hf₂_deriv_pos hf₃_deriv_pos hf₃_pos hf₄_pos hf₄_deriv_pos
      hf₅_deriv_neg
  have hg (x : ℝ) (hx : 0 ≤ x) := insulin_pos hd_i hf₁_pos hf₁0 hx
  -- positive steady states are the roots of `H` with `I = f₁(G) / d_i`
  have hsteady (G I : ℝ) : IsSteadyState f₁ f₂ f₃ f₄ f₅ G_in d_i G I ↔
      I = f₁ G / d_i ∧ H G = 0 := by
    unfold IsSteadyState
    constructor
    · rintro ⟨h₁, h₂⟩
      have hI : I = f₁ G / d_i := by
        rw [eq_div_iff hd_i.ne']
        linarith
      refine ⟨hI, ?_⟩
      rw [hHdef, steadyStateFunction, ← hI]
      exact h₁
    · rintro ⟨hI, hH⟩
      refine ⟨?_, ?_⟩
      · rw [hHdef, steadyStateFunction, ← hI] at hH
        exact hH
      · rw [hI]
        field_simp
        ring
  -- `H(0) > 0`
  have hH0 : 0 < H 0 := by
    have := hf₅_pos _ (hg 0 le_rfl)
    simp only [hHdef, steadyStateFunction, hf₂_zero, hf₃_zero, zero_mul, sub_zero]
    linarith
  -- `f₄ ≥ m₄` on `[0, ∞)`
  have hf₄_ge (y : ℝ) (hy : 0 ≤ y) : m₄ ≤ f₄ y := by
    rw [← hf₄_zero]
    exact (strictMonoOn_Ici_of_regular hregular₄ hf₄_deriv_pos).monotoneOn self_mem_Ici hy hy
  -- `H` is negative at some `X > 0`
  have hneg : ∃ X, 0 < X ∧ H X < 0 := by
    obtain ⟨c, hc₀, hcL⟩ := EReal.lt_iff_exists_real_btwn.mp hcond
    have hc₀' : (G_in - M₂ + M₅) / m₄ < c := EReal.coe_lt_coe_iff.mp hc₀
    set ε := m₄ * (c - (G_in - M₂ + M₅) / m₄) / 2 with hε
    have hε0 : 0 < ε := by
      have := sub_pos.mpr hc₀'
      positivity
    have e₃ : ∀ᶠ x in atTop, c < f₃ x := by
      filter_upwards [hL.eventually (lt_mem_nhds hcL)] with x hx
      exact EReal.coe_lt_coe_iff.mp hx
    have e₂ : ∀ᶠ x in atTop, M₂ - ε < f₂ x :=
      hf₂_limit.eventually (lt_mem_nhds (by linarith))
    obtain ⟨X, ⟨h₃, h₂⟩, hX⟩ := ((e₃.and e₂).and (eventually_gt_atTop 0)).exists
    refine ⟨X, hX, ?_⟩
    have hy := hg X hX.le
    have hf₄X := hf₄_ge _ hy.le
    have hf₅X := hf₅_bound _ hy
    have hf₃X := hf₃_pos X hX
    have hprod : f₃ X * m₄ ≤ f₃ X * f₄ (f₁ X / d_i) :=
      mul_le_mul_of_nonneg_left hf₄X hf₃X.le
    have hcm : c * m₄ < f₃ X * m₄ := mul_lt_mul_of_pos_right h₃ hm₄
    have hkey : (G_in - M₂ + M₅) / m₄ * m₄ = G_in - M₂ + M₅ := div_mul_cancel₀ _ hm₄.ne'
    simp only [hHdef, steadyStateFunction]
    nlinarith
  -- a root in `[0, X]`
  obtain ⟨X, hX, hHX⟩ := hneg
  have hcontX : ContinuousOn H (Icc 0 X) := by
    have hgc : ContinuousOn (fun x ↦ f₁ x / d_i) (Ici 0) := hregular₁.1.div_const d_i
    have hmaps : MapsTo (fun x ↦ f₁ x / d_i) (Ici 0) (Ici 0) := fun x hx ↦ (hg x hx).le
    have hc : ContinuousOn H (Ici 0) := by
      rw [hHdef]
      unfold steadyStateFunction
      exact ((continuousOn_const.sub hregular₂.1).sub
        (hregular₃.1.mul (hregular₄.1.comp hgc hmaps))).add (hregular₅.1.comp hgc hmaps)
    exact hc.mono Icc_subset_Ici_self
  obtain ⟨Gs, hGs, hHGs⟩ := intermediate_value_Icc' hX.le hcontX ⟨hHX.le, hH0.le⟩
  have hGspos : 0 < Gs := by
    rcases hGs.1.lt_or_eq with h | h
    · exact h
    · rw [← h] at hHGs
      linarith
  have huniq (x : ℝ) (hx : 0 ≤ x) (hHx : H x = 0) : x = Gs :=
    hanti.injOn hx hGs.1 (hHx.trans hHGs.symm)
  refine ⟨⟨(Gs, f₁ Gs / d_i),
    ⟨hGspos, hg Gs hGspos.le, (hsteady _ _).2 ⟨rfl, hHGs⟩⟩, ?_⟩, ?_⟩
  · rintro ⟨G, I⟩ ⟨hG, -, hs⟩
    obtain ⟨hI, hHG⟩ := (hsteady G I).1 hs
    have hGeq := huniq G hG.le hHG
    simp only [Prod.mk.injEq]
    exact ⟨hGeq, by rw [hI, hGeq]⟩
  · intro G I hG _ hs
    obtain ⟨hI, hHG⟩ := (hsteady G I).1 hs
    refine ⟨hHG, fun x hx hHx ↦ ?_, hI⟩
    rw [huniq x hx hHx, huniq G hG.le hHG]

end Domains.Biology.Physiology.TwoDelayGlucoseInsulinSteadyState
