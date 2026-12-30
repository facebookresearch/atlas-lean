/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Change of variables in a contour integral

For `φ` holomorphic on an open set `Ω` containing a path `γ`,
`∫_{φ ∘ γ} f(w) dw = ∫_γ f(φ(z)) φ′(z) dz` (`Complex.curveIntegral_map'_eq_comp_mul_deriv`). No
differentiability of `γ` is assumed. Curves differentiable at every time, and curves differentiable
at almost every time (such as piecewise differentiable curves, which may have corners), are special
cases. Contour integrals are Mathlib's `curveIntegral` of the 1-form
`f z • ContinuousLinearMap.id ℂ ℂ`, as in `MathlibExt/Analysis/Complex/ContourIntegral.lean`, and
`φ ∘ γ` is `Path.map'`.

Mathlib's `curveIntegral` has reversal, concatenation, segments and linearity, but no change of
variables. The proof rewrites both sides as interval integrals and compares the integrands at almost
every time. Where `γ` is differentiable this is the chain rule. Where it is not, `deriv` is `0` by
Mathlib's convention, and `(φ ∘ γ)′` is also `0` except at countably many times: if `φ′(γ t) ≠ 0`,
a local inverse of `φ` would make `γ` differentiable at `t`; if `φ′` vanishes near `γ t`, `φ ∘ γ` is
locally constant; otherwise `γ t` is an isolated zero of `φ′` and `t` is isolated in its fibre
under `γ`, and there are only countably many such points.

Rubric-guided revision of v1 ComplexVariables target 9 (`complex_line_integral_substitution` in
`v1/Atlas/ComplexVariables/code/Lecture8.lean` at commit
`6191bf1ba03d204784385ef5be2472be88035b93`, lines 21–40). The archived statement used its own
`complexLineIntegral` and required the curve to be differentiable at every point; here
`curveIntegral` is used and no differentiability of the curve is required, so the archived
statement is a special case.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped unitInterval

namespace Complex

/-- **Change of variables in a complex line integral.**
Let `φ` be holomorphic on an open set `Ω` and let `γ` be a curve in `Ω`. Then for every
`f : ℂ → ℂ`,
$$\int_{\varphi(\gamma)} f(w)\,dw = \int_\gamma f(\varphi(z))\,\varphi'(z)\,dz.$$
No differentiability of `γ` is assumed; curves differentiable at every time, or at almost every
time (such as piecewise differentiable curves, which may have corners), are special cases. At a
time where `γ` has no derivative, Mathlib's `deriv` is `0`, and both sides use this convention.
The image curve `φ(γ)` is the path `γ.map' _`, and the 1-form `f(w) dw` is
`f w • ContinuousLinearMap.id ℂ ℂ`. A region in the source is a connected open set; the formula
does not use connectedness. A curve integral is read as `0` when the pulled-back integrand is not
integrable, so both sides may be this `0` rather than a convergent classical integral. -/
public theorem curveIntegral_map'_eq_comp_mul_deriv {Ω : Set ℂ} {φ : ℂ → ℂ} {z₀ z₁ : ℂ}
    (f : ℂ → ℂ) (γ : Path z₀ z₁) (hΩ : IsOpen Ω) (hφ : DifferentiableOn ℂ φ Ω)
    (hγΩ : range γ ⊆ Ω) :
    (∫ᶜ w in γ.map' (hφ.continuousOn.mono hγΩ), f w • ContinuousLinearMap.id ℂ ℂ) =
      ∫ᶜ z in γ, (f (φ z) * deriv φ z) • ContinuousLinearMap.id ℂ ℂ := by
  -- A set each of whose points is isolated in it is countable.
  have hiso : ∀ {X : Type} [TopologicalSpace X] [SecondCountableTopology X] {S : Set X},
      (∀ x ∈ S, ∀ᶠ y in 𝓝[≠] x, y ∉ S) → S.Countable := by
    intro X _ _ S h
    have : DiscreteTopology S :=
      discreteTopology_subtype_iff.mpr fun x hx => Filter.inf_principal_eq_bot.mpr (h x hx)
    have : Countable S := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
    exact Set.countable_coe_iff.mp this
  have hgc : Continuous γ.extend := γ.continuous_extend
  have hgΩ : ∀ t, γ.extend t ∈ Ω := fun t => hγΩ (γ.extend_range.subset (mem_range_self t))
  have hφd : ∀ t, DifferentiableAt ℂ φ (γ.extend t) := fun t =>
    hφ.differentiableAt (hΩ.mem_nhds (hgΩ t))
  -- Isolated zeros of `φ'`: a countable set.
  let Z : Set ℂ := {w | deriv φ w = 0 ∧ ∀ᶠ z in 𝓝[≠] w, deriv φ z ≠ 0}
  have hZ : Z.Countable := hiso fun w hw => hw.2.mono fun z hz hzZ => hz hzZ.1
  -- Times isolated in a fibre of `γ`: countable for each fibre.
  let A : ℂ → Set ℝ := fun w => {t | γ.extend t = w ∧ ∀ᶠ s in 𝓝[≠] t, γ.extend s ≠ w}
  have hA : ∀ w, (A w).Countable := fun w => hiso fun t ht =>
    ht.2.mono fun s hs hsA => hs hsA.1
  -- Bad times: `γ` not differentiable, yet `(φ ∘ γ)'` nonzero.
  let B : Set ℝ := {t | ¬ DifferentiableAt ℝ γ.extend t ∧ deriv (φ ∘ γ.extend) t ≠ 0}
  have hB : B ⊆ ⋃ w ∈ Z, A w := by
    rintro t ⟨hnd, hne⟩
    have hd : DifferentiableAt ℝ (φ ∘ γ.extend) t := by
      by_contra h
      exact hne (deriv_zero_of_not_differentiableAt h)
    have han : AnalyticAt ℂ φ (γ.extend t) := hφ.analyticAt (hΩ.mem_nhds (hgΩ t))
    have h0 : deriv φ (γ.extend t) = 0 := by
      -- Otherwise a local inverse of `φ` makes `γ` differentiable at `t`.
      by_contra h0
      have hs : HasStrictDerivAt φ (deriv φ (γ.extend t)) (γ.extend t) := han.hasStrictDerivAt
      have hinv : HasStrictDerivAt (hs.localInverse φ (deriv φ (γ.extend t)) (γ.extend t) h0)
          (deriv φ (γ.extend t))⁻¹ (φ (γ.extend t)) := hs.to_localInverse h0
      have hleft := hs.eventually_left_inverse h0
      apply hnd
      have hev : γ.extend =ᶠ[𝓝 t]
          (hs.localInverse φ (deriv φ (γ.extend t)) (γ.extend t) h0) ∘ (φ ∘ γ.extend) := by
        filter_upwards [(hgc.tendsto t).eventually hleft] with s hs'
        exact hs'.symm
      exact ((hinv.hasDerivAt.differentiableAt.restrictScalars ℝ).comp t hd).congr_of_eventuallyEq
        hev
    rcases han.deriv.eventually_eq_zero_or_eventually_ne_zero with hz | hnz
    · -- `φ` is constant near `γ t`, so `(φ ∘ γ)' t = 0`.
      exfalso
      apply hne
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp
        (hz.and (hΩ.mem_nhds (hgΩ t)))
      have hconst : ∀ y ∈ Metric.ball (γ.extend t) ε, φ y = φ (γ.extend t) := fun y hy =>
        Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
          (fun x hx => (hφ.differentiableAt (hΩ.mem_nhds (hball x hx).2)).differentiableWithinAt)
          (fun x hx => (hball x hx).1) hy (Metric.mem_ball_self hε)
      have hev : (φ ∘ γ.extend) =ᶠ[𝓝 t] fun _ => φ (γ.extend t) := by
        filter_upwards [(hgc.tendsto t).eventually (Metric.isOpen_ball.mem_nhds
          (Metric.mem_ball_self hε))] with s hs
        exact hconst _ hs
      rw [hev.deriv_eq, deriv_const]
    · -- `γ t` is an isolated zero of `φ'`, and `t` is isolated in its fibre under `γ`.
      refine mem_iUnion₂.mpr ⟨γ.extend t, ⟨h0, hnz⟩, rfl, ?_⟩
      have hne' := hd.hasDerivAt.eventually_ne (c := φ (γ.extend t)) hne
      exact hne'.mono fun s hs hgs => hs (by simp only [Function.comp_apply, hgs])
  have hBc : B.Countable := (hZ.biUnion fun w _ => hA w).mono hB
  have hext : ⇑(γ.map' (hφ.continuousOn.mono hγΩ)).extend = φ ∘ γ.extend := rfl
  rw [curveIntegral_eq_intervalIntegral_deriv (E := ℂ) (F := ℂ),
    curveIntegral_eq_intervalIntegral_deriv (E := ℂ) (F := ℂ), hext]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hBc.ae_notMem volume] with t htB _
  -- The chain rule where `γ` is differentiable; both sides vanish elsewhere off `B`.
  have hchain : deriv (φ ∘ γ.extend) t = deriv φ (γ.extend t) * deriv γ.extend t := by
    by_cases hd : DifferentiableAt ℝ γ.extend t
    · exact ((hφd t).hasDerivAt.comp t hd.hasDerivAt).deriv
    · rw [deriv_zero_of_not_differentiableAt hd, mul_zero]
      by_contra h
      exact htB ⟨hd, h⟩
  simp only [Function.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, hchain]
  ring

end Complex
