/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Second differentials under changes of parameters

Both directions are kept explicit. Differentiability of a first derivative at the base point
suffices; no continuity of the second derivative is necessary.
-/

@[expose] public section

open Filter ContinuousLinearMap
open scoped Topology

namespace SecondDifferential

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- For maps between real normed spaces, suppose `f` and `g` are differentiable in neighborhoods
of `x` and `f x`, respectively, and their first Fréchet derivatives are differentiable at these two
points. Then the derivative of `g ∘ f` is differentiable at `x`; its differential on `h,k` is
`D²g(Df h,Df k) + Dg(D²f(h,k))`. No continuity of either second derivative is assumed.

Sources: E. Shyu and H. Caswell, *Calculating second derivatives of population growth rates
for ecology and evolution* (2014), equations (26)–(38), doi:10.1111/2041-210X.12179.
The pointwise bilinear form is derived here. -/
theorem comp_at {f : E → F} {g : F → G} {x : E}
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hf' : DifferentiableAt ℝ (fderiv ℝ f) x)
    (hg : ∀ᶠ z in 𝓝 (f x), DifferentiableAt ℝ g z)
    (hg' : DifferentiableAt ℝ (fderiv ℝ g) (f x)) :
    DifferentiableAt ℝ (fderiv ℝ (g ∘ f)) x ∧ ∀ h k,
      fderiv ℝ (fderiv ℝ (g ∘ f)) x h k =
        fderiv ℝ (fderiv ℝ g) (f x) (fderiv ℝ f x h) (fderiv ℝ f x k) +
          fderiv ℝ g (f x) (fderiv ℝ (fderiv ℝ f) x h k) := by
  have df : DifferentiableAt ℝ f x := mem_of_mem_nhds hf
  have e : fderiv ℝ (g ∘ f) =ᶠ[𝓝 x] fun y => (fderiv ℝ g (f y)).comp (fderiv ℝ f y) := by
    filter_upwards [hf, df.continuousAt hg] with y hy hz using fderiv_comp y hz hy
  refine ⟨e.differentiableAt_iff.mpr ((hg'.comp x df).clm_comp hf'), fun h k => ?_⟩
  rw [e.fderiv_eq]
  erw [fderiv_clm_comp (c := (fderiv ℝ g) ∘ f) (d := fderiv ℝ f) (hg'.comp x df) hf']
  change _ + fderiv ℝ ((fderiv ℝ g) ∘ f) x h (fderiv ℝ f x k) = _
  rw [fderiv_comp x hg' df]
  exact add_comm _ _

/-- At a point `x` where `f` is twice continuously differentiable and `g` is twice
continuously differentiable at `f x`, the mixed second differential of their composite in
any two directions is the sum of the outer Hessian on the two first variations and the outer
first differential on the inner second variation.

Sources: E. Shyu and H. Caswell, *Calculating second derivatives of population growth rates
for ecology and evolution* (2014), equations (26)–(38), doi:10.1111/2041-210X.12179. -/
theorem comp_apply {f : E → F} {g : F → G} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g (f x)) (h k : E) :
    fderiv ℝ (fderiv ℝ (g ∘ f)) x h k =
      fderiv ℝ (fderiv ℝ g) (f x) (fderiv ℝ f x h) (fderiv ℝ f x k) +
        fderiv ℝ g (f x) (fderiv ℝ (fderiv ℝ f) x h k) :=
  (comp_at ((hf.eventually (by simp)).mono fun _ hy => hy.differentiableAt (by simp))
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one)
    ((hg.eventually (by simp)).mono fun _ hy => hy.differentiableAt (by simp))
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt_one)).2 h k

/-- If `f` is real-valued and differentiable near `x` in a real normed space, its derivative
is differentiable at `x`, and `f x > 0`, the mixed logarithmic Hessian in directions `h,k` is
`D²f(h,k)/f - Df(h) Df(k)/f²`. No continuity of the second derivative is required.

Sources: E. Shyu and H. Caswell, *Calculating second derivatives of population growth rates
for ecology and evolution* (2014), equations (42) and (44), doi:10.1111/2041-210X.12179. -/
theorem log_at {f : E → ℝ} {x : E} (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (df' : DifferentiableAt ℝ (fderiv ℝ f) x) (hx : 0 < f x) (h k : E) :
    fderiv ℝ (fderiv ℝ (fun y => Real.log (f y))) x h k =
      fderiv ℝ (fderiv ℝ f) x h k / f x - fderiv ℝ f x h * fderiv ℝ f x k / (f x) ^ 2 := by
  have df : DifferentiableAt ℝ f x := mem_of_mem_nhds hf
  have e : fderiv ℝ (fun y => Real.log (f y)) =ᶠ[𝓝 x] fun y => (f y)⁻¹ • fderiv ℝ f y := by
    filter_upwards [hf, df.continuousAt.eventually_ne hx.ne'] with y hy hn using fderiv.log hy hn
  have di := (hasDerivAt_inv hx.ne').comp_hasFDerivAt x df.hasFDerivAt
  rw [e.fderiv_eq]
  erw [(di.smul df'.hasFDerivAt).fderiv]
  simp [ContinuousLinearMap.smulRight_apply, div_eq_mul_inv]
  ring

/-- For a twice continuously differentiable real-valued function at `x` with positive value,
its logarithm has second differential `D²f(h,k)/f - Df(h) Df(k)/f²` in any two directions.

Sources: E. Shyu and H. Caswell, *Calculating second derivatives of population growth rates
for ecology and evolution* (2014), equations (42) and (44), doi:10.1111/2041-210X.12179. -/
theorem log_apply {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hx : 0 < f x)
    (h k : E) : fderiv ℝ (fderiv ℝ (fun y => Real.log (f y))) x h k =
      fderiv ℝ (fderiv ℝ f) x h k / f x - fderiv ℝ f x h * fderiv ℝ f x k / (f x) ^ 2 :=
  log_at ((hf.eventually (by simp)).mono fun _ hy => hy.differentiableAt (by simp))
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one) hx h k

end SecondDifferential
