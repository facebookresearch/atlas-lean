/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.CauchyGreen

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Wirtinger derivatives along a direction, and the Cauchy–Green transform with parameters

For a complex normed space `E`, `f : E → ℂ`, `v : E` and `x : E`, the *Wirtinger derivative of `f`
along `v`* is `Complex.barDerivAlong f v x = ½ (Df(x) v + i Df(x) (i v))`, where `Df(x)` is the real
derivative (the same function as Physlib's `Physlib.Wirtinger.dWirtingerAntiDir f v x`). For
`E = ℂⁿ`, `v` the `j`-th basis vector and `f` real differentiable at `x`, this is the classical
`∂f/∂z̄ⱼ` at `x`; for `E = ℂ` and `v = 1` it is the one-variable `barDeriv`, with no hypothesis
(`Complex.barDerivAlong_one`). We prove that it vanishes at points of complex differentiability, the
sum and Leibniz rules, that it is additive and conjugate-linear in `v`
(`Complex.barDerivAlong_smul_right`), that it is smooth when `f` is, and that two such derivatives
commute for `C²` functions (`Complex.barDerivAlong_comm`).

Then let `g : P → ℂ → ℂ` depend on a parameter `p` in an open set `s` of a real normed space `P`,
with `↿g` of class `Cⁿ` on `s × ℂ` and `g p` supported in a fixed compact set `k ⊆ ℂ` for `p ∈ s`.
For the Cauchy–Green transform `T` of `MathlibExt.Analysis.Complex.CauchyGreen` we prove:

* `(p, z) ↦ T (g p) z` is `Cⁿ` on `s × ℂ` (`Complex.contDiffOn_cauchyGreenTransform_param`);
* if `↿g` is (jointly) `C¹` on `s × ℂ`, that is, if `n ≥ 1`, its real derivative in a direction
  `v ∈ P × ℂ` is the transform of the derivative of `↿g` in that direction
  (`Complex.fderiv_cauchyGreenTransform_param_apply`), and the same holds for Wirtinger
  derivatives along `v` when `P` is a complex normed space
  (`Complex.barDerivAlong_cauchyGreenTransform_param`); for `n = 0` the first result gives
  continuity;
* if `↿g` is (jointly) `C¹` on `s × ℂ`, with `g p` supported in `k` for `p ∈ s` (here `s` need not
  be open), then `∂(T (g p))/∂z̄ = g p` for `p ∈ s` (`Complex.barDeriv_cauchyGreenTransform_param`).

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer (2005), proof of
  Proposition 1.3.8.
* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed., North-Holland
  (1990), proof of Theorem 2.3.3.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open MeasureTheory Set Filter Topology MathlibExt.Analysis.Complex.HartogsWanted
open scoped Convolution

noncomputable section

namespace Complex

/-! ### Wirtinger derivatives along a direction -/

section BarDerivAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The *Wirtinger derivative along `v`* of `f : E → ℂ` at `x`: `½ (Df(x) v + i Df(x) (i v))`, where
`Df(x)` is the real derivative of `f` at `x` (taken to be `0` when `f` is not real differentiable at
`x`). This is the same function as Physlib's `Physlib.Wirtinger.dWirtingerAntiDir f v x`. At points
where `f` is real differentiable and for `v` the `j`-th basis vector of `ℂⁿ`, it is the classical
`∂f/∂z̄ⱼ`. -/
def barDerivAlong (f : E → ℂ) (v : E) (x : E) : ℂ :=
  (2 : ℂ)⁻¹ * (fderiv ℝ f x v + I * fderiv ℝ f x (I • v))

/-- Evaluation of a real-linear map `ℓ : E → ℂ` as `½ (ℓ v + i ℓ (i v))`. -/
private def barEvalCLM (v : E) : (E →L[ℝ] ℂ) →L[ℝ] ℂ :=
  ((ContinuousLinearMap.mul ℝ ℂ) (2 : ℂ)⁻¹).comp
    (ContinuousLinearMap.apply ℝ ℂ v +
      ((ContinuousLinearMap.mul ℝ ℂ) I).comp (ContinuousLinearMap.apply ℝ ℂ (I • v)))

private theorem barEvalCLM_apply (v : E) (ℓ : E →L[ℝ] ℂ) :
    barEvalCLM v ℓ = (2 : ℂ)⁻¹ * (ℓ v + I * ℓ (I • v)) :=
  rfl

private theorem barDerivAlong_eq_comp (f : E → ℂ) (v : E) :
    barDerivAlong f v = fun x => barEvalCLM v (fderiv ℝ f x) :=
  rfl

/-- For `f : ℂ → ℂ`, the Wirtinger derivative along `1` is `∂f/∂z̄`. -/
@[simp]
theorem barDerivAlong_one (f : ℂ → ℂ) (z : ℂ) : barDerivAlong f 1 z = barDeriv f z := by
  simp [barDerivAlong, barDeriv]

theorem barDerivAlong_add_right (f : E → ℂ) (v w : E) (x : E) :
    barDerivAlong f (v + w) x = barDerivAlong f v x + barDerivAlong f w x := by
  simp only [barDerivAlong, smul_add, map_add]
  ring

theorem barDerivAlong_zero_right (f : E → ℂ) (x : E) : barDerivAlong f 0 x = 0 := by
  simp [barDerivAlong]

@[simp]
theorem barDerivAlong_const (c : ℂ) (v x : E) : barDerivAlong (fun _ => c) v x = 0 := by
  simp [barDerivAlong]

theorem barDerivAlong_fun_add {f g : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (v : E) :
    barDerivAlong (fun y => f y + g y) v x = barDerivAlong f v x + barDerivAlong g v x := by
  simp only [barDerivAlong, fderiv_fun_add hf hg, add_apply]
  ring

theorem barDerivAlong_fun_sub {f g : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (v : E) :
    barDerivAlong (fun y => f y - g y) v x = barDerivAlong f v x - barDerivAlong g v x := by
  simp only [barDerivAlong, fderiv_fun_sub hf hg, sub_apply]
  ring

/-- **Leibniz rule for Wirtinger derivatives.** If `f, g : E → ℂ` are real differentiable at `x`,
then
`barDerivAlong (fun y => f y * g y) v x = f x * barDerivAlong g v x + g x * barDerivAlong f v x` for
every `v`. -/
theorem barDerivAlong_fun_mul {f g : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (v : E) :
    barDerivAlong (fun y => f y * g y) v x =
      f x * barDerivAlong g v x + g x * barDerivAlong f v x := by
  simp only [barDerivAlong, fderiv_fun_mul hf hg, add_apply,
    smul_apply, smul_eq_mul]
  ring

theorem barDerivAlong_add {f g : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (v : E) :
    barDerivAlong (f + g) v x = barDerivAlong f v x + barDerivAlong g v x :=
  barDerivAlong_fun_add hf hg v

theorem barDerivAlong_sub {f g : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (v : E) :
    barDerivAlong (f - g) v x = barDerivAlong f v x - barDerivAlong g v x :=
  barDerivAlong_fun_sub hf hg v

theorem barDerivAlong_mul {f g : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (v : E) :
    barDerivAlong (f * g) v x = f x * barDerivAlong g v x + g x * barDerivAlong f v x :=
  barDerivAlong_fun_mul hf hg v

/-- The Wirtinger derivative is conjugate-linear in the direction:
`∂̄_{c v} f = c̄ · ∂̄_v f`. -/
theorem barDerivAlong_smul_right (f : E → ℂ) (c : ℂ) (v x : E) :
    barDerivAlong f (c • v) x = (starRingEnd ℂ) c * barDerivAlong f v x := by
  set L := fderiv ℝ f x
  have hL : ∀ (r : ℝ) (w : E), L (r • w) = (r : ℂ) * L w := fun r w => by
    rw [L.map_smul, Complex.real_smul]
  have hc : c • v = c.re • v + c.im • (I • v) := by
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  have hIc : I • c • v = (-c.im) • v + c.re • (I • v) := by
    rw [smul_smul, show I * c = ((-c.im : ℝ) : ℂ) + (c.re : ℝ) * I by
      apply Complex.ext <;> simp, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  have hconj : (starRingEnd ℂ) c = (c.re : ℂ) - (c.im : ℂ) * I := by
    apply Complex.ext <;> simp
  simp only [barDerivAlong]
  rw [hIc, hc, map_add, map_add, hL, hL, hL, hL, hconj]
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- Functions that agree near `x` have the same Wirtinger derivatives at `x`. -/
theorem _root_.Filter.EventuallyEq.barDerivAlong_eq {f g : E → ℂ} {x : E} (h : f =ᶠ[𝓝 x] g)
    (v : E) :
    barDerivAlong f v x = barDerivAlong g v x := by
  simp only [barDerivAlong, h.fderiv_eq]

/-- The Wirtinger derivatives of a function vanish at points where it is complex
differentiable. -/
theorem barDerivAlong_eq_zero_of_differentiableAt {f : E → ℂ} {x : E}
    (hf : DifferentiableAt ℂ f x) (v : E) : barDerivAlong f v x = 0 := by
  rw [barDerivAlong, hf.fderiv_restrictScalars (𝕜 := ℝ)]
  simp only [ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul]
  rw [← mul_assoc, I_mul_I]
  ring

/-- Chain rule for a complex-linear change of variables: for `L : F →L[ℂ] E`,
`∂̄_v (f ∘ L) (x) = ∂̄_{L v} f (L x)`, provided `f` is real differentiable at `L x`. -/
theorem barDerivAlong_comp_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → ℂ} (L : F →L[ℂ] E) {x : F} (hf : DifferentiableAt ℝ f (L x)) (v : F) :
    barDerivAlong (fun y => f (L y)) v x = barDerivAlong f (L v) (L x) := by
  have h : HasFDerivAt (fun y => f (L y)) ((fderiv ℝ f (L x)).comp (L.restrictScalars ℝ)) x :=
    hf.hasFDerivAt.comp x (L.restrictScalars ℝ).hasFDerivAt
  simp only [barDerivAlong, h.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', map_smul]

/-- If `F : P × ℂ → ℂ` is real differentiable at `(p, w)`, its Wirtinger derivative along `(0, 1)`
at `(p, w)` is the one-variable `∂/∂z̄` of `w' ↦ F (p, w')` at `w`. -/
theorem barDerivAlong_zero_one {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {F : P × ℂ → ℂ} {p : P} {w : ℂ} (hF : DifferentiableAt ℝ F (p, w)) :
    barDerivAlong F (0, 1) (p, w) = barDeriv (fun w' => F (p, w')) w := by
  have h : HasFDerivAt (fun w' => F (p, w'))
      ((fderiv ℝ F (p, w)).comp (ContinuousLinearMap.inr ℝ P ℂ)) w :=
    hF.hasFDerivAt.comp w (hasFDerivAt_prodMk_right p w)
  simp only [barDerivAlong, barDeriv, h.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]

/-- Wirtinger derivatives of a `Cⁿ⁺¹` function on an open set are `Cⁿ` there. -/
theorem _root_.ContDiffOn.barDerivAlong {f : E → ℂ} {s : Set E} {m n : WithTop ℕ∞}
    (hf : ContDiffOn ℝ n f s) (hs : IsOpen s) (hmn : m + 1 ≤ n) (v : E) :
    ContDiffOn ℝ m (Complex.barDerivAlong f v) s := by
  rw [barDerivAlong_eq_comp]
  exact (barEvalCLM v).contDiff.comp_contDiffOn (hf.fderiv_of_isOpen hs hmn)

/-- Wirtinger derivatives of a `C²` function commute: `∂̄_v ∂̄_w f = ∂̄_w ∂̄_v f`. -/
theorem barDerivAlong_comm {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    barDerivAlong (barDerivAlong f w) v x = barDerivAlong (barDerivAlong f v) w x := by
  have hsymm := hf.isSymmSndFDerivAt (by simp)
  have hD : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have key (u : E) : ∀ y : E, fderiv ℝ (barDerivAlong f u) x y =
      barEvalCLM u (fderiv ℝ (fderiv ℝ f) x y) := by
    intro y
    rw [barDerivAlong_eq_comp, show (fun x => barEvalCLM u (fderiv ℝ f x)) =
      (barEvalCLM u) ∘ fderiv ℝ f from rfl,
      ((barEvalCLM u).hasFDerivAt.comp x hD.hasFDerivAt).fderiv]
    rfl
  simp only [barDerivAlong, key, barEvalCLM_apply, hsymm v w, hsymm (I • v) w,
    hsymm v (I • w), hsymm (I • v) (I • w)]
  ring

end BarDerivAlong

/-! ### The Cauchy–Green transform with parameters -/

section Param

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {g : P → ℂ → ℂ} {s : Set P}
  {k : Set ℂ}

/-- **Smooth dependence of the Cauchy–Green transform on parameters.** Let `s` be open in `P`,
`k ⊆ ℂ` compact, and `g : P → ℂ → ℂ` with `↿g` of class `Cⁿ` on `s × ℂ` and `g p w = 0` for `p ∈ s`,
`w ∉ k`. Then `(p, z) ↦ T (g p) z` is `Cⁿ` on `s × ℂ`, where `T` is the Cauchy–Green transform. -/
theorem contDiffOn_cauchyGreenTransform_param {n : ℕ∞} (hs : IsOpen s) (hk : IsCompact k)
    (hgs : ∀ p ∈ s, ∀ w ∉ k, g p w = 0) (hg : ContDiffOn ℝ n ↿g (s ×ˢ univ)) :
    ContDiffOn ℝ n (fun q : P × ℂ => cauchyGreenTransform (g q.1) q.2) (s ×ˢ univ) :=
  contDiffOn_convolution_right_with_param (ContinuousLinearMap.mul ℝ ℂ) hs hk
    (fun p w hp hw => hgs p hp w hw) locallyIntegrable_cauchyGreenKernel hg

/-- For fixed `p ∈ s`, `w ↦ D(↿g)(p, w)` is continuous. -/
private theorem continuous_fderiv_param (hs : IsOpen s) (hg : ContDiffOn ℝ 1 ↿g (s ×ˢ univ))
    {p : P} (hp : p ∈ s) : Continuous (fun w => fderiv ℝ ↿g (p, w)) :=
  continuousOn_univ.mp ((hg.continuousOn_fderiv_of_isOpen (hs.prod isOpen_univ) le_rfl).comp
    (continuous_const.prodMk continuous_id).continuousOn (s := univ)
    (fun w _ => ⟨hp, mem_univ w⟩))

/-- For fixed `p ∈ s`, `D(↿g)(p, w)` vanishes for `w ∉ k`. -/
private theorem fderiv_param_eq_zero (hs : IsOpen s) (hk : IsCompact k)
    (hgs : ∀ p ∈ s, ∀ w ∉ k, g p w = 0) {p : P} (hp : p ∈ s) {w : ℂ} (hw : w ∉ k) :
    fderiv ℝ ↿g (p, w) = 0 := by
  have h0 : ↿g =ᶠ[𝓝 (p, w)] fun _ => (0 : ℂ) := by
    filter_upwards [prod_mem_nhds (hs.mem_nhds hp) (hk.isClosed.isOpen_compl.mem_nhds hw)]
      with q hq
    exact hgs q.1 hq.1 q.2 hq.2
  simp [h0.fderiv_eq]

/-- For fixed `p ∈ s`, `w ↦ D(↿g)(p, w) v` is continuous and vanishes outside `k`. -/
private theorem continuous_and_support_fderiv_param (hs : IsOpen s) (hk : IsCompact k)
    (hgs : ∀ p ∈ s, ∀ w ∉ k, g p w = 0) (hg : ContDiffOn ℝ 1 ↿g (s ×ˢ univ)) {p : P}
    (hp : p ∈ s) (v : P × ℂ) :
    Continuous (fun w => fderiv ℝ ↿g (p, w) v) ∧
      HasCompactSupport (fun w => fderiv ℝ ↿g (p, w) v) :=
  ⟨(continuous_fderiv_param hs hg hp).clm_apply continuous_const,
    HasCompactSupport.intro hk fun w hw => by simp [fderiv_param_eq_zero hs hk hgs hp hw]⟩

/-- **Differentiation under the parameterised transform.** With the hypotheses of
`Complex.contDiffOn_cauchyGreenTransform_param` and `↿g` of class `C¹` on `s × ℂ`, the real
derivative of `(p, z) ↦ T (g p) z` at `(p, z)`, `p ∈ s`, in the direction `v ∈ P × ℂ` is the
Cauchy–Green transform of `w ↦ D(↿g)(p, w) v`, evaluated at `z`. -/
theorem fderiv_cauchyGreenTransform_param_apply (hs : IsOpen s) (hk : IsCompact k)
    (hgs : ∀ p ∈ s, ∀ w ∉ k, g p w = 0) (hg : ContDiffOn ℝ 1 ↿g (s ×ˢ univ)) {p : P}
    (hp : p ∈ s) (z : ℂ) (v : P × ℂ) :
    fderiv ℝ (fun q : P × ℂ => cauchyGreenTransform (g q.1) q.2) (p, z) v =
      cauchyGreenTransform (fun w => fderiv ℝ ↿g (p, w) v) z := by
  have hD := hasFDerivAt_convolution_right_with_param (ContinuousLinearMap.mul ℝ ℂ) hs hk
    (fun p w hp hw => hgs p hp w hw) locallyIntegrable_cauchyGreenKernel hg (p, z) hp
  have hcont' := continuous_fderiv_param hs hg hp
  have hsupp' : HasCompactSupport (fun w => fderiv ℝ ↿g (p, w)) :=
    HasCompactSupport.intro hk fun w hw => fderiv_param_eq_zero hs hk hgs hp hw
  change fderiv ℝ (fun q : P × ℂ =>
    (cauchyGreenKernel ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g q.1) q.2) (p, z) v = _
  rw [hD.fderiv]
  exact convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℂ)
    locallyIntegrable_cauchyGreenKernel hsupp' hcont' z v

/-- **The parameterised transform solves the `∂̄`-equation.** Let `k ⊆ ℂ` be compact and
`g : P → ℂ → ℂ` with `↿g` of class `C¹` on `s × ℂ` and `g p w = 0` for `p ∈ s`, `w ∉ k` (the set `s`
need not be open). Then for `p ∈ s` and every `z`, `∂(T (g p))/∂z̄ (z) = g p z`. -/
theorem barDeriv_cauchyGreenTransform_param (hk : IsCompact k)
    (hgs : ∀ p ∈ s, ∀ w ∉ k, g p w = 0) (hg : ContDiffOn ℝ 1 ↿g (s ×ˢ univ)) {p : P}
    (hp : p ∈ s) (z : ℂ) : barDeriv (cauchyGreenTransform (g p)) z = g p z := by
  have hgp : ContDiff ℝ 1 (g p) := by
    rw [← contDiffOn_univ]
    exact hg.comp ((contDiff_const.prodMk contDiff_id).contDiffOn)
      (fun w _ => ⟨hp, mem_univ w⟩)
  have hgc : HasCompactSupport (g p) :=
    HasCompactSupport.intro hk fun w hw => hgs p hp w hw
  exact barDeriv_cauchyGreenTransform hgc hgp z

/-- **Wirtinger derivatives under the parameterised transform.** If `P` is a complex normed space,
with the hypotheses of `Complex.fderiv_cauchyGreenTransform_param_apply`, the Wirtinger derivative
of `(p, z) ↦ T (g p) z` along `v ∈ P × ℂ` at `(p, z)`, `p ∈ s`, is the Cauchy–Green transform of
`w ↦ ∂̄_v (↿g) (p, w)`, evaluated at `z`. -/
theorem barDerivAlong_cauchyGreenTransform_param {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℂ P] {g : P → ℂ → ℂ} {s : Set P} (hs : IsOpen s) (hk : IsCompact k)
    (hgs : ∀ p ∈ s, ∀ w ∉ k, g p w = 0) (hg : ContDiffOn ℝ 1 ↿g (s ×ˢ univ)) {p : P}
    (hp : p ∈ s) (z : ℂ) (v : P × ℂ) :
    barDerivAlong (fun q : P × ℂ => cauchyGreenTransform (g q.1) q.2) v (p, z) =
      cauchyGreenTransform (fun w => barDerivAlong ↿g v (p, w)) z := by
  obtain ⟨h1, h1s⟩ := continuous_and_support_fderiv_param hs hk hgs hg hp v
  obtain ⟨h2, h2s⟩ := continuous_and_support_fderiv_param hs hk hgs hg hp (I • v)
  have e1 := (h1s.convolutionExists_right (ContinuousLinearMap.mul ℝ ℂ)
    locallyIntegrable_cauchyGreenKernel h1) z
  have e2 := (h2s.convolutionExists_right (ContinuousLinearMap.mul ℝ ℂ)
    locallyIntegrable_cauchyGreenKernel h2) z
  rw [barDerivAlong, fderiv_cauchyGreenTransform_param_apply hs hk hgs hg hp,
    fderiv_cauchyGreenTransform_param_apply hs hk hgs hg hp]
  simp only [cauchyGreenTransform, convolution_def, barDerivAlong]
  change (2 : ℂ)⁻¹ * ((∫ t, cauchyGreenKernel t * fderiv ℝ ↿g (p, z - t) v) +
      I * ∫ t, cauchyGreenKernel t * fderiv ℝ ↿g (p, z - t) (I • v)) =
    ∫ t, cauchyGreenKernel t * ((2 : ℂ)⁻¹ *
      (fderiv ℝ ↿g (p, z - t) v + I * fderiv ℝ ↿g (p, z - t) (I • v)))
  have i1 : Integrable (fun t => cauchyGreenKernel t * fderiv ℝ ↿g (p, z - t) v) volume := e1
  have i2 : Integrable (fun t => cauchyGreenKernel t * fderiv ℝ ↿g (p, z - t) (I • v))
      volume := e2
  rw [← integral_const_mul, ← integral_add i1 (i2.const_mul I), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  ring

end Param

end Complex
