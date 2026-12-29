/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ChemotacticTumourControl
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.MetricSpace.Contracting
import MathlibExt.Analysis.InnerProductSpace.WeakSequentialCompactness
import MathlibExt.Analysis.PDE.WeakMollification

/-!
# Strong well-posedness of the chemotactic tumour system with uniform separation

The state system of `Domains.Biology.CancerGenomics.ChemotacticTumourControl`, Colli, Signori and
Sprekels' viscous Cahn–Hilliard–reaction–diffusion tumour system with chemotaxis on a smooth
bounded domain `Ω ⊂ ℝ³`, is well posed: under `Model.Assumptions`, every control in the ball `U_R`
of `L^∞(Q)²` has a strong solution, unique up to null sets of `Q`, and the strong solutions for all
these controls keep `φ` in one compact subinterval of `(r₋, r₊)` on `Q̄` and are bounded in
`L^∞(Q)` by one constant.

## Main results

* `WantedExt.Biology.CancerGenomics.ChemotacticTumourControlWanted.exists_unique_stateSolution`:
  existence, uniqueness, uniform bounds and uniform separation of strong solutions (Theorem 2.3).

## Proof outline

All helpers are private.

* **Curves in `L²(Ω)`.** Strong solutions are compared with absolutely continuous curves
  `t ↦ (μ(t), φ(t), σ(t))` in `L²(Ω)³` that solve a system with truncated nonlinearities. The
  space `H¹(Ω)` is the closure of the restrictions of test functions on `ℝ³`, by one-sided
  mollification in inward cones, and `-Δ` with the Neumann condition is a nonnegative self-adjoint
  operator with `⟪-Δu, g(u)⟫ ≥ 0` for monotone Lipschitz `g`.
* **Existence of truncated solutions.** The Yosida approximation of `-Δ` turns the truncated
  system into an ordinary differential equation with a Lipschitz right-hand side. Energy
  estimates that do not depend on the approximation, and compactness, give a solution in the
  limit.
* **Uniform bounds and separation.** Differences in time bound `∂ₜφ` and `Δφ` in `L²(Ω)`,
  uniformly in time. A Nash-type inequality gives the `L¹`–`L²` smoothing of the Neumann heat
  flow, and duality with that flow bounds `μ` and `σ` in `L^∞`. A comparison argument then keeps
  `φ` in a compact subinterval of `(r₋, r₊)`. The bounds depend on the control only through `R`,
  and not on the truncation, which is therefore inactive when it is large enough.
* **Continuity up to the boundary.** In charts that flatten the boundary, tangential difference
  quotients bound the tangential derivatives of the gradient. After reflection, an anisotropic
  Sobolev inequality, proved with the Fourier transform, shows that every function in the domain
  of the Neumann operator has a representative continuous on `Ω̄` agreeing with it almost
  everywhere on `Ω`. With an interpolation inequality in the sup norm,
  `φ` is continuous on `Q̄`, so a bounded truncated solution is a strong solution.
* **Uniqueness.** Every strong solution is a truncated solution whose truncation is inactive, so
  two strong solutions for the same control solve the same truncated system. For their difference
  `(m, p, s)`, the quantity `‖s‖² + ‖α m + p‖² + (χ² + α⁻¹) β ‖p‖²` satisfies a Gronwall
  inequality: the products with `-Δ` are absorbed because `-Δ` is nonnegative on `s - χ p` and on
  `2 α m + p`.

## References

* P. Colli, A. Signori and J. Sprekels, "Second-order analysis of an optimal control problem in
  a phase field tumor growth model with singular potentials and chemotaxis", arXiv:2009.07574
  (2020; v2 2023), Theorem 2.3. Published version: ESAIM Control Optim. Calc. Var. 27 (2021),
  paper No. 73, <https://doi.org/10.1051/cocv/2021072>.
-/

open MeasureTheory Set

namespace WantedExt.Biology.CancerGenomics.ChemotacticTumourControlWanted

open Domains.Biology.CancerGenomics.ChemotacticTumourControl

/-! ### Absolutely continuous curves and their chain rule -/

section

open MeasureTheory Set Filter
open scoped Topology NNReal

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private structure Prim (T : ℝ) (u u' : ℝ → E) : Prop where
  int : IntervalIntegrable u' volume 0 T
  eq : ∀ t ∈ Icc 0 T, u t = u 0 + ∫ s in (0 : ℝ)..t, u' s

namespace Prim

variable {T : ℝ} {u u' v v' : ℝ → E}

private theorem intOn (h : Prim T u u') {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable u' volume s t :=
  h.int.mono_set (by
    rw [uIcc_of_le (hs.1.trans hs.2)]
    exact uIcc_subset_Icc hs ht)

private theorem sub_eq (h : Prim T u u') {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    u t - u s = ∫ r in s..t, u' r := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hs.1.trans hs.2⟩
  rw [h.eq t ht, h.eq s hs, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (h.intOn h0 ht) (h.intOn h0 hs)]

private theorem mono (h : Prim T u u') {S : ℝ} (hS : S ∈ Icc 0 T) : Prim S u u' :=
  ⟨h.intOn ⟨le_rfl, hS.1.trans hS.2⟩ hS, fun t ht => h.eq t ⟨ht.1, ht.2.trans hS.2⟩⟩

private theorem congr_deriv (h : Prim T u u') (hv : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), u' t = v' t)
    (hT : 0 ≤ T) :
    Prim T u v' := by
  refine ⟨?_, fun t ht => ?_⟩
  · refine h.int.congr_ae ?_
    rwa [uIoc_of_le hT]
  · rw [h.eq t ht]
    congr 1
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le ht.1]
    have := (ae_restrict_iff' measurableSet_Ioc).1 hv
    filter_upwards [this] with r hr hrt using hr ⟨hrt.1, hrt.2.trans ht.2⟩

private theorem continuousOn (h : Prim T u u') (hT : 0 ≤ T) : ContinuousOn u (Icc 0 T) := by
  have h1 : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, u' s) (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval' h.int (left_mem_uIcc)
    rwa [uIcc_of_le hT] at this
  exact (continuousOn_const.add h1).congr fun t ht => h.eq t ht

private theorem add (h : Prim T u u') (k : Prim T v v') : Prim T (fun t => u t + v t)
    (fun t => u' t +
    v' t) := by
  refine ⟨h.int.add k.int, fun t ht => ?_⟩
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  rw [intervalIntegral.integral_add (h.intOn h0 ht) (k.intOn h0 ht), h.eq t ht, k.eq t ht]
  abel

private theorem clm [CompleteSpace E] [CompleteSpace F] (h : Prim T u u') (L : E →L[ℝ] F) :
    Prim T (fun t => L (u t)) (fun t => L (u' t)) := by
  refine ⟨⟨L.integrable_comp h.int.1, L.integrable_comp h.int.2⟩, fun t ht => ?_⟩
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  rw [L.intervalIntegral_comp_comm (h.intOn h0 ht), h.eq t ht, map_add]

private theorem const_smul (c : ℝ) (h : Prim T u u') : Prim T (fun t => c • u t) (fun t => c •
    u' t) := by
  refine ⟨h.int.smul c, fun t ht => ?_⟩
  rw [intervalIntegral.integral_smul, h.eq t ht, smul_add]

private theorem neg (h : Prim T u u') : Prim T (fun t => - u t) (fun t => - u' t) := by
  simpa using h.const_smul (-1)

private theorem sub (h : Prim T u u') (k : Prim T v v') : Prim T (fun t => u t - v t)
    (fun t => u' t - v' t) := by
  simpa [sub_eq_add_neg] using h.add k.neg

private theorem const (T : ℝ) (c : E) : Prim T (fun _ => c) (fun _ => 0) :=
  ⟨by simp, fun t _ => by simp⟩

private theorem sub_const (h : Prim T u u') (c : E) : Prim T (fun t => u t - c) u' := by
  simpa using h.sub (const T c)

private theorem id (T : ℝ) : Prim T (fun t : ℝ => t) (fun _ => 1) :=
  ⟨by simp, fun t _ => by simp⟩

private theorem prod [CompleteSpace E] [CompleteSpace F] {w w' : ℝ → F} (h : Prim T u u')
    (k : Prim T w w') :
    Prim T (fun t => (u t, w t)) (fun t => (u' t, w' t)) := by
  have h1 := h.clm (ContinuousLinearMap.inl ℝ E F)
  have h2 := k.clm (ContinuousLinearMap.inr ℝ E F)
  simpa using h1.add h2

private theorem ofIntegral (hu : IntervalIntegrable u' volume 0 T) (a : E) :
    Prim T (fun t => a + ∫ s in (0 : ℝ)..t, u' s) u' :=
  ⟨hu, fun t _ => by simp⟩

private theorem ac_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : ℝ → X} {N : ℝ → Y} {a b : ℝ}
    (hN : AbsolutelyContinuousOnInterval N a b)
    (h : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b, dist (f x) (f y) ≤ dist (N x) (N y)) :
    AbsolutelyContinuousOnInterval f a b := by
  refine squeeze_zero' ?_ ?_ hN
  · exact .of_forall fun _ ↦ by positivity
  · rw [eventually_inf_principal]
    filter_upwards with (n, I) hnI
    exact Finset.sum_le_sum fun i hi ↦ h _ (hnI.left i hi).left _ (hnI.left i hi).right

private theorem ac (h : Prim T u u') (hT : 0 ≤ T) : AbsolutelyContinuousOnInterval u 0 T := by
  refine ac_of_dist_le (N := fun x => ∫ v in (0 : ℝ)..x, ‖u' v‖)
    (h.int.norm.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc) ?_
  intro x hx y hy
  rw [uIcc_of_le hT] at hx hy
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  rw [dist_eq_norm, h.sub_eq hy hx, Real.dist_eq,
    intervalIntegral.integral_interval_sub_left (h.intOn h0 hx).norm (h.intOn h0 hy).norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

private theorem ae_hasDerivAt [CompleteSpace E] (h : Prim T u u') (hT : 0 ≤ T) :
    ∀ᵐ x, x ∈ Ioo 0 T → HasDerivAt u (u' x) x := by
  filter_upwards [h.int.ae_hasDerivAt_integral] with x hx hxT
  have h1 := hx (by rw [uIcc_of_le hT]; exact ⟨hxT.1.le, hxT.2.le⟩) 0 left_mem_uIcc
  have h2 := h1.const_add (u 0)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hxT.1 hxT.2] with y hy using h.eq y ⟨hy.1.le, hy.2.le⟩

/-- An absolutely continuous function with integrable a.e. derivative is a primitive. -/
private theorem of_ac [CompleteSpace E] (hT : 0 ≤ T) (hac : AbsolutelyContinuousOnInterval u 0 T)
    (hi : IntervalIntegrable u' volume 0 T)
    (hd : ∀ᵐ x, x ∈ Ioo 0 T → HasDerivAt u (u' x) x) : Prim T u u' := by
  have h1 := ofIntegral hi (0 : E)
  have h2 := h1.ac hT
  have h3 : AbsolutelyContinuousOnInterval (fun t => u t - (0 + ∫ s in (0 : ℝ)..t, u' s)) 0 T :=
    hac.sub h2
  obtain ⟨C, hC⟩ := h3.const_of_ae_hasDerivAt_zero (by
    have hne : ∀ᵐ x : ℝ, x ≠ 0 ∧ x ≠ T := by
      have := (measure_singleton (0 : ℝ) : (volume : Measure ℝ) {0} = 0)
      have h2 := (measure_singleton T : (volume : Measure ℝ) {T} = 0)
      filter_upwards [compl_mem_ae_iff.2 this, compl_mem_ae_iff.2 h2] with x h1 h2 using ⟨h1, h2⟩
    filter_upwards [hd, h1.ae_hasDerivAt hT, hne] with x hx1 hx2 hx3 hx
    rw [uIcc_of_le hT] at hx
    have hx' : x ∈ Ioo 0 T := ⟨lt_of_le_of_ne hx.1 (Ne.symm hx3.1), lt_of_le_of_ne hx.2 hx3.2⟩
    have := (hx1 hx').sub (hx2 hx')
    rw [sub_self] at this
    exact this)
  refine ⟨hi, fun t ht => ?_⟩
  have e1 := hC t (by rwa [uIcc_of_le hT])
  have e2 := hC 0 left_mem_uIcc
  simp only [zero_add, intervalIntegral.integral_same, sub_zero] at e1 e2
  rw [e2, ← e1]; abel

/-- **Chain rule** for primitives. -/
private theorem comp [CompleteSpace E] [CompleteSpace F] (h : Prim T u u') (hT : 0 ≤ T) {Ψ : E → F}
    {Ψ' : E → E →L[ℝ] F}
    (hd : ∀ x, HasFDerivAt Ψ (Ψ' x) x) (hc : Continuous Ψ')
    (hb : ∀ R : ℝ, ∃ C : ℝ, ∀ x, ‖x‖ ≤ R → ‖Ψ' x‖ ≤ C) :
    Prim T (fun t => Ψ (u t)) (fun t => Ψ' (u t) (u' t)) := by
  have hcu := h.continuousOn hT
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hcu).isBounded.exists_norm_le
  obtain ⟨C, hC⟩ := hb R
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (u 0) (hR _ ⟨0, ⟨le_rfl, hT⟩, rfl⟩))
  have hR' : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ R := fun t ht => hR _ ⟨t, ht, rfl⟩
  have hL : LipschitzOnWith (⟨C, hC0⟩ : ℝ≥0) Ψ (Metric.closedBall 0 R) := by
    refine (convex_closedBall 0 R).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun x _ => (hd x).hasFDerivWithinAt) fun x hx => ?_
    exact hC x (by simpa using hx)
  refine of_ac hT ?_ ?_ ?_
  · refine hL.comp_absolutelyContinuousOnInterval ?_ (h.ac hT)
    intro t ht
    rw [uIcc_of_le hT] at ht
    simpa using hR' t ht
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 h.int
    refine (hi.norm.const_mul C).mono' ?_ ?_
    · have h1 : AEStronglyMeasurable (fun t => Ψ' (u t)) (volume.restrict (Ioc 0 T)) :=
        (hc.comp_continuousOn (hcu.mono Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc
      exact (ContinuousLinearMap.apply ℝ F).flip.aestronglyMeasurable_comp₂ h1
          hi.aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun t ht => ?_)
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hC _ (hR' t ⟨ht.1.le, ht.2⟩)) (norm_nonneg _))
  · filter_upwards [h.ae_hasDerivAt hT] with x hx hxT
    exact (hd (u x)).comp_hasDerivAt x (hx hxT)

/-- Bilinear product rule. -/
private theorem bilin [CompleteSpace E] [CompleteSpace F] [CompleteSpace G] {w w' : ℝ → F}
    (h : Prim T u u')
    (k : Prim T w w') (hT : 0 ≤ T)
    (B : E →L[ℝ] F →L[ℝ] G) :
    Prim T (fun t => B (u t) (w t)) (fun t => B (u t) (w' t) + B (u' t) (w t)) := by
  refine (h.prod k).comp hT (Ψ := fun p : E × F => B p.1 p.2) (Ψ' := fun p => B.deriv₂ p)
    (fun p => B.hasFDerivAt_of_bilinear (hasFDerivAt_fst) (hasFDerivAt_snd) |>.congr_fderiv ?_)
    (B.deriv₂.continuous) (fun R => ⟨‖B.deriv₂‖ * |R|, fun x hx => ?_⟩)
  · ext <;> simp
  · exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left (hx.trans (le_abs_self R)) (norm_nonneg _))

private theorem innerP {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {u u' w w' : ℝ → H} (h : Prim T u u') (k : Prim T w w') (hT : 0 ≤ T) :
    Prim T (fun t => inner ℝ (u t) (w t)) (fun t => inner ℝ (u t) (w' t) + inner ℝ (u' t) (w t)) :=
        by
  exact h.bilin k hT (innerSL ℝ)

private theorem normSq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {u u' : ℝ → H} (h : Prim T u u') (hT : 0 ≤ T) :
    Prim T (fun t => ‖u t‖ ^ 2) (fun t => 2 * inner ℝ (u t) (u' t)) := by
  have := h.innerP h hT
  simp only [real_inner_self_eq_norm_sq] at this
  refine this.congr_deriv (.of_forall fun t => ?_) hT
  rw [real_inner_comm (u t) (u' t)]; ring

private theorem smul [CompleteSpace E] {θ θ' : ℝ → ℝ} (k : Prim T θ θ') (h : Prim T u u')
    (hT : 0 ≤ T) :
    Prim T (fun t => θ t • u t) (fun t => θ t • u' t + θ' t • u t) := by
  simpa using k.bilin h hT (ContinuousLinearMap.lsmul ℝ ℝ)

private theorem reverse (h : Prim T u u') {S : ℝ} (hS : S ∈ Icc 0 T) :
    Prim S (fun t => u (S - t)) (fun t => - u' (S - t)) := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hS.1.trans hS.2⟩
  have hi : IntervalIntegrable u' volume S 0 := h.intOn hS h0
  refine ⟨?_, fun t ht => ?_⟩
  · have := (hi.comp_sub_left S).neg
    simpa [Pi.neg_def] using this
  · have h1 : S - t ∈ Icc 0 T := ⟨by linarith [ht.2], by linarith [ht.1, hS.2]⟩
    simp only [sub_zero, intervalIntegral.integral_neg]
    rw [intervalIntegral.integral_comp_sub_left (fun s => u' s) S, sub_zero,
      ← h.sub_eq h1 hS]
    abel

private theorem shift (h : Prim T u u') {a : ℝ} (ha : a ∈ Icc 0 T) :
    Prim (T - a) (fun t => u (t + a)) (fun t => u' (t + a)) := by
  have hTT : T ∈ Icc 0 T := ⟨ha.1.trans ha.2, le_rfl⟩
  refine ⟨?_, fun t ht => ?_⟩
  · have := (h.intOn ha hTT).comp_add_right a
    simpa using this
  · have h1 : t + a ∈ Icc 0 T := ⟨by linarith [ht.1, ha.1], by linarith [ht.2]⟩
    simp only [zero_add]
    rw [intervalIntegral.integral_comp_add_right (fun s => u' s) a, zero_add, ← h.sub_eq ha h1]
    abel

private theorem le_of_deriv_le {y y' z z' : ℝ → ℝ} (h : Prim T y y') (k : Prim T z z')
    (hle : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), y' t ≤ z' t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    y t - y 0 ≤ z t - z 0 := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  rw [h.sub_eq h0 ht, k.sub_eq h0 ht]
  refine intervalIntegral.integral_mono_ae_restrict ht.1 (h.intOn h0 ht) (k.intOn h0 ht) ?_
  have h1 := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hle
  exact (ae_restrict_congr_set Ioc_ae_eq_Icc).1 h1

/-- **Gronwall inequality** for primitives. -/
private theorem gronwall {y y' : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : Prim T y y')
    (hT : 0 ≤ T)
    (hle : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), y' t ≤ b * y t + a) {t : ℝ} (ht : t ∈ Icc 0 T) :
    y t ≤ Real.exp (b * t) * (y 0 + a * t) := by
  have he : Prim T (fun t => Real.exp (-b * t)) (fun t => Real.exp (-b * t) * (-b)) := by
    refine ((Prim.id T).comp hT (Ψ := fun x => Real.exp (-b * x))
      (Ψ' := fun x => (Real.exp (-b * x) * (-b)) • (1 : ℝ →L[ℝ] ℝ)) ?_ (by fun_prop) ?_).congr_deriv
      (.of_forall fun t => by simp) hT
    · intro x
      have h1 : HasDerivAt (fun x : ℝ => -b * x) (-b) x :=
          by simpa using (hasDerivAt_id x).const_mul (-b)
      have := h1.exp.hasFDerivAt
      convert! this using 1
      ext; simp
    · intro R
      refine ⟨Real.exp (b * |R|) * b, fun x hx => ?_⟩
      rw [norm_smul]
      simp only [norm_one, mul_one, norm_mul, norm_neg, Real.norm_eq_abs, abs_of_nonneg hb,
        Real.abs_exp]
      have h2 : |x| ≤ |R| := (Real.norm_eq_abs x ▸ hx).trans (le_abs_self R)
      have h3 : -x ≤ |R| := (neg_le_abs x).trans h2
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hb
      nlinarith [mul_le_mul_of_nonneg_left h3 hb]
  have h1 := he.smul h hT
  have h2 := h1.le_of_deriv_le ((Prim.id T).const_smul a) (by
    filter_upwards [hle, ae_restrict_mem measurableSet_Ioc] with s hs hsT
    simp only [smul_eq_mul, mul_one]
    have e0 := Real.exp_pos (-b * s)
    have e1 : Real.exp (-b * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hsT.1])
    nlinarith) ht
  simp only [smul_eq_mul, mul_zero, Real.exp_zero, one_mul, sub_zero] at h2
  have e0 := Real.exp_pos (b * t)
  have e2 : Real.exp (b * t) * Real.exp (-b * t) = 1 := by rw [← Real.exp_add]; simp
  calc y t = Real.exp (b * t) * (Real.exp (-b * t) * y t) := by rw [← mul_assoc, e2, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) e0.le

end Prim

end

/-! ### Graphs of nonnegative self-adjoint operators and Yosida approximation -/

section

open MeasureTheory Set Filter
open scoped Topology NNReal RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem integrable_inner_L2 {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → H}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun t => ⟪f t, g t⟫) μ :=
  (hf.norm.integrable_mul hg.norm).mono' (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (.of_forall fun _ => norm_inner_le_norm _ _)

/-- The graph `𝒢` of a nonnegative self-adjoint operator. -/
private structure SA (𝒢 : Submodule ℝ (H × H)) : Prop where
  symm : ∀ a ∈ 𝒢, ∀ b ∈ 𝒢, ⟪a.2, b.1⟫ = ⟪a.1, b.2⟫
  nonneg : ∀ a ∈ 𝒢, 0 ≤ ⟪a.2, a.1⟫
  surj : ∀ ε : ℝ, 0 < ε → ∀ f : H, ∃ z, (f - ε • z, z) ∈ 𝒢
  dense : Dense {u : H | ∃ z, (u, z) ∈ 𝒢}

/-- The Yosida approximation of parameter `ε` as a relation; `ε = 0` gives `𝒢`. -/
private def yG (𝒢 : Submodule ℝ (H × H)) (ε : ℝ) (u z : H) : Prop := (u - ε • z, z) ∈ 𝒢

namespace SA

variable {𝒢 : Submodule ℝ (H × H)} (h𝒢 : SA 𝒢)
include h𝒢

private theorem yG_symm {ε : ℝ} {u z v w : H} (h : yG 𝒢 ε u z) (k : yG 𝒢 ε v w) : ⟪z, v⟫ = ⟪u, w⟫ :=
    by
  have := h𝒢.symm _ h _ k
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real] at this
  linarith

private theorem yG_nonneg {ε : ℝ} {u z : H} (h : yG 𝒢 ε u z) : ε * ‖z‖ ^ 2 ≤ ⟪z, u⟫ := by
  have := h𝒢.nonneg _ h
  simp only [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] at this
  linarith

private theorem yG_nonneg' {ε : ℝ} (hε : 0 ≤ ε) {u z : H} (h : yG 𝒢 ε u z) : 0 ≤ ⟪z, u⟫ :=
  (by positivity : (0 : ℝ) ≤ ε * ‖z‖ ^ 2).trans (h𝒢.yG_nonneg h)

omit h𝒢 in
private theorem yG_sub {ε : ℝ} {u z v w : H} (h : yG 𝒢 ε u z) (k : yG 𝒢 ε v w) :
    yG 𝒢 ε (u - v) (z - w) := by
  have := 𝒢.sub_mem h k
  simp only [Prod.mk_sub_mk] at this
  unfold yG
  convert this using 2
  rw [smul_sub]; abel

omit h𝒢 in
private theorem yG_add {ε : ℝ} {u z v w : H} (h : yG 𝒢 ε u z) (k : yG 𝒢 ε v w) :
    yG 𝒢 ε (u + v) (z + w) := by
  have := 𝒢.add_mem h k
  simp only [Prod.mk_add_mk] at this
  unfold yG
  convert this using 2
  rw [smul_add]; abel

omit h𝒢 in
private theorem yG_smul {ε : ℝ} {u z : H} (a : ℝ) (h : yG 𝒢 ε u z) : yG 𝒢 ε (a • u) (a • z) := by
  have := 𝒢.smul_mem a h
  simp only [Prod.smul_mk] at this
  unfold yG
  convert this using 2
  rw [smul_sub, smul_comm]

private theorem norm_le {ε : ℝ} (hε : 0 < ε) {u z : H} (h : yG 𝒢 ε u z) : ‖z‖ ≤ ε⁻¹ * ‖u‖ := by
  have h1 := h𝒢.yG_nonneg h
  have h2 := real_inner_le_norm z u
  rcases eq_or_ne ‖z‖ 0 with h0 | h0
  · rw [h0]; positivity
  · have h3 : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have h4 : ε * ‖z‖ ≤ ‖u‖ := by
      refine le_of_mul_le_mul_left ?_ h3
      nlinarith
    rw [inv_mul_eq_div, le_div_iff₀ hε]; linarith

private theorem yG_unique {ε : ℝ} (hε : 0 < ε) {u z w : H} (h : yG 𝒢 ε u z) (k : yG 𝒢 ε u w) : z =
    w := by
  have := h𝒢.norm_le hε (yG_sub h k)
  rw [sub_self, norm_zero, mul_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- The Yosida approximation as a continuous linear map. -/
private noncomputable def yos {ε : ℝ} (hε : 0 < ε) : H →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun f => (h𝒢.surj ε hε f).choose
      map_add' := fun f g => h𝒢.yG_unique hε (h𝒢.surj ε hε (f + g)).choose_spec
        (yG_add (h𝒢.surj ε hε f).choose_spec (h𝒢.surj ε hε g).choose_spec)
      map_smul' := fun a f => h𝒢.yG_unique hε (h𝒢.surj ε hε (a • f)).choose_spec
        (yG_smul a (h𝒢.surj ε hε f).choose_spec) } ε⁻¹
    fun f => h𝒢.norm_le hε (h𝒢.surj ε hε f).choose_spec

private theorem yos_spec {ε : ℝ} (hε : 0 < ε) (f : H) : yG 𝒢 ε f (h𝒢.yos hε f) :=
  (h𝒢.surj ε hε f).choose_spec

private theorem mem_iff {u z : H} : (u, z) ∈ 𝒢 ↔ ∀ b ∈ 𝒢, ⟪z, b.1⟫ = ⟪u, b.2⟫ := by
  refine ⟨fun h b hb => h𝒢.symm _ h _ hb, fun h => ?_⟩
  obtain ⟨z', hz'⟩ := h𝒢.surj 1 one_pos (u + z)
  rw [one_smul] at hz'
  have key : ∀ b ∈ 𝒢, ⟪z - z', b.1 + b.2⟫ = 0 := fun b hb => by
    have h1 := h b hb
    have h2 := h𝒢.symm _ hz' _ hb
    simp only [inner_add_left, inner_sub_left, inner_add_right] at h2 ⊢
    linarith
  obtain ⟨w, hw⟩ := h𝒢.surj 1 one_pos (z - z')
  have h3 := key _ hw
  simp only [one_smul, sub_add_cancel, inner_self_eq_zero] at h3
  have h4 : z = z' := sub_eq_zero.1 h3
  subst h4
  simpa using hz'

private theorem yos_norm_le {ε : ℝ} (hε : 0 < ε) {u z : H} (h : (u, z) ∈ 𝒢) : ‖h𝒢.yos hε u‖ ≤ ‖z‖ :=
    by
  set w := h𝒢.yos hε u
  have h1 : (u - ε • w, w) ∈ 𝒢 := h𝒢.yos_spec hε u
  have h2 := h𝒢.nonneg _ (𝒢.sub_mem h h1)
  simp only [Prod.mk_sub_mk, sub_sub_cancel, inner_smul_right, inner_sub_left,
    real_inner_self_eq_norm_sq] at h2
  have h3 := real_inner_le_norm z w
  have h4 : ‖w‖ ^ 2 ≤ ‖z‖ * ‖w‖ := by
    have : 0 ≤ ⟪z, w⟫ - ‖w‖ ^ 2 := by
      by_contra hcon
      push Not at hcon
      nlinarith
    linarith
  rcases eq_or_ne ‖w‖ 0 with h0 | h0
  · rw [h0]; positivity
  · have : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- The resolvent `f ↦ f - ε A_ε f` is a contraction. -/
private theorem res_norm_le {ε : ℝ} (hε : 0 < ε) (u : H) : ‖u - ε • h𝒢.yos hε u‖ ≤ ‖u‖ := by
  set w := h𝒢.yos hε u
  have h1 : (u - ε • w, w) ∈ 𝒢 := h𝒢.yos_spec hε u
  have h2 := h𝒢.nonneg _ h1
  simp only at h2
  have h3 : ‖u‖ ^ 2 = ‖u - ε • w‖ ^ 2 + 2 * (ε * ⟪w, u - ε • w⟫) + ε ^ 2 * ‖w‖ ^ 2 := by
    have : u = (u - ε • w) + ε • w := by abel
    conv_lhs => rw [this]
    rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_comm]
  have h4 : ‖u - ε • w‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [h3]; nlinarith [mul_nonneg hε.le h2, mul_nonneg (sq_nonneg ε) (sq_nonneg ‖w‖)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h4

/-- `R_ε z → z`. -/
private theorem res_tendsto {e : ℕ → ℝ} (he : ∀ n, 0 < e n) (h0 : Tendsto e atTop (𝓝 0)) (z : H) :
    Tendsto (fun n => z - e n • h𝒢.yos (he n) z) atTop (𝓝 z) := by
  rw [Metric.tendsto_atTop]
  intro r hr
  obtain ⟨u, hu, ⟨w, hw⟩⟩ := Metric.dense_iff.1 h𝒢.dense z (r / 3) (by positivity)
  have hw' : Tendsto (fun n => e n * (‖w‖ + 1)) atTop (𝓝 0) := by simpa using h0.mul_const (‖w‖ + 1)
  obtain ⟨N, hN⟩ :=
      (hw'.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < r / 3))).exists_forall_of_atTop
  refine ⟨N, fun n hn => ?_⟩
  have h1 := h𝒢.res_norm_le (he n) (z - u)
  have h2 := h𝒢.yos_norm_le (he n) hw
  rw [Metric.mem_ball, dist_eq_norm, ← norm_neg, neg_sub] at hu
  have h3 : z - e n • h𝒢.yos (he n) z - z =
      ((z - u) - e n • h𝒢.yos (he n) (z - u)) - (z - u) - e n • h𝒢.yos (he n) u := by
    rw [map_sub, smul_sub]; abel
  rw [dist_eq_norm, h3]
  have h4 : ‖e n • h𝒢.yos (he n) u‖ < r / 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (he n)]
    refine lt_of_le_of_lt ?_ (hN n hn)
    exact mul_le_mul_of_nonneg_left (h2.trans (by linarith)) (he n).le
  calc _ ≤ ‖(z - u) - e n • h𝒢.yos (he n) (z - u)‖ + ‖z - u‖ + ‖e n • h𝒢.yos (he n) u‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ < r := by linarith

/-- `A_ε u → z` for `(u, z)` in the graph. -/
private theorem yos_tendsto {e : ℕ → ℝ} (he : ∀ n, 0 < e n) (h0 : Tendsto e atTop (𝓝 0)) {u z : H}
    (h : (u, z) ∈ 𝒢) : Tendsto (fun n => h𝒢.yos (he n) u) atTop (𝓝 z) := by
  refine (h𝒢.res_tendsto he h0 z).congr fun n => ?_
  set w := h𝒢.yos (he n) u with hw
  have h1 : (u - e n • w, w) ∈ 𝒢 := h𝒢.yos_spec (he n) u
  have h2 := 𝒢.smul_mem (e n)⁻¹ (𝒢.sub_mem h h1)
  simp only [Prod.mk_sub_mk, sub_sub_cancel, Prod.smul_mk, smul_smul,
    inv_mul_cancel₀ (he n).ne', one_smul] at h2
  have h3 : yG 𝒢 (e n) z ((e n)⁻¹ • (z - w)) := by
    unfold yG
    rw [smul_smul, mul_inv_cancel₀ (he n).ne', one_smul, sub_sub_cancel]
    exact h2
  rw [h𝒢.yG_unique (he n) (h𝒢.yos_spec (he n) z) h3, smul_smul, mul_inv_cancel₀ (he n).ne',
    one_smul, sub_sub_cancel]

private theorem yos_symm {ε : ℝ} (hε : 0 < ε) (u v : H) : ⟪h𝒢.yos hε u, v⟫ = ⟪u, h𝒢.yos hε v⟫ :=
  h𝒢.yG_symm (h𝒢.yos_spec hε u) (h𝒢.yos_spec hε v)

/-- The energy `⟪A_ε u, u⟫` as a primitive, for `ε > 0`. -/
private theorem energy_yos [CompleteSpace H] {T : ℝ} (hT : 0 ≤ T) {ε : ℝ} (hε : 0 < ε) {u u' : ℝ →
    H}
    (h : Prim T u u') :
    Prim T (fun t => ⟪h𝒢.yos hε (u t), u t⟫) (fun t => 2 * ⟪h𝒢.yos hε (u t), u' t⟫) := by
  refine ((h.clm (h𝒢.yos hε)).innerP h hT).congr_deriv (.of_forall fun t => ?_) hT
  rw [h𝒢.yos_symm hε (u' t) (u t), real_inner_comm (h𝒢.yos hε (u t)) (u' t)]; ring

/-- Energy bookkeeping for a curve in the graph of `A_ε`, `ε ≥ 0`: the quadratic form along the
curve is dominated by a nonnegative primitive with derivative `2 ⟪z, u'⟫`. -/
private theorem energy [CompleteSpace H] {T : ℝ} (hT : 0 ≤ T) {ε : ℝ} (hε : 0 ≤ ε) {u u' z : ℝ → H}
    (h : Prim T u u')
    (hu' : MemLp u' 2 (volume.restrict (Ioc 0 T))) (hz : MemLp z 2 (volume.restrict (Ioc 0 T)))
    (hG : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), yG 𝒢 ε (u t) (z t)) {Q : ℝ}
    (hQ : ∀ (δ : ℝ) (hδ : 0 < δ), ⟪h𝒢.yos hδ (u 0), u 0⟫ ≤ Q) :
    ∃ q : ℝ → ℝ, Prim T q (fun t => 2 * ⟪z t, u' t⟫) ∧ q 0 ≤ Q ∧ (∀ t ∈ Icc 0 T, 0 ≤ q t) ∧
      ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ⟪z t, u t⟫ ≤ q t := by
  rcases hε.eq_or_lt with rfl | hε
  · have hi : IntervalIntegrable (fun t => 2 * ⟪z t, u' t⟫) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
      exact (integrable_inner_L2 hz hu').const_mul 2
    have hP := Prim.ofIntegral hi Q
    simp only [yG, zero_smul, sub_zero] at hG
    let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have he : ∀ n, 0 < e n := fun n => by positivity
    have he0 : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hcu := h.continuousOn hT
    -- the limit of the Yosida energies
    have hlim : ∀ t ∈ Icc 0 T, Tendsto (fun n => ∫ s in (0 : ℝ)..t, 2 * ⟪h𝒢.yos (he n) (u s), u' s⟫)
        atTop (𝓝 (∫ s in (0 : ℝ)..t, 2 * ⟪z s, u' s⟫)) := by
      intro t ht
      have hsub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
      have hGt := ae_restrict_of_ae_restrict_of_subset hsub hG
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun s => 2 * (‖z s‖ * ‖u' s‖)) (.of_forall fun n => ?_) (.of_forall fun n => ?_) ?_ ?_
      · rw [uIoc_of_le ht.1]
        have h1 : AEStronglyMeasurable (fun s => h𝒢.yos (he n) (u s)) (volume.restrict (Ioc 0 t)) :=
          ((h𝒢.yos (he n)).continuous.comp_continuousOn
            (hcu.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)))).aestronglyMeasurable
            measurableSet_Ioc
        exact (h1.inner (hu'.aestronglyMeasurable.mono_measure
            (Measure.restrict_mono hsub le_rfl))).const_mul 2
      · rw [uIoc_of_le ht.1, ← ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [hGt] with s hs
        rw [norm_mul, Real.norm_eq_abs, abs_two]
        have := h𝒢.yos_norm_le (he n) hs
        exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right this (norm_nonneg _))) zero_le_two
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
        exact ((hz.norm.integrable_mul hu'.norm).const_mul 2).mono_measure
          (Measure.restrict_mono hsub le_rfl)
      · rw [uIoc_of_le ht.1, ← ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [hGt] with s hs
        exact ((h𝒢.yos_tendsto he he0 hs).inner tendsto_const_nhds).const_mul 2
    have hbd : ∀ t ∈ Icc 0 T, ∀ n, ⟪h𝒢.yos (he n) (u t), u t⟫ ≤
        Q + ∫ s in (0 : ℝ)..t, 2 * ⟪h𝒢.yos (he n) (u s), u' s⟫ := by
      intro t ht n
      have := (h𝒢.energy_yos hT (he n) h).eq t ht
      rw [this]
      linarith [hQ (e n) (he n)]
    refine ⟨_, hP, by simp, fun t ht => ?_, ?_⟩
    · refine ge_of_tendsto' ((hlim t ht).const_add Q) fun n => ?_
      refine le_trans ?_ (hbd t ht n)
      exact h𝒢.yG_nonneg' (he n).le (h𝒢.yos_spec (he n) (u t))
    · filter_upwards [hG, ae_restrict_mem measurableSet_Ioc] with t htG ht
      have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
      exact le_of_tendsto_of_tendsto' ((h𝒢.yos_tendsto he he0 htG).inner tendsto_const_nhds)
        ((hlim t ht').const_add Q) (hbd t ht')
  · have h1 : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), h𝒢.yos hε (u t) = z t := by
      filter_upwards [hG] with t ht
      exact h𝒢.yG_unique hε (h𝒢.yos_spec hε (u t)) ht
    refine ⟨_, (h𝒢.energy_yos hT hε h).congr_deriv ?_ hT, hQ ε hε, fun t _ => ?_, ?_⟩
    · filter_upwards [h1] with t ht
      rw [ht]
    · exact h𝒢.yG_nonneg' hε.le (h𝒢.yos_spec hε (u t))
    · filter_upwards [h1] with t ht
      rw [ht]

end SA

end

/-! ### The nonlinearity, the abstract system and its pointwise energy inequality -/

section

open MeasureTheory Set Filter
open scoped Topology NNReal RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The nonlinearity `f` with potential `Φ`: semiconvex, Lipschitz and compatible with `𝒢`. -/
private structure Pot (𝒢 : Submodule ℝ (H × H)) (f : H → H) (Φ : H → ℝ) (c : ℝ) : Prop where
  c_nonneg : 0 ≤ c
  lip : ∃ K : ℝ≥0, LipschitzWith K f
  sub : ∀ a b, ⟪f a, b - a⟫ - c / 2 * ‖b - a‖ ^ 2 ≤ Φ b - Φ a
  zero : Φ 0 = 0
  graph : ∀ a ∈ 𝒢, -(c * ⟪a.2, a.1⟫) ≤ ⟪a.2, f a.1⟫

namespace Pot

variable {𝒢 : Submodule ℝ (H × H)} {f : H → H} {Φ : H → ℝ} {c : ℝ} (hf : Pot 𝒢 f Φ c)
include hf

private theorem mono (a b : H) : -(c * ‖a - b‖ ^ 2) ≤ ⟪f a - f b, a - b⟫ := by
  have h1 := hf.sub a b
  have h2 := hf.sub b a
  rw [norm_sub_rev b a] at h1
  have h3 : ⟪f a, b - a⟫ = - ⟪f a, a - b⟫ := by rw [← inner_neg_right, neg_sub]
  rw [h3] at h1
  rw [inner_sub_left]
  linarith

private theorem yG_graph {ε : ℝ} (hε : 0 ≤ ε) {u z : H} (h : yG 𝒢 ε u z) : -(c * ⟪z, u⟫) ≤
    ⟪z, f u⟫ := by
  have h1 := hf.graph _ h
  simp only at h1
  rcases hε.eq_or_lt with rfl | hε
  · simpa using h1
  have h2 := hf.mono u (u - ε • z)
  rw [sub_sub_cancel, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    inner_sub_left] at h2
  have h3 : -(c * (ε * ‖z‖ ^ 2)) ≤ ⟪f u, z⟫ - ⟪f (u - ε • z), z⟫ := by
    refine le_of_mul_le_mul_left ?_ hε
    linarith
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] at h1
  rw [real_inner_comm z (f u), real_inner_comm z (f _)] at h3
  linarith

private theorem hasFDerivAt (u : H) : HasFDerivAt Φ (innerSL ℝ (f u)) u := by
  obtain ⟨K, hK⟩ := hf.lip
  refine .of_isLittleO ((Asymptotics.isBigO_iff.2 ⟨(K : ℝ) + c / 2, .of_forall fun v =>
      ?_⟩).trans_isLittleO
    (Asymptotics.isLittleO_norm_pow_id one_lt_two |>.comp_tendsto
      (show Tendsto (fun v => v - u) (𝓝 u) (𝓝 0) by
        simpa using (tendsto_id (x := 𝓝 u)).sub_const u)))
  · have h1 := hf.sub u v
    have h2 := hf.sub v u
    have h3 : ⟪f v, u - v⟫ = - ⟪f v, v - u⟫ := by rw [← inner_neg_right, neg_sub]
    rw [h3, norm_sub_rev u v] at h2
    have h4 : ⟪f v - f u, v - u⟫ ≤ K * ‖v - u‖ ^ 2 := by
      refine (real_inner_le_norm _ _).trans ?_
      have := hK.dist_le_mul v u
      rw [dist_eq_norm, dist_eq_norm] at this
      nlinarith [norm_nonneg (v - u)]
    rw [inner_sub_left] at h4
    have hc := hf.c_nonneg
    have hK0 : (0 : ℝ) ≤ K := K.2
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_pow, abs_norm, innerSL_apply_apply]
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hK0 (sq_nonneg ‖v - u‖)]

private theorem prim [CompleteSpace H] {T : ℝ} (hT : 0 ≤ T) {u u' : ℝ → H} (h : Prim T u u') :
    Prim T (fun t => Φ (u t)) (fun t => ⟪f (u t), u' t⟫) := by
  obtain ⟨K, hK⟩ := hf.lip
  refine h.comp hT (Ψ' := fun u => innerSL ℝ (f u)) hf.hasFDerivAt
      ((innerSL ℝ).continuous.comp hK.continuous)
    fun R => ⟨K * |R| + ‖f 0‖, fun x hx => ?_⟩
  rw [innerSL_apply_norm]
  have h1 := hK.dist_le_mul x 0
  rw [dist_eq_norm, dist_zero_right] at h1
  have h2 : ‖f x‖ ≤ ‖f x - f 0‖ + ‖f 0‖ := by simpa using norm_add_le (f x - f 0) (f 0)
  have h3 : (K : ℝ) * ‖x‖ ≤ K * |R| := mul_le_mul_of_nonneg_left (hx.trans (le_abs_self R)) K.2
  linarith

end Pot

/-- A curve in the graph of `A_ε` with square-integrable derivative. -/
private structure Traj (𝒢 : Submodule ℝ (H × H)) (ε T : ℝ) (u u' z : ℝ → H) : Prop where
  prim : Prim T u u'
  du : MemLp u' 2 (volume.restrict (Ioc 0 T))
  dz : MemLp z 2 (volume.restrict (Ioc 0 T))
  graph : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), yG 𝒢 ε (u t) (z t)

/-- The abstract tumour system. -/
private structure Sys (𝒢 : Submodule ℝ (H × H)) (ε T α β χ : ℝ) (f : H → H)
    (μ μ' zμ φ φ' zφ σ σ' zσ n₁ n₂ : ℝ → H) : Prop where
  hμ : Traj 𝒢 ε T μ μ' zμ
  hφ : Traj 𝒢 ε T φ φ' zφ
  hσ : Traj 𝒢 ε T σ σ' zσ
  hn₁ : MemLp n₁ 2 (volume.restrict (Ioc 0 T))
  hn₂ : MemLp n₂ 2 (volume.restrict (Ioc 0 T))
  e1 : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), α • μ' t + φ' t + zμ t = n₁ t
  e2 : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), β • φ' t + zφ t + f (φ t) = μ t + χ • σ t
  e3 : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), σ' t + zσ t = χ • zφ t + n₂ t

/-- Linear growth of the source terms. -/
private def Grow (T C₀ : ℝ) (μ φ σ n₁ n₂ : ℝ → H) : Prop :=
  ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖n₁ t‖ ≤ C₀ * (1 + ‖μ t‖ + ‖φ t‖ + ‖σ t‖) ∧
    ‖n₂ t‖ ≤ C₀ * (1 + ‖μ t‖ + ‖φ t‖ + ‖σ t‖)

private theorem sq_sum4_le (a b d : ℝ) : (1 + a + b + d) ^ 2 ≤ 4 * (1 + a ^ 2 + b ^ 2 + d ^ 2) := by
  linarith [sq_nonneg (1 - a), sq_nonneg (1 - b), sq_nonneg (1 - d), sq_nonneg (a - b),
    sq_nonneg (a - d), sq_nonneg (b - d)]

private theorem inner_le_half (a b : H) : ⟪a, b⟫ ≤ 1 / 2 * ‖a‖ ^ 2 + 1 / 2 * ‖b‖ ^ 2 := by
  have := real_inner_le_norm a b
  linarith [sq_nonneg (‖a‖ - ‖b‖)]

private theorem cross_le {χ c P : ℝ} (hc : 0 ≤ c) {zp p s : H} (hpP : ‖p‖ ≤ P) (hsP : ‖s‖ ≤ P) :
    2 * χ * ⟪zp, s⟫ + c * ⟪zp, p⟫ ≤ 1 / 2 * ‖zp‖ ^ 2 + 1 / 2 * (2 * |χ| + c) ^ 2 * P ^ 2 := by
  have e : 2 * χ * ⟪zp, s⟫ + c * ⟪zp, p⟫ = ⟪zp, (2 * χ) • s + c • p⟫ := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
  have n : ‖(2 * χ) • s + c • p‖ ≤ (2 * |χ| + c) * P := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_two,
      abs_of_nonneg hc, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hsP (by positivity))
      (mul_le_mul_of_nonneg_left hpP hc)
  have n2 := pow_le_pow_left₀ (norm_nonneg _) n 2
  rw [mul_pow] at n2
  rw [e]
  linarith [inner_le_half zp ((2 * χ) • s + c • p)]

/-- The pointwise energy inequality. -/
private theorem energy_pt {α β χ c C₀ M₀ : ℝ} (hα : 0 < α) (hc : 0 ≤ c) (hC₀ : 0 ≤ C₀) (hM₀ : 0 ≤
    M₀)
    {m p s m' p' s' zm zp zs n1 n2 fp f0 : H}
    (e1 : α • m' + p' + zm = n1) (e2 : β • p' + zp + fp = m + χ • s) (e3 : s' + zs = χ • zp + n2)
    (hn1 : ‖n1‖ ≤ C₀ * (1 + ‖m‖ + ‖p‖ + ‖s‖)) (hn2 : ‖n2‖ ≤ C₀ * (1 + ‖m‖ + ‖p‖ + ‖s‖))
    (hzp : 0 ≤ ⟪zp, p⟫) (hzs : 0 ≤ ⟪zs, s⟫) (hzm : 0 ≤ ⟪zm, m⟫) (hsym : ⟪zm, p⟫ = ⟪m, zp⟫)
    (hfz : -(c * ⟪zp, p⟫) ≤ ⟪zp, fp⟫) (hf0 : -(c * ‖p‖ ^ 2) ≤ ⟪fp - f0, p⟫) (h0 : ‖f0‖ ≤ M₀) :
    β * ⟪zp, p'⟫ + β * ⟪p, p'⟫ + ⟪s, s'⟫ + ⟪α • m + p, α • m' + p'⟫ + 1 / 2 * ‖zp‖ ^ 2 ≤
      4 * (1 / 2 * (2 * |χ| + c) ^ 2 + α⁻¹ + |χ| + c + M₀ + 2 * C₀ * (1 + α⁻¹)) *
        (1 + ‖p‖ ^ 2 + ‖s‖ ^ 2 + ‖α • m + p‖ ^ 2) := by
  have a1 := congrArg (fun v => ⟪zp, v⟫) e2
  have a2 := congrArg (fun v => ⟪p, v⟫) e2
  have a3 := congrArg (fun v => ⟪s, v⟫) e3
  have a4 := congrArg (fun v => ⟪α • m + p, v⟫) e1
  obtain ⟨w, hw⟩ : ∃ w, w = α • m + p := ⟨_, rfl⟩
  rw [← hw] at a4 ⊢
  have a5 : ⟪w, zm⟫ = α * ⟪zm, m⟫ + ⟪m, zp⟫ := by
    rw [hw, inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_comm zm m, ← hsym,
      real_inner_comm zm p]
  simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at a1 a2 a3 a4
  have ew : ⟪w, α • m' + p'⟫ = α * ⟪w, m'⟫ + ⟪w, p'⟫ := by rw [inner_add_right, inner_smul_right]
  rw [ew]
  have c1 : ⟪m, zp⟫ = ⟪zp, m⟫ := real_inner_comm _ _
  have c2 : ⟪p, zp⟫ = ⟪zp, p⟫ := real_inner_comm _ _
  have c3 : ⟪s, zs⟫ = ⟪zs, s⟫ := real_inner_comm _ _
  have c4 : ⟪s, zp⟫ = ⟪zp, s⟫ := real_inner_comm _ _
  have c5 : ⟪fp - f0, p⟫ = ⟪p, fp⟫ - ⟪f0, p⟫ := by rw [inner_sub_left, real_inner_comm]
  rw [c5] at hf0
  -- sizes
  obtain ⟨P, hP⟩ : ∃ P, P = 1 + ‖p‖ + ‖s‖ + ‖w‖ := ⟨_, rfl⟩
  have np := norm_nonneg p
  have ns := norm_nonneg s
  have nw := norm_nonneg w
  have nm := norm_nonneg m
  have hαi : 0 < α⁻¹ := inv_pos.2 hα
  have hP1 : 1 ≤ P := by linarith
  have hpP : ‖p‖ ≤ P := by linarith
  have hsP : ‖s‖ ≤ P := by linarith
  have hwP : ‖w‖ ≤ P := by linarith
  have hmP : ‖m‖ ≤ α⁻¹ * P := by
    have : m = α⁻¹ • (w - p) :=
        by rw [hw, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hαi]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith)) hαi.le
  have hP2 : P ^ 2 ≤ 4 * (1 + ‖p‖ ^ 2 + ‖s‖ ^ 2 + ‖w‖ ^ 2) := by
    rw [hP]; exact sq_sum4_le _ _ _
  have hN : 1 + ‖m‖ + ‖p‖ + ‖s‖ ≤ (1 + α⁻¹) * P := by linarith
  -- the individual terms
  have t1 : 2 * χ * ⟪zp, s⟫ + c * ⟪zp, p⟫ ≤ 1 / 2 * ‖zp‖ ^ 2 + 1 / 2 * (2 * |χ| + c) ^ 2 * P ^ 2 :=
    cross_le hc hpP hsP
  have PP : 0 ≤ P := by linarith
  have t2 : ⟪p, m⟫ ≤ α⁻¹ * P ^ 2 := by
    refine (real_inner_le_norm _ _).trans ((mul_le_mul hpP hmP nm PP).trans (le_of_eq (by ring)))
  have t3 : χ * ⟪p, s⟫ ≤ |χ| * P ^ 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg χ)
    exact (mul_le_mul hpP hsP ns PP).trans (le_of_eq (by ring))
  have t4 : c * ‖p‖ ^ 2 ≤ c * P ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ np hpP 2) hc
  have t5 : - ⟪f0, p⟫ ≤ M₀ * P ^ 2 := by
    refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    refine (mul_le_mul h0 hpP np hM₀).trans (mul_le_mul_of_nonneg_left
      (by rw [sq]; exact le_mul_of_one_le_left PP hP1) hM₀)
  have t6 : ⟪s, n2⟫ ≤ C₀ * (1 + α⁻¹) * P ^ 2 := by
    refine (real_inner_le_norm _ _).trans ?_
    refine (mul_le_mul hsP (hn2.trans (mul_le_mul_of_nonneg_left hN hC₀)) (norm_nonneg _) PP).trans
      (le_of_eq (by ring))
  have t7 : ⟪w, n1⟫ ≤ C₀ * (1 + α⁻¹) * P ^ 2 := by
    refine (real_inner_le_norm _ _).trans ?_
    refine (mul_le_mul hwP (hn1.trans (mul_le_mul_of_nonneg_left hN hC₀)) (norm_nonneg _) PP).trans
      (le_of_eq (by ring))
  have hb : 0 ≤ 1 / 2 * (2 * |χ| + c) ^ 2 + α⁻¹ + |χ| + c + M₀ + 2 * C₀ * (1 + α⁻¹) := by positivity
  have t8 := mul_le_mul_of_nonneg_left hP2 hb
  have t9 : 0 ≤ α * ⟪zm, m⟫ := mul_nonneg hα.le hzm
  rw [a5] at a4
  rw [c2] at a2
  rw [c3, c4] at a3
  linarith

end

/-! ### Square-integrable curves -/

section

open MeasureTheory Set Filter
open scoped Topology NNReal RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
private theorem intSq {T : ℝ} (hT : 0 ≤ T) {f : ℝ → H}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 T))) :
    IntervalIntegrable (fun t => ‖f t‖ ^ 2) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  exact hf.integrable_norm_pow two_ne_zero

private theorem int_mono_ae {T : ℝ} (hT : 0 ≤ T) {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0
    T)
    (hg : IntervalIntegrable g volume 0 T) (h : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), f t ≤ g t) :
    ∫ t in (0 : ℝ)..T, f t ≤ ∫ t in (0 : ℝ)..T, g t :=
  intervalIntegral.integral_mono_ae_restrict hT hf hg
    ((ae_restrict_congr_set Ioc_ae_eq_Icc).1 h)

omit [InnerProductSpace ℝ H] in
private theorem intSq_add_le {T : ℝ} (hT : 0 ≤ T) {f g : ℝ → H}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 T)))
    (hg : MemLp g 2 (volume.restrict (Ioc 0 T))) :
    ∫ t in (0 : ℝ)..T, ‖f t + g t‖ ^ 2 ≤
      2 * (∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2) + 2 * ∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2 := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((intSq hT hf).const_mul 2) ((intSq hT hg).const_mul 2)]
  refine int_mono_ae hT (intSq hT (hf.add hg)) (((intSq hT hf).const_mul 2).add
    ((intSq hT hg).const_mul 2)) (.of_forall fun t => ?_)
  have h := norm_add_le (f t) (g t)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  linarith [sq_nonneg (‖f t‖ - ‖g t‖)]

omit [InnerProductSpace ℝ H] in
private theorem intSq_le_of_bdd {T M : ℝ} (hT : 0 ≤ T) {f : ℝ → H}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 T)))
    (h : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖f t‖ ≤ M) :
    ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2 ≤ T * M ^ 2 := by
  have := int_mono_ae hT (intSq hT hf) (g := fun _ => M ^ 2) (by simp)
    (by filter_upwards [h] with t ht using pow_le_pow_left₀ (norm_nonneg _) ht 2)
  simpa using this

private theorem intSq_smul {T : ℝ} (c : ℝ) (f : ℝ → H) :
    ∫ t in (0 : ℝ)..T, ‖c • f t‖ ^ 2 = c ^ 2 * ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2 := by
  rw [← intervalIntegral.integral_const_mul]
  congr 1; ext t
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

variable [CompleteSpace H]

/-- Bounds on the initial value. -/
private def InitB {𝒢 : Submodule ℝ (H × H)} (h𝒢 : SA 𝒢) (M₀ : ℝ) (u₀ : H) : Prop :=
  ‖u₀‖ ≤ M₀ ∧ ∀ (δ : ℝ) (hδ : 0 < δ), ⟪h𝒢.yos hδ u₀, u₀⟫ ≤ M₀

/-- Uniform bounds of a curve. -/
private structure BT (T C : ℝ) (u u' z : ℝ → H) : Prop where
  sup : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ C
  du : ∫ t in (0 : ℝ)..T, ‖u' t‖ ^ 2 ≤ C
  dz : ∫ t in (0 : ℝ)..T, ‖z t‖ ^ 2 ≤ C
  form : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ⟪z t, u t⟫ ≤ C

end

/-! ### First a priori estimate -/

section

open MeasureTheory Set Filter
open scoped Topology NNReal RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable [CompleteSpace H]
variable {𝒢 : Submodule ℝ (H × H)} (h𝒢 : SA 𝒢)
include h𝒢

/-- First a priori estimate: sup bounds and `L²` bound for `A φ`. -/
private theorem apriori₁ {T α β χ c C₀ M₀ : ℝ} (hT : 0 ≤ T) (hα : 0 < α) (hβ : 0 < β) (hc : 0 ≤ c)
    (hC₀ : 0 ≤ C₀) (hM₀ : 0 ≤ M₀) : ∃ R, 0 ≤ R ∧ ∀ (ε : ℝ) (_ : 0 ≤ ε) (f : H → H) (Φ : H → ℝ)
      (_ : Pot 𝒢 f Φ c) (μ μ' zμ φ φ' zφ σ σ' zσ n₁ n₂ : ℝ → H)
      (_ : Sys 𝒢 ε T α β χ f μ μ' zμ φ φ' zφ σ σ' zσ n₁ n₂) (_ : Grow T C₀ μ φ σ n₁ n₂)
      (_ : InitB h𝒢 M₀ (μ 0)) (_ : InitB h𝒢 M₀ (φ 0)) (_ : InitB h𝒢 M₀ (σ 0)) (_ : ‖f 0‖ ≤ M₀),
      (∀ t ∈ Icc 0 T, ‖μ t‖ ≤ R ∧ ‖φ t‖ ≤ R ∧ ‖σ t‖ ≤ R) ∧
      (∫ t in (0 : ℝ)..T, ‖zφ t‖ ^ 2 ≤ R) ∧
      ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ⟪zφ t, φ t⟫ ≤ R := by
  set b₀ := 4 * (1 / 2 * (2 * |χ| + c) ^ 2 + α⁻¹ + |χ| + c + M₀ + 2 * C₀ * (1 + α⁻¹)) with hb₀
  have hαi : 0 < α⁻¹ := inv_pos.2 hα
  have hβi : 0 < β⁻¹ := inv_pos.2 hβ
  have hb0 : 0 ≤ b₀ := by positivity
  set b₁ := b₀ * (2 * β⁻¹ + 4) with hb₁
  have hb1 : 0 ≤ b₁ := by positivity
  set Y₀ := β / 2 * M₀ + β / 2 * M₀ ^ 2 + 1 / 2 * M₀ ^ 2 + 1 / 2 * (α * M₀ + M₀) ^ 2 with hY₀
  have hY0 : 0 ≤ Y₀ := by positivity
  set C₁ := Real.exp (b₁ * T) * (Y₀ + b₀ * T) with hC₁
  have hC1 : 0 ≤ C₁ := by positivity
  set R := 1 + (2 * β⁻¹ + 2) * C₁ with hR
  have hR0 : 0 ≤ R := by positivity
  have hRR : R ≤ R + 2 * α⁻¹ * R := by linarith [mul_nonneg (mul_nonneg zero_le_two hαi.le) hR0]
  refine ⟨R + 2 * α⁻¹ * R, by positivity, ?_⟩
  intro ε hε f Φ hf μ μ' zμ φ φ' zφ σ σ' zσ n₁ n₂ hS hG iμ iφ iσ hf0
  obtain ⟨q, hq, hq0, hqn, hqa⟩ := h𝒢.energy hT hε hS.hφ.prim hS.hφ.du hS.hφ.dz hS.hφ.graph iφ.2
  have hη := (hS.hμ.prim.const_smul α).add hS.hφ.prim
  have hD : IntervalIntegrable (fun t => 1 / 2 * ‖zφ t‖ ^ 2) volume 0 T :=
      (intSq hT hS.hφ.dz).const_mul _
  have hP := ((((hq.const_smul (β / 2)).add ((hS.hφ.prim.normSq hT).const_smul (β / 2))).add
    ((hS.hσ.prim.normSq hT).const_smul (1 / 2))).add ((hη.normSq hT).const_smul (1 / 2))).add
    (Prim.ofIntegral hD 0)
  simp only [smul_eq_mul, zero_add] at hP
  set Y : ℝ → ℝ := fun t => β / 2 * q t + β / 2 * ‖φ t‖ ^ 2 + 1 / 2 * ‖σ t‖ ^ 2 +
    1 / 2 * ‖α • μ t + φ t‖ ^ 2 + ∫ s in (0 : ℝ)..t, 1 / 2 * ‖zφ s‖ ^ 2 with hY
  have hDn : ∀ t ∈ Icc 0 T, 0 ≤ ∫ s in (0 : ℝ)..t, 1 / 2 * ‖zφ s‖ ^ 2 := fun t ht =>
    intervalIntegral.integral_nonneg ht.1 fun s _ => by positivity
  have hparts : ∀ t ∈ Icc 0 T, q t ≤ 2 * β⁻¹ * Y t ∧ ‖φ t‖ ^ 2 ≤ 2 * β⁻¹ * Y t ∧ ‖σ t‖ ^ 2 ≤ 2 *
      Y t ∧
      ‖α • μ t + φ t‖ ^ 2 ≤ 2 * Y t ∧ (∫ s in (0 : ℝ)..t, 1 / 2 * ‖zφ s‖ ^ 2) ≤ Y t := by
    intro t ht
    have h1 := hqn t ht
    have h2 := hDn t ht
    have h3 := sq_nonneg ‖φ t‖
    have h4 := sq_nonneg ‖σ t‖
    have h5 := sq_nonneg ‖α • μ t + φ t‖
    have h6 : 0 ≤ β / 2 * q t := by positivity
    have h7 : 0 ≤ β / 2 * ‖φ t‖ ^ 2 := by positivity
    have key : ∀ x, β / 2 * x ≤ Y t → x ≤ 2 * β⁻¹ * Y t := fun x hx => by
      have := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2 * β⁻¹)
      have e : 2 * β⁻¹ * (β / 2 * x) = x := by field_simp
      linarith
    refine ⟨key _ ?_, key _ ?_, ?_, ?_, ?_⟩ <;> simp only [hY] <;> linarith
  have hYn : ∀ t ∈ Icc 0 T, 0 ≤ Y t := fun t ht => (hDn t ht).trans (hparts t ht).2.2.2.2
  have hgr : ∀ t ∈ Icc 0 T, Y t ≤ Real.exp (b₁ * t) * (Y 0 + b₀ * t) :=
      fun t ht => hP.gronwall hb0 hb1 hT (by
    filter_upwards [hS.e1, hS.e2, hS.e3, hG, hS.hμ.graph, hS.hφ.graph, hS.hσ.graph,
      ae_restrict_mem measurableSet_Ioc] with t e1 e2 e3 hg gμ gφ gσ ht
    have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
    have h1 := energy_pt hα hc hC₀ hM₀ e1 e2 e3 hg.1 hg.2 (h𝒢.yG_nonneg' hε gφ)
      (h𝒢.yG_nonneg' hε gσ) (h𝒢.yG_nonneg' hε gμ) (h𝒢.yG_symm gμ gφ) (hf.yG_graph hε gφ)
      (by simpa using hf.mono (φ t) 0) hf0
    rw [← hb₀] at h1
    obtain ⟨-, p2, p3, p4, -⟩ := hparts t ht'
    have h2 : b₀ * (1 + ‖φ t‖ ^ 2 + ‖σ t‖ ^ 2 + ‖α • μ t + φ t‖ ^ 2) ≤ b₁ * Y t + b₀ := by
      have : 1 + ‖φ t‖ ^ 2 + ‖σ t‖ ^ 2 + ‖α • μ t + φ t‖ ^ 2 ≤ 1 + (2 * β⁻¹ + 4) * Y t :=
          by linarith
      have := mul_le_mul_of_nonneg_left this hb0
      rw [hb₁]; linarith
    change _ ≤ b₁ * Y t + b₀
    linarith) ht
  have hY0' : Y 0 ≤ Y₀ := by
    simp only [hY, intervalIntegral.integral_same, add_zero]
    have h1 : ‖φ 0‖ ^ 2 ≤ M₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) iφ.1 2
    have h2 : ‖σ 0‖ ^ 2 ≤ M₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) iσ.1 2
    have h3 : ‖α • μ 0 + φ 0‖ ^ 2 ≤ (α * M₀ + M₀) ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add ?_ iφ.1)) 2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα]
      exact mul_le_mul_of_nonneg_left iμ.1 hα.le
    have h4 := mul_le_mul_of_nonneg_left hq0 (by positivity : 0 ≤ β / 2)
    have h5 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ β / 2)
    linarith
  have hYC : ∀ t ∈ Icc 0 T, Y t ≤ C₁ := by
    intro t ht
    refine (hgr t ht).trans ?_
    have h1 : Real.exp (b₁ * t) ≤ Real.exp (b₁ * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hb1)
    have h2 : Y 0 + b₀ * t ≤ Y₀ + b₀ * T := add_le_add hY0' (mul_le_mul_of_nonneg_left ht.2 hb0)
    have h3 : 0 ≤ Y 0 + b₀ * t := add_nonneg (hYn 0 ⟨le_rfl, hT⟩) (mul_nonneg hb0 ht.1)
    exact mul_le_mul h1 h2 h3 (Real.exp_pos _).le
  have hle : ∀ x : ℝ, x ^ 2 ≤ (2 * β⁻¹ + 2) * C₁ → x ≤ R := fun x hx => by
    rw [hR]; linarith [sq_nonneg (x - 1), sq_nonneg x]
  have hβC : 0 ≤ 2 * β⁻¹ * C₁ := by positivity
  have hsup : ∀ t ∈ Icc 0 T, ‖φ t‖ ≤ R ∧ ‖σ t‖ ≤ R ∧ ‖α • μ t + φ t‖ ≤ R := by
    intro t ht
    obtain ⟨-, p2, p3, p4, -⟩ := hparts t ht
    have h0 := hYC t ht
    have h1 := mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ 2 * β⁻¹)
    refine ⟨hle _ ?_, hle _ ?_, hle _ ?_⟩ <;> linarith
  have hTm : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  refine ⟨fun t ht => ⟨?_, (hsup t ht).1.trans hRR, (hsup t ht).2.1.trans hRR⟩, ?_, ?_⟩
  · have h1 : μ t = α⁻¹ • ((α • μ t + φ t) - φ t) := by
      rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
    rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos hαi]
    have h2 := norm_sub_le (α • μ t + φ t) (φ t)
    have h3 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add (hsup t ht).2.2 (hsup t ht).1))
        hαi.le
    linarith
  · have h1 := (hparts T hTm).2.2.2.2.trans (hYC T hTm)
    rw [intervalIntegral.integral_const_mul] at h1
    linarith
  · filter_upwards [hqa, ae_restrict_mem measurableSet_Ioc] with t h1 ht
    have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
    have h2 := (hparts t ht').1
    have h3 := mul_le_mul_of_nonneg_left (hYC t ht') (by positivity : 0 ≤ 2 * β⁻¹)
    linarith

end

/-! ### Maximal regularity estimate -/

section

open MeasureTheory Set Filter
open scoped Topology NNReal RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable [CompleteSpace H]
variable {𝒢 : Submodule ℝ (H × H)} (h𝒢 : SA 𝒢)
include h𝒢

/-- Maximal regularity estimate for `κ u' + z = r`. -/
private theorem linear_est {T κ M₀ R : ℝ} (hT : 0 ≤ T) (hκ : 0 < κ) {ε : ℝ} (hε : 0 ≤ ε)
    {u u' z r : ℝ → H}
    (hu : Traj 𝒢 ε T u u' z) (hr : MemLp r 2 (volume.restrict (Ioc 0 T)))
    (e : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), κ • u' t + z t = r t)
    (h0 : ∀ (δ : ℝ) (hδ : 0 < δ), ⟪h𝒢.yos hδ (u 0), u 0⟫ ≤ M₀)
    (hR : ∫ t in (0 : ℝ)..T, ‖r t‖ ^ 2 ≤ R) :
    (∫ t in (0 : ℝ)..T, ‖u' t‖ ^ 2 ≤ κ⁻¹ ^ 2 * (4 * R + 2 * κ * M₀)) ∧
    (∫ t in (0 : ℝ)..T, ‖z t‖ ^ 2 ≤ R + κ * M₀) ∧
    ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ⟪z t, u t⟫ ≤ κ⁻¹ * R + M₀ := by
  obtain ⟨q, hq, hq0, hqn, hqa⟩ := h𝒢.energy hT hε hu.prim hu.du hu.dz hu.graph h0
  have hZ := Prim.ofIntegral (intSq hT hu.dz) 0
  have hRr := Prim.ofIntegral (intSq hT hr) 0
  have hP := (hq.const_smul κ).add hZ
  have key : ∀ t ∈ Icc 0 T, κ * q t + ∫ s in (0 : ℝ)..t, ‖z s‖ ^ 2 ≤
      κ * M₀ + ∫ s in (0 : ℝ)..t, ‖r s‖ ^ 2 := by
    intro t ht
    have := hP.le_of_deriv_le hRr (by
      filter_upwards [e] with s hs
      have h1 := congrArg (fun v => ⟪z s, v⟫) hs
      simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at h1
      have h2 := inner_le_half (z s) (r s)
      simp only [smul_eq_mul]
      linarith) ht
    simp only [smul_eq_mul, zero_add, intervalIntegral.integral_same, add_zero, sub_zero] at this
    linarith [mul_le_mul_of_nonneg_left hq0 hκ.le]
  have hTm : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hzz : ∫ t in (0 : ℝ)..T, ‖z t‖ ^ 2 ≤ R + κ * M₀ := by
    linarith [key T hTm, mul_nonneg hκ.le (hqn T hTm)]
  refine ⟨?_, hzz, ?_⟩
  · have h1 : ∫ t in (0 : ℝ)..T, ‖u' t‖ ^ 2 = ∫ t in (0 : ℝ)..T, ‖κ⁻¹ •
      (r t + (-1 : ℝ) • z t)‖ ^ 2 := by
      apply intervalIntegral.integral_congr_ae
      rw [uIoc_of_le hT, ← ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [e] with t ht
      rw [← ht, neg_one_smul, add_neg_cancel_right, smul_smul, inv_mul_cancel₀ hκ.ne', one_smul]
    rw [h1, intSq_smul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (intSq_add_le hT hr (hu.dz.const_smul (-1 : ℝ))).trans ?_
    have h2 : ∫ t in (0 : ℝ)..T, ‖((-1 : ℝ) • z) t‖ ^ 2 = ∫ t in (0 : ℝ)..T, ‖z t‖ ^ 2 := by
      simp
    rw [h2]; linarith
  · filter_upwards [hqa, ae_restrict_mem measurableSet_Ioc] with t h1 ht
    have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
    have h2 := key t ht'
    have h3 : 0 ≤ ∫ s in (0 : ℝ)..t, ‖z s‖ ^ 2 :=
      intervalIntegral.integral_nonneg ht'.1 fun s _ => by positivity
    have h4 : ∫ s in (0 : ℝ)..t, ‖r s‖ ^ 2 ≤ R := by
      refine le_trans ?_ hR
      exact intervalIntegral.integral_mono_interval le_rfl ht'.1 ht'.2
        (.of_forall fun s => by positivity) (intSq hT hr)
    have h5 : κ * q t ≤ R + κ * M₀ := by linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (inv_pos.2 hκ).le
    rw [mul_add, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul, one_mul] at h6
    linarith

end

/-! ### A priori estimate for the system -/

section

open MeasureTheory Set Filter
open scoped Topology NNReal RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable [CompleteSpace H]
variable {𝒢 : Submodule ℝ (H × H)} (h𝒢 : SA 𝒢)
include h𝒢

/-- The full a priori estimate for the system with parameter `ε ≥ 0`. -/
private theorem apriori {T α β χ c C₀ M₀ : ℝ} (hT : 0 ≤ T) (hα : 0 < α) (hβ : 0 < β) (hc : 0 ≤ c)
    (hC₀ : 0 ≤ C₀) (hM₀ : 0 ≤ M₀) : ∃ C, 0 ≤ C ∧ ∀ (ε : ℝ) (_ : 0 ≤ ε) (f : H → H) (Φ : H → ℝ)
      (_ : Pot 𝒢 f Φ c) (μ μ' zμ φ φ' zφ σ σ' zσ n₁ n₂ : ℝ → H)
      (_ : Sys 𝒢 ε T α β χ f μ μ' zμ φ φ' zφ σ σ' zσ n₁ n₂) (_ : Grow T C₀ μ φ σ n₁ n₂)
      (_ : InitB h𝒢 M₀ (μ 0)) (_ : InitB h𝒢 M₀ (φ 0)) (_ : InitB h𝒢 M₀ (σ 0)) (_ : ‖f 0‖ ≤ M₀)
      (_ : ‖f (φ 0)‖ ≤ M₀), BT T C μ μ' zμ ∧ BT T C φ φ' zφ ∧ BT T C σ σ' zσ := by
  obtain ⟨R, hR, h₁⟩ := apriori₁ h𝒢 (T := T) (α := α) (β := β) (χ := χ) (c := c) hT hα hβ hc hC₀ hM₀
  have hβi : 0 < β⁻¹ := inv_pos.2 hβ
  set P₀ := M₀ + (2 * (M₀ * M₀ + c / 2 * M₀ ^ 2) + 2 * (M₀ * R + c / 2 * R ^ 2)) +
    β⁻¹ * (T * ((1 + |χ|) * R) ^ 2) with hP₀
  have hP0 : 0 ≤ P₀ := by positivity
  set D := β⁻¹ * P₀ with hD
  have hD0 : 0 ≤ D := by positivity
  set N := T * (C₀ * (1 + 3 * R)) ^ 2 with hN
  have hN0 : 0 ≤ N := by positivity
  set R₁ := 2 * N + 2 * D with hR₁
  set R₂ := 2 * (χ ^ 2 * R) + 2 * N with hR₂
  have hR1 : 0 ≤ R₁ := by positivity
  have hR2 : 0 ≤ R₂ := by positivity
  have hαi : 0 < α⁻¹ := inv_pos.2 hα
  set K₁ := α⁻¹ ^ 2 * (4 * R₁ + 2 * α * M₀) with hK₁
  set K₂ := (1 : ℝ)⁻¹ ^ 2 * (4 * R₂ + 2 * 1 * M₀) with hK₂
  have hK1 : 0 ≤ K₁ := by positivity
  have hK2 : 0 ≤ K₂ := by positivity
  have e1 : 0 ≤ R₁ + α * M₀ := by positivity
  have e2 : 0 ≤ R₂ + 1 * M₀ := by positivity
  have e3 : 0 ≤ α⁻¹ * R₁ + M₀ := by positivity
  have e4 : 0 ≤ (1 : ℝ)⁻¹ * R₂ + M₀ := by positivity
  refine ⟨R + D + K₁ + K₂ + (R₁ + α * M₀) + (R₂ + 1 * M₀) + (α⁻¹ * R₁ + M₀) + ((1 : ℝ)⁻¹ * R₂ + M₀),
    by positivity, ?_⟩
  intro ε hε f Φ hf μ μ' zμ φ φ' zφ σ σ' zσ n₁ n₂ hS hG iμ iφ iσ hf0 hfφ
  obtain ⟨hsup, hzφ, hqφ⟩ := h₁ ε hε f Φ hf _ _ _ _ _ _ _ _ _ _ _ hS hG iμ iφ iσ hf0
  have h0m : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hTm : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  -- the estimate for `φ'`
  have hdφ : ∫ t in (0 : ℝ)..T, ‖φ' t‖ ^ 2 ≤ D := by
    obtain ⟨q, hq, hq0, hqn, -⟩ := h𝒢.energy hT hε hS.hφ.prim hS.hφ.du hS.hφ.dz hS.hφ.graph iφ.2
    have hP := (hq.add ((hf.prim hT hS.hφ.prim).const_smul 2)).add
      ((Prim.ofIntegral (intSq hT hS.hφ.du) 0).const_smul β)
    have hB := (Prim.id T).const_smul (β⁻¹ * ((1 + |χ|) * R) ^ 2)
    have := hP.le_of_deriv_le hB (by
      filter_upwards [hS.e2, ae_restrict_mem measurableSet_Ioc] with t ht htT
      have h1 := congrArg (fun v => ⟪φ' t, v⟫) ht
      simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at h1
      obtain ⟨b1, -, b3⟩ := hsup t ⟨htT.1.le, htT.2⟩
      have h2 : ⟪φ' t, μ t⟫ + χ * ⟪φ' t, σ t⟫ = ⟪φ' t, μ t + χ • σ t⟫ := by
        rw [inner_add_right, inner_smul_right]
      have h3 : ‖μ t + χ • σ t‖ ≤ (1 + |χ|) * R := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs]
        linarith [mul_le_mul_of_nonneg_left b3 (abs_nonneg χ)]
      have h4 := inner_le_half (β • φ' t) (μ t + χ • σ t)
      rw [inner_smul_left, RCLike.conj_to_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h4
      have h5 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      have h6 : 2 * ⟪φ' t, μ t + χ • σ t⟫ ≤ β * ‖φ' t‖ ^ 2 + β⁻¹ * ((1 + |χ|) * R) ^ 2 := by
        have := mul_le_mul_of_nonneg_left (h4.trans (add_le_add_right
          (mul_le_mul_of_nonneg_left h5 (by norm_num : (0 : ℝ) ≤ 1 / 2)) _)) (by
              positivity : 0 ≤ 2 * β⁻¹)
        have e : 2 * β⁻¹ * (β * ⟪φ' t, μ t + χ • σ t⟫) = 2 * ⟪φ' t, μ t + χ • σ t⟫ := by
          field_simp
        have e' : 2 * β⁻¹ * (1 / 2 * (β ^ 2 * ‖φ' t‖ ^ 2) + 1 / 2 * ((1 + |χ|) * R) ^ 2) =
            β * ‖φ' t‖ ^ 2 + β⁻¹ * ((1 + |χ|) * R) ^ 2 := by field_simp
        linarith
      have c1 : ⟪φ' t, zφ t⟫ = ⟪zφ t, φ' t⟫ := real_inner_comm _ _
      have c2 : ⟪φ' t, f (φ t)⟫ = ⟪f (φ t), φ' t⟫ := real_inner_comm _ _
      simp only [smul_eq_mul, mul_one]
      linarith) hTm
    simp only [smul_eq_mul, zero_add, intervalIntegral.integral_same, mul_zero, add_zero, sub_zero]
      at this
    have p1 := hqn T hTm
    have p2 : Φ (φ 0) ≤ M₀ * M₀ + c / 2 * M₀ ^ 2 := by
      have h1 := hf.sub (φ 0) 0
      rw [hf.zero, zero_sub, zero_sub, inner_neg_right, norm_neg] at h1
      have h2 := (real_inner_le_norm (f (φ 0)) (φ 0)).trans (mul_le_mul hfφ iφ.1 (norm_nonneg _)
          hM₀)
      have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) iφ.1 2)
        (by positivity : 0 ≤ c / 2)
      linarith
    have p3 : -(M₀ * R + c / 2 * R ^ 2) ≤ Φ (φ T) := by
      have h1 := hf.sub 0 (φ T)
      rw [hf.zero, sub_zero, sub_zero] at h1
      obtain ⟨-, b2, -⟩ := hsup T hTm
      have h2 := (neg_le_abs _).trans ((abs_real_inner_le_norm (f 0) (φ T)).trans
        (mul_le_mul hf0 b2 (norm_nonneg _) hM₀))
      have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) b2 2)
        (by positivity : 0 ≤ c / 2)
      linarith
    have p4 : β * ∫ t in (0 : ℝ)..T, ‖φ' t‖ ^ 2 ≤ P₀ := by rw [hP₀]; linarith
    have p5 := mul_le_mul_of_nonneg_left p4 hβi.le
    rwa [← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul] at p5
  have hnn : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖n₁ t‖ ≤ C₀ * (1 + 3 * R) ∧ ‖n₂ t‖ ≤ C₀ *
      (1 + 3 * R) := by
    filter_upwards [hG, ae_restrict_mem measurableSet_Ioc] with t ht htT
    obtain ⟨b1, b2, b3⟩ := hsup t ⟨htT.1.le, htT.2⟩
    have : C₀ * (1 + ‖μ t‖ + ‖φ t‖ + ‖σ t‖) ≤ C₀ * (1 + 3 * R) :=
      mul_le_mul_of_nonneg_left (by linarith) hC₀
    exact ⟨ht.1.trans this, ht.2.trans this⟩
  have hn1 := intSq_le_of_bdd hT hS.hn₁ (hnn.mono fun _ h => h.1)
  have hn2 := intSq_le_of_bdd hT hS.hn₂ (hnn.mono fun _ h => h.2)
  have lμ := linear_est h𝒢 hT hα hε hS.hμ (r := fun t => n₁ t + (-1 : ℝ) • φ' t)
    (hS.hn₁.add (hS.hφ.du.const_smul _)) (by
      filter_upwards [hS.e1] with t ht
      rw [← ht, neg_one_smul]; abel) iμ.2 (R := R₁) (by
      refine (intSq_add_le hT hS.hn₁ (hS.hφ.du.const_smul (-1 : ℝ))).trans ?_
      have h2 : ∫ t in (0 : ℝ)..T, ‖((-1 : ℝ) • φ') t‖ ^ 2 = ∫ t in (0 : ℝ)..T, ‖φ' t‖ ^ 2 := by
        simp
      rw [h2]; linarith)
  have lσ := linear_est h𝒢 hT one_pos hε hS.hσ (r := fun t => χ • zφ t + n₂ t)
    ((hS.hφ.dz.const_smul _).add hS.hn₂) (by
      filter_upwards [hS.e3] with t ht
      rw [← ht, one_smul]) iσ.2 (R := R₂) (by
      refine (intSq_add_le hT (hS.hφ.dz.const_smul χ) hS.hn₂).trans ?_
      have h2 : ∫ t in (0 : ℝ)..T, ‖(χ • zφ) t‖ ^ 2 = χ ^ 2 * ∫ t in (0 : ℝ)..T, ‖zφ t‖ ^ 2 :=
        intSq_smul χ zφ
      rw [h2]
      linarith [mul_le_mul_of_nonneg_left hzφ (sq_nonneg χ)])
  refine ⟨⟨fun t ht => ?_, ?_, ?_, ?_⟩, ⟨fun t ht => ?_, ?_, ?_, ?_⟩, ⟨fun t ht => ?_, ?_, ?_, ?_⟩⟩
  · linarith [(hsup t ht).1]
  · linarith [lμ.1]
  · linarith [lμ.2.1]
  · filter_upwards [lμ.2.2] with t ht; linarith
  · linarith [(hsup t ht).2.1]
  · linarith
  · linarith
  · filter_upwards [hqφ] with t ht; linarith
  · linarith [(hsup t ht).2.2]
  · linarith [lσ.1]
  · linarith [lσ.2.1]
  · filter_upwards [lσ.2.2] with t ht; linarith

end

/-! ### Carathéodory differential equations -/

section

open MeasureTheory Set Filter
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem sm_comp {G : Type*} [NormedAddCommGroup G] {F : ℝ → E → G} {K : ℝ≥0}
    (hL : ∀ t, LipschitzWith K (F t))
    (hm : ∀ x, StronglyMeasurable fun t => F t x) {w : ℝ → E} (hw : Continuous w) :
    StronglyMeasurable fun t => F t (w t) := by
  borelize E
  have h := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (u := fun (x : E) (t : ℝ) => F t x) (fun t => (hL t).continuous) hm
  exact h.comp_measurable (hw.measurable.prodMk measurable_id)

/-- Carathéodory differential equations with a globally Lipschitz right-hand side. -/
private theorem ode_exists {F : ℝ → E → E} {K : ℝ≥0} (hL : ∀ t, LipschitzWith K (F t))
    (hm : ∀ x, StronglyMeasurable fun t => F t x) {B : ℝ} (hB : ∀ t, ‖F t 0‖ ≤ B)
    {T : ℝ} (hT : 0 ≤ T) (x₀ : E) :
    ∃ x : ℝ → E, Continuous x ∧ x 0 = x₀ ∧ Prim T x fun t => F t (x t) := by
  have hbd : ∀ t x, ‖F t x‖ ≤ K * ‖x‖ + B := fun t x => by
    have h1 := (hL t).dist_le_mul x 0
    rw [dist_eq_norm, dist_zero_right] at h1
    calc ‖F t x‖ = ‖(F t x - F t 0) + F t 0‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 (hB t))
  have hint : ∀ w : ℝ → E, Continuous w → ∀ a b, IntervalIntegrable (fun t => F t (w t)) volume a
      b := by
    intro w hw a b
    refine ((hw.norm.const_mul (K : ℝ)).add continuous_const).intervalIntegrable a b |>.mono_fun'
      (sm_comp hL hm hw).aestronglyMeasurable (.of_forall fun t => hbd t (w t))
  set γ : ℝ := 2 * K + 1 with hγ
  have hγ0 : 0 < γ := by positivity
  let I := Icc (0 : ℝ) T
  have hTI : (0 : ℝ) ≤ T := hT
  let ext : C(I, E) → ℝ → E := fun y t => Real.exp (γ * t) • y (projIcc 0 T hTI t)
  have hext : ∀ y, Continuous (ext y) := fun y =>
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (y.continuous.comp continuous_projIcc)
  let J : C(I, E) → ℝ → E := fun y t => x₀ + ∫ s in (0 : ℝ)..t, F s (ext y s)
  have hJ : ∀ y, Continuous (J y) := fun y =>
    continuous_const.add (intervalIntegral.continuous_primitive (hint _ (hext y)) 0)
  let 𝒯 : C(I, E) → C(I, E) := fun y =>
    ⟨fun t => Real.exp (-(γ * t)) • J y t, by
      have := hJ y
      fun_prop⟩
  have hc : ContractingWith (1 / 2 : ℝ≥0) 𝒯 := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun y z => ?_⟩
    rw [ContinuousMap.dist_le (by positivity)]
    rintro ⟨t, ht⟩
    change dist (Real.exp (-(γ * t)) • J y t) (Real.exp (-(γ * t)) • J z t) ≤ _
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, Real.abs_exp]
    have h1 : J y t - J z t = ∫ s in (0 : ℝ)..t, (F s (ext y s) - F s (ext z s)) := by
      simp only [J, add_sub_add_left_eq_sub]
      rw [intervalIntegral.integral_sub (hint _ (hext y) _ _) (hint _ (hext z) _ _)]
    have h2 : ‖J y t - J z t‖ ≤ ∫ s in (0 : ℝ)..t, K * dist y z * Real.exp (γ * s) := by
      rw [h1]
      refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (.of_forall fun s hs => ?_)
        ((by fun_prop : Continuous fun s => K * dist y z * Real.exp (γ * s)).intervalIntegrable _ _)
      have h3 := (hL s).dist_le_mul (ext y s) (ext z s)
      rw [dist_eq_norm] at h3
      refine h3.trans ?_
      simp only [ext]
      rw [dist_smul₀, Real.norm_eq_abs, Real.abs_exp, mul_assoc, mul_comm (dist y z)]
      gcongr
      exact ContinuousMap.dist_apply_le_dist _
    have h4 : ∫ s in (0 : ℝ)..t, K * dist y z * Real.exp (γ * s) =
        K * dist y z * (γ⁻¹ * (Real.exp (γ * t) - 1)) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left
        (fun s => Real.exp s) hγ0.ne', integral_exp]
      simp
    rw [h4] at h2
    have h5 : Real.exp (-(γ * t)) * Real.exp (γ * t) = 1 := by rw [← Real.exp_add]; simp
    have h6 : (K : ℝ) * γ⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hγ0, hγ]; linarith
    have hd : 0 ≤ dist y z := dist_nonneg
    calc Real.exp (-(γ * t)) * ‖J y t - J z t‖
        ≤ Real.exp (-(γ * t)) * (K * dist y z * (γ⁻¹ * (Real.exp (γ * t) - 1))) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = (K * γ⁻¹) * dist y z * (Real.exp (-(γ * t)) * Real.exp (γ * t) - Real.exp (-(γ * t))) :=
          by
          ring
      _ ≤ (K * γ⁻¹) * dist y z * 1 := by
          rw [h5]
          refine mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-(γ * t))]) (by positivity)
      _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist y z := by
          rw [mul_one]
          push_cast
          exact mul_le_mul_of_nonneg_right h6 hd
  have hne : Nonempty C(I, E) := ⟨0⟩
  obtain ⟨y, hy⟩ : ∃ y, 𝒯 y = y := ⟨_, hc.fixedPoint_isFixedPt⟩
  have hJe : ∀ t ∈ I, J y t = ext y t := fun t ht => by
    have h1 := congrArg (fun g : C(I, E) => g ⟨t, ht⟩) hy
    change Real.exp (-(γ * t)) • J y t = y ⟨t, ht⟩ at h1
    simp only [ext, projIcc_of_mem hTI ht, ← h1, smul_smul]
    rw [← Real.exp_add]; simp
  refine ⟨J y, hJ y, by simp [J], hint _ (hJ y) 0 T, fun t ht => ?_⟩
  have h0 : J y 0 = x₀ := by simp [J]
  rw [h0]
  simp only [J]
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht.1] at hs
  rw [← hJe s ⟨hs.1, hs.2.trans ht.2⟩]

end

/-! ### Weak convergence in `L²` -/

section

open MeasureTheory Set Filter
open scoped Topology NNReal RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

section Weak

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

/-- Weak convergence in `L²`, on functions. -/
private def WC (ν : Measure X) (f : ℕ → X → H) (g : X → H) : Prop :=
  ∀ h : X → H, MemLp h 2 ν → Tendsto (fun n => ∫ t, ⟪h t, f n t⟫ ∂ν) atTop (𝓝 (∫ t, ⟪h t, g t⟫ ∂ν))

private theorem WC.subseq {f : ℕ → X → H} {g : X → H} (h : WC ν f g) {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ) :
    WC ν (fun n => f (ψ n)) g := fun k hk => (h k hk).comp hψ.tendsto_atTop

private theorem WC.add {f f' : ℕ → X → H} {g g' : X → H} (h : WC ν f g) (h' : WC ν f' g')
    (hf : ∀ n, MemLp (f n) 2 ν) (hf' : ∀ n, MemLp (f' n) 2 ν) (hg : MemLp g 2 ν)
    (hg' : MemLp g' 2 ν) : WC ν (fun n t => f n t + f' n t) (fun t => g t + g' t) := by
  intro k hk
  simp only [inner_add_right]
  rw [integral_add (integrable_inner_L2 hk hg) (integrable_inner_L2 hk hg')]
  refine ((h k hk).add (h' k hk)).congr fun n => ?_
  rw [integral_add (integrable_inner_L2 hk (hf n)) (integrable_inner_L2 hk (hf' n))]

private theorem WC.smul {f : ℕ → X → H} {g : X → H} (c : ℝ) (h : WC ν f g) :
    WC ν (fun n t => c • f n t) (fun t => c • g t) := by
  intro k hk
  simp only [inner_smul_right, integral_const_mul]
  exact (h k hk).const_mul c

private theorem WC.unique {f f' : ℕ → X → H} {g g' : X → H} (h : WC ν f g) (h' : WC ν f' g')
    (hg : MemLp g 2 ν) (hg' : MemLp g' 2 ν) (he : ∀ n, f n =ᵐ[ν] f' n) : g =ᵐ[ν] g' := by
  have hd : MemLp (fun t => g t - g' t) 2 ν := hg.sub hg'
  have h1 := tendsto_nhds_unique (h _ hd) ((h' _ hd).congr fun n => integral_congr_ae (by
    filter_upwards [he n] with t ht; rw [ht]))
  have h2 : ∫ t, ‖g t - g' t‖ ^ 2 ∂ν = 0 := by
    have : ∀ t, ‖g t - g' t‖ ^ 2 = ⟪g t - g' t, g t⟫ - ⟪g t - g' t, g' t⟫ := fun t => by
      rw [← inner_sub_right, real_inner_self_eq_norm_sq]
    simp only [this]
    rw [integral_sub (integrable_inner_L2 hd hg) (integrable_inner_L2 hd hg'), h1, sub_self]
  rw [integral_eq_zero_iff_of_nonneg (fun t => by positivity)
    (hd.integrable_norm_pow two_ne_zero)] at h2
  filter_upwards [h2] with t ht
  have : ‖g t - g' t‖ = 0 := by simpa using ht
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

/-- Bounded pointwise convergence implies weak convergence. -/
private theorem WC.of_ae [IsFiniteMeasure ν] {f : ℕ → X → H} {g : X → H} {C : ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) ν) (hb : ∀ n, ∀ᵐ t ∂ν, ‖f n t‖ ≤ C)
    (hl : ∀ᵐ t ∂ν, Tendsto (fun n => f n t) atTop (𝓝 (g t))) : WC ν f g := by
  intro k hk
  refine tendsto_integral_of_dominated_convergence (fun t => ‖k t‖ * C)
    (fun n => hk.aestronglyMeasurable.inner (hf n)) ((hk.norm.integrable one_le_two).mul_const C)
    (fun n => ?_) ?_
  · filter_upwards [hb n] with t ht
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
  · filter_upwards [hl] with t ht using tendsto_const_nhds.inner ht

/-- Bounded sequences in a Hilbert space have weakly convergent subsequences. -/
private theorem weak_subseq {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K]
    {x : ℕ → K} {C : ℝ} (hx : ∀ n, ‖x n‖ ≤ C) : ∃ y : K, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ k : K, Tendsto (fun n => ⟪k, x (ψ n)⟫) atTop (𝓝 ⟪k, y⟫) := by
  have hC : 0 < C + 1 := by linarith [(norm_nonneg _).trans (hx 0)]
  obtain ⟨ψ, hψ, z, -, hz⟩ := WeakSequentialCompactness.exists_subseq_tendsto_inner (𝕜 := ℝ)
    (fun n => (C + 1)⁻¹ • x n) fun n => by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hC.le, inv_mul_le_iff₀ hC]
      linarith [hx n]
  refine ⟨(C + 1) • z, ψ, hψ, fun k => ?_⟩
  rw [real_inner_comm, real_inner_smul_left]
  refine ((hz k).const_mul (C + 1)).congr fun n => ?_
  rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul, real_inner_comm]

private theorem WC.exists_subseq [CompleteSpace H] {f : ℕ → X → H} {C : ℝ}
    (hf : ∀ n, MemLp (f n) 2 ν) (hC : ∀ n, ∫ t, ‖f n t‖ ^ 2 ∂ν ≤ C) :
    ∃ g : X → H, MemLp g 2 ν ∧ ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ WC ν (fun n => f (ψ n)) g := by
  have key : ∀ {a b : X → H} (ha : MemLp a 2 ν) (hb : MemLp b 2 ν),
      ⟪ha.toLp a, hb.toLp b⟫ = ∫ t, ⟪a t, b t⟫ ∂ν := by
    intro a b ha hb
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with t h1 h2
    rw [h1, h2]
  have hb : ∀ n, ‖(hf n).toLp (f n)‖ ≤ 1 + C := fun n => by
    have h1 : ‖(hf n).toLp (f n)‖ ^ 2 = ∫ t, ‖f n t‖ ^ 2 ∂ν := by
      rw [← real_inner_self_eq_norm_sq, key]
      simp only [real_inner_self_eq_norm_sq]
    have h2 := hC n
    rw [← h1] at h2
    nlinarith [sq_nonneg (‖(hf n).toLp (f n)‖ - 1), norm_nonneg ((hf n).toLp (f n))]
  obtain ⟨y, ψ, hψ, hy⟩ := weak_subseq hb
  refine ⟨y, Lp.memLp y, ψ, hψ, fun k hk => ?_⟩
  have h1 := hy (hk.toLp k)
  rw [show y = (Lp.memLp y).toLp y from (Lp.toLp_coeFn y (Lp.memLp y)).symm, key hk (Lp.memLp y)]
      at h1
  refine h1.congr fun n => ?_
  rw [key hk (hf (ψ n))]

end Weak

end

/-! ### Weak limits of curves in the graph of an operator -/

section

open MeasureTheory Set Filter
open scoped Topology NNReal RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Compactness: bounded energy turns weak convergence into strong convergence. -/
private def Cpt (𝒢 : Submodule ℝ (H × H)) : Prop :=
  ∀ (C : ℝ) (v ζ : ℕ → H) (w : H), (∀ n, (v n, ζ n) ∈ 𝒢) → (∀ n, ‖v n‖ ≤ C) →
    (∀ n, ⟪ζ n, v n⟫ ≤ C) → (∀ g, Tendsto (fun n => ⟪g, v n⟫) atTop (𝓝 ⟪g, w⟫)) →
    Tendsto v atTop (𝓝 w)

private theorem weak_pointwise {T : ℝ} {u u' : ℕ → ℝ → H} {u₀ : H} {v' : ℝ → H}
    (h : ∀ n, Prim T (u n) (u' n)) (h0 : ∀ n, u n 0 = u₀)
    (hv' : IntervalIntegrable v' volume 0 T)
    (c1 : WC (volume.restrict (Ioc 0 T)) u' v') {t : ℝ} (ht : t ∈ Icc 0 T) (g : H) :
    Tendsto (fun n => ⟪g, u n t⟫) atTop (𝓝 ⟪g, u₀ + ∫ s in (0 : ℝ)..t, v' s⟫) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have key : ∀ f : ℝ → H, IntervalIntegrable f volume 0 T →
      ∫ s in Ioc 0 T, ⟪(Ioc 0 t).indicator (fun _ => g) s, f s⟫ = ⟪g, ∫ s in (0 : ℝ)..t, f s⟫ := by
    intro f hf
    have h1 : ∀ s, ⟪(Ioc 0 t).indicator (fun _ => g) s, f s⟫ =
        (Ioc 0 t).indicator (fun s => ⟪g, f s⟫) s := fun s => by
      by_cases hs : s ∈ Ioc 0 t <;> simp [hs]
    simp only [h1]
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 (Ioc_subset_Ioc_right ht.2),
      intervalIntegral.integral_of_le ht.1, integral_inner]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 hf).mono_set
      (Ioc_subset_Ioc_right ht.2)
  have h2 :=
      c1 ((Ioc 0 t).indicator fun _ => g)
      ((memLp_const g).indicator measurableSet_Ioc.nullMeasurableSet)
  rw [key v' hv'] at h2
  simp only [inner_add_right]
  refine (h2.const_add ⟪g, u₀⟫).congr fun n => ?_
  rw [key _ (h n).int, (h n).eq t ht, inner_add_right, h0]

variable {𝒢 : Submodule ℝ (H × H)} (h𝒢 : SA 𝒢)
include h𝒢

omit [CompleteSpace H] in
/-- Membership in the graph passes to weak limits in time. -/
private theorem graph_limit {X : Type*} [MeasurableSpace X] {ν : Measure X} {e : ℕ → ℝ}
    (he0 : Tendsto e atTop (𝓝 0)) {u z : ℕ → X → H} {v w : X → H} (hu : ∀ n, MemLp (u n) 2 ν)
    (hz : ∀ n, MemLp (z n) 2 ν) (hv : MemLp v 2 ν) (hw : MemLp w 2 ν)
    (h : ∀ n, ∀ᵐ t ∂ν, yG 𝒢 (e n) (u n t) (z n t)) (c1 : WC ν u v) (c2 : WC ν z w) :
    ∀ᵐ t ∂ν, (v t, w t) ∈ 𝒢 := by
  let Y := h𝒢.yos one_pos
  -- the test pair
  let d : X → H := fun t => w t - Y (v t + w t)
  have hd : MemLp d 2 ν := hw.sub (Y.comp_memLp' (hv.add hw))
  let b : X → H := fun t => Y (d t)
  have hb : MemLp b 2 ν := Y.comp_memLp' hd
  have hbG : ∀ t, (d t - b t, b t) ∈ 𝒢 := fun t => by simpa [yG] using h𝒢.yos_spec one_pos (d t)
  have hdb : MemLp (fun t => d t - b t) 2 ν := hd.sub hb
  have hn : ∀ n, ∫ t, ⟪d t - b t, z n t⟫ ∂ν = ∫ t, ⟪b t, u n t⟫ ∂ν - e n * ∫ t, ⟪b t, z n t⟫ ∂ν :=
      by
    intro n
    rw [← integral_const_mul, ← integral_sub (integrable_inner_L2 hb (hu n))
      ((integrable_inner_L2 hb (hz n)).const_mul _)]
    refine integral_congr_ae ?_
    filter_upwards [h n] with t ht
    have := h𝒢.symm _ ht _ (hbG t)
    simp only [inner_sub_left (u n t), inner_smul_left, RCLike.conj_to_real] at this
    rw [real_inner_comm (z n t), this, real_inner_comm (u n t) (b t), real_inner_comm (z n t) (b t)]
  have hl : ∫ t, ⟪d t - b t, w t⟫ ∂ν = ∫ t, ⟪b t, v t⟫ ∂ν := by
    refine tendsto_nhds_unique (c2 _ hdb) ?_
    have := (c1 _ hb).sub (he0.mul (c2 _ hb))
    rw [zero_mul, sub_zero] at this
    exact this.congr fun n => (hn n).symm
  have hzero : ∫ t, ‖d t‖ ^ 2 ∂ν = 0 := by
    have e1 : ∀ t, ‖d t‖ ^ 2 = ⟪d t - b t, w t⟫ - ⟪b t, v t⟫ := by
      intro t
      have h1 : yG 𝒢 1 (v t + w t) (Y (v t + w t)) := h𝒢.yos_spec one_pos _
      have h2 := h𝒢.symm _ h1 _ (hbG t)
      have h3 : Y (v t + w t) = w t - d t := by simp [d]
      rw [h3] at h2
      have h4 : v t + w t - (1 : ℝ) • (w t - d t) = v t + d t := by rw [one_smul]; abel
      rw [h4] at h2
      simp only [inner_sub_left, inner_sub_right, inner_add_left, real_inner_self_eq_norm_sq]
          at h2 ⊢
      rw [real_inner_comm (w t) (d t), real_inner_comm (w t) (b t), real_inner_comm (v t) (b t)]
      linarith
    simp only [e1]
    rw [integral_sub (integrable_inner_L2 hdb hw) (integrable_inner_L2 hb hv), hl, sub_self]
  rw [integral_eq_zero_iff_of_nonneg (fun t => by positivity)
    (hd.integrable_norm_pow two_ne_zero)] at hzero
  filter_upwards [hzero] with t ht
  have h1 : d t = 0 := by simpa using ht
  have h2 : yG 𝒢 1 (v t + w t) (Y (v t + w t)) := h𝒢.yos_spec one_pos _
  have h3 : Y (v t + w t) = w t := (sub_eq_zero.1 h1).symm
  rw [h3] at h2
  simpa [yG] using h2

/-- Limits of curves in the graphs of `A_{e n}` with uniform bounds. -/
private theorem curve_limit (hK : Cpt 𝒢) {T C : ℝ} (hT : 0 ≤ T) {e : ℕ → ℝ} (he : ∀ n, 0 ≤ e n)
    (he0 : Tendsto e atTop (𝓝 0)) {u u' z : ℕ → ℝ → H} {u₀ : H}
    (h : ∀ n, Traj 𝒢 (e n) T (u n) (u' n) (z n)) (h0 : ∀ n, u n 0 = u₀)
    (hb : ∀ n, BT T C (u n) (u' n) (z n)) {v' w : ℝ → H}
    (hv' : MemLp v' 2 (volume.restrict (Ioc 0 T))) (hw : MemLp w 2 (volume.restrict (Ioc 0 T)))
    (c1 : WC (volume.restrict (Ioc 0 T)) u' v') (c2 : WC (volume.restrict (Ioc 0 T)) z w) :
    Traj 𝒢 0 T (fun t => u₀ + ∫ s in (0 : ℝ)..t, v' s) v' w ∧
    (∀ t ∈ Icc 0 T, ∀ g, Tendsto (fun n => ⟪g, u n t⟫) atTop (𝓝 ⟪g, u₀ + ∫ s in (0 : ℝ)..t, v' s⟫))
        ∧
    ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), Tendsto (fun n => u n t) atTop
      (𝓝 (u₀ + ∫ s in (0 : ℝ)..t, v' s)) := by
  have hi : IntervalIntegrable v' volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    exact hv'.integrable one_le_two
  have hP := Prim.ofIntegral hi u₀
  have hw1 := fun t ht g => weak_pointwise (fun n => (h n).prim) h0 hi c1 (t := t) ht g
  have hst : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), Tendsto (fun n => u n t) atTop
      (𝓝 (u₀ + ∫ s in (0 : ℝ)..t, v' s)) := by
    filter_upwards [ae_all_iff.2 fun n => (h n).graph, ae_all_iff.2 fun n => (hb n).form,
      ae_restrict_mem measurableSet_Ioc] with t h1 h2 ht
    have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
    have h3 : ∀ n, e n * ‖z n t‖ ^ 2 ≤ C := fun n => (h𝒢.yG_nonneg (h1 n)).trans (h2 n)
    have h4 : Tendsto (fun n => e n • z n t) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h5 : Tendsto (fun n => √(e n * C)) atTop (𝓝 0) := by
        have := (he0.mul_const C).sqrt
        simpa using this
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h5
      refine Real.le_sqrt_of_sq_le ?_
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have := mul_le_mul_of_nonneg_left (h3 n) (he n)
      linarith
    obtain ⟨B, hB⟩ := h4.norm.bddAbove_range
    have hB' : ∀ n, ‖e n • z n t‖ ≤ B := fun n => hB ⟨n, rfl⟩
    have h6 := hK (C + |B|) (fun n => u n t - e n • z n t) (fun n => z n t)
      (u₀ + ∫ s in (0 : ℝ)..t, v' s) (fun n => h1 n)
      (fun n => (norm_sub_le _ _).trans (add_le_add ((hb n).sup t ht')
          ((hB' n).trans (le_abs_self B))))
      (fun n => by
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
        have := mul_nonneg (he n) (sq_nonneg ‖z n t‖)
        linarith [h2 n, abs_nonneg B])
      (fun g => by
        have := (hw1 t ht' g).sub ((tendsto_const_nhds (x := g)).inner h4)
        simp only [inner_zero_right, sub_zero] at this
        exact this.congr fun n => by rw [inner_sub_right])
    have := h6.add h4
    simpa using this
  have hcv := hP.continuousOn hT
  have hm : ∀ n, AEStronglyMeasurable (u n) (volume.restrict (Ioc 0 T)) := fun n =>
    (((h n).prim.continuousOn hT).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hbd : ∀ n, ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖u n t‖ ≤ C := fun n => by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (hb n).sup t ⟨ht.1.le, ht.2⟩
  have hum : ∀ n, MemLp (u n) 2 (volume.restrict (Ioc 0 T)) := fun n =>
    MemLp.of_bound (hm n) C (hbd n)
  have hvm : MemLp (fun t => u₀ + ∫ s in (0 : ℝ)..t, v' s) 2 (volume.restrict (Ioc 0 T)) := by
    refine MemLp.of_bound ((hcv.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C
        ?_
    filter_upwards [hst, ae_restrict_mem measurableSet_Ioc] with t h1 ht
    exact le_of_tendsto' h1.norm fun n => (hb n).sup t ⟨ht.1.le, ht.2⟩
  have hG := graph_limit h𝒢 he0 hum (fun n => (h n).dz) hvm hw (fun n => (h n).graph)
    (WC.of_ae hm hbd hst) c2
  exact ⟨⟨hP, hv', hw, by simpa [yG] using hG⟩, hw1, hst⟩

end

/-! ### Weak limits of solutions of the abstract system -/

section

open MeasureTheory Set Filter
open scoped Topology NNReal RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The limit curve `v` of the curves `u n`, with derivative `v'` and operator part `w`. -/
private structure Lim (𝒢 : Submodule ℝ (H × H)) (T : ℝ) (u u' z : ℕ → ℝ → H) (v v' w : ℝ → H) : Prop
    where
  traj : Traj 𝒢 0 T v v' w
  init : ∀ n, v 0 = u n 0
  weak : ∀ t ∈ Icc 0 T, ∀ g, Tendsto (fun n => ⟪g, u n t⟫) atTop (𝓝 ⟪g, v t⟫)
  strong : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), Tendsto (fun n => u n t) atTop (𝓝 (v t))
  d : WC (volume.restrict (Ioc 0 T)) u' v'
  z : WC (volume.restrict (Ioc 0 T)) z w

omit [CompleteSpace H] in
private theorem Lim.subseq {𝒢 : Submodule ℝ (H × H)} {T : ℝ} {u u' z : ℕ → ℝ → H} {v v' w : ℝ → H}
    (h : Lim 𝒢 T u u' z v v' w) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    Lim 𝒢 T (fun n => u (ψ n)) (fun n => u' (ψ n)) (fun n => z (ψ n)) v v' w :=
  ⟨h.traj, fun _ => h.init _, fun t ht g => (h.weak t ht g).comp hψ.tendsto_atTop,
    h.strong.mono fun _ ht => ht.comp hψ.tendsto_atTop, h.d.subseq hψ, h.z.subseq hψ⟩

variable {𝒢 : Submodule ℝ (H × H)} (h𝒢 : SA 𝒢)
include h𝒢

private theorem exists_lim (hK : Cpt 𝒢) {T C : ℝ} (hT : 0 ≤ T) {e : ℕ → ℝ} (he : ∀ n, 0 ≤ e n)
    (he0 : Tendsto e atTop (𝓝 0)) {u u' z : ℕ → ℝ → H} {u₀ : H}
    (h : ∀ n, Traj 𝒢 (e n) T (u n) (u' n) (z n)) (h0 : ∀ n, u n 0 = u₀)
    (hb : ∀ n, BT T C (u n) (u' n) (z n)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ v v' w,
      Lim 𝒢 T (fun n => u (ψ n)) (fun n => u' (ψ n)) (fun n => z (ψ n)) v v' w := by
  have hc : ∀ f : ℝ → H, ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2 = ∫ t in Ioc 0 T, ‖f t‖ ^ 2 := fun f =>
    intervalIntegral.integral_of_le hT
  obtain ⟨v', hv', ψ₁, h₁, c₁⟩ := WC.exists_subseq (fun n => (h n).du) (C := C)
    (fun n => (hc _).symm.trans_le (hb n).du)
  obtain ⟨w, hw, ψ₂, h₂, c₂⟩ := WC.exists_subseq (fun n => (h (ψ₁ n)).dz) (C := C)
    (fun n => (hc _).symm.trans_le (hb (ψ₁ n)).dz)
  have hψ := h₁.comp h₂
  obtain ⟨t1, t2, t3⟩ := curve_limit h𝒢 hK hT (e := fun n => e (ψ₁ (ψ₂ n))) (fun n => he _)
    (he0.comp hψ.tendsto_atTop) (fun n => h _) (fun n => h0 _) (fun n => hb _) hv' hw
    (c₁.subseq h₂) c₂
  exact ⟨_, hψ, _, v', w, t1, fun n => by simp [h0], t2, t3, c₁.subseq h₂, c₂⟩

omit [CompleteSpace H] h𝒢 in
/-- The equations pass to the limit. -/
private theorem sys_limit {T α β χ C : ℝ} (hT : 0 ≤ T) {f : H → H} (hf : ∃ K : ℝ≥0,
    LipschitzWith K f)
    {e : ℕ → ℝ} {μ μ' zμ φ φ' zφ σ σ' zσ n₁ n₂ : ℕ → ℝ → H} {m m' zm p p' zp s s' zs N₁ N₂ : ℝ → H}
    (hS : ∀ n, Sys 𝒢 (e n) T α β χ f (μ n) (μ' n) (zμ n) (φ n) (φ' n) (zφ n) (σ n) (σ' n) (zσ n)
      (n₁ n) (n₂ n))
    (bμ : ∀ n, ∀ t ∈ Icc 0 T, ‖μ n t‖ ≤ C) (bφ : ∀ n, ∀ t ∈ Icc 0 T, ‖φ n t‖ ≤ C)
    (bσ : ∀ n, ∀ t ∈ Icc 0 T, ‖σ n t‖ ≤ C)
    (Lμ : Lim 𝒢 T μ μ' zμ m m' zm) (Lφ : Lim 𝒢 T φ φ' zφ p p' zp) (Lσ : Lim 𝒢 T σ σ' zσ s s' zs)
    (hN₁ : MemLp N₁ 2 (volume.restrict (Ioc 0 T))) (hN₂ : MemLp N₂ 2 (volume.restrict (Ioc 0 T)))
    (c₁ : WC (volume.restrict (Ioc 0 T)) n₁ N₁) (c₂ : WC (volume.restrict (Ioc 0 T)) n₂ N₂) :
    Sys 𝒢 0 T α β χ f m m' zm p p' zp s s' zs N₁ N₂ := by
  obtain ⟨K, hK⟩ := hf
  set ν := volume.restrict (Ioc 0 T)
  have mU : ∀ {u u' z : ℝ → H} {ε : ℝ}, Traj 𝒢 ε T u u' z → AEStronglyMeasurable u ν := fun h =>
    ((h.prim.continuousOn hT).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have mL : ∀ {u u' z : ℝ → H} {ε : ℝ}, Traj 𝒢 ε T u u' z → MemLp u 2 ν := fun h => by
    obtain ⟨B, hB⟩ :=
        (isCompact_Icc.image_of_continuousOn (h.prim.continuousOn hT)).isBounded.exists_norm_le
    refine MemLp.of_bound (mU h) B ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hB _ ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩
  have wS : ∀ {u u' z : ℕ → ℝ → H} {v v' w : ℝ → H} (_ : Lim 𝒢 T u u' z v v' w)
      (_ : ∀ n, AEStronglyMeasurable (u n) ν) (_ : ∀ n, ∀ t ∈ Icc 0 T, ‖u n t‖ ≤ C), WC ν u v := by
    intro u u' z v v' w hL hm hb
    refine WC.of_ae (C := C) hm (fun n => ?_) hL.strong
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hb n t ⟨ht.1.le, ht.2⟩
  have cμ := wS Lμ (fun n => mU (hS n).hμ) bμ
  have cσ := wS Lσ (fun n => mU (hS n).hσ) bσ
  have hfb : ∀ x, ‖f x‖ ≤ K * ‖x‖ + ‖f 0‖ := fun x => by
    have h1 := hK.dist_le_mul x 0
    rw [dist_eq_norm, dist_zero_right] at h1
    calc ‖f x‖ = ‖(f x - f 0) + f 0‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 le_rfl)
  have cf : WC ν (fun n t => f (φ n t)) (fun t => f (p t)) := by
    refine WC.of_ae (C := K * C + ‖f 0‖) (fun n => hK.continuous.comp_aestronglyMeasurable
        (mU (hS n).hφ))
      (fun n => ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (hfb _).trans (add_le_add (mul_le_mul_of_nonneg_left (bφ n t ⟨ht.1.le, ht.2⟩) K.2)
          le_rfl)
    · filter_upwards [Lφ.strong] with t ht using (hK.continuous.tendsto _).comp ht
  have fL : ∀ {u : ℝ → H}, MemLp u 2 ν → MemLp (fun t => f (u t)) 2 ν := fun {u} hu => by
    refine MemLp.mono' ((hu.norm.const_mul (K : ℝ)).add (memLp_const ‖f 0‖))
      (hK.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable) (.of_forall fun t => hfb _)
  refine ⟨Lμ.traj, Lφ.traj, Lσ.traj, hN₁, hN₂, ?_, ?_, ?_⟩
  · refine WC.unique (((Lμ.d.smul α).add Lφ.d (fun n => (hS n).hμ.du.const_smul α)
      (fun n => (hS n).hφ.du) (Lμ.traj.du.const_smul α) Lφ.traj.du).add Lμ.z
      (fun n => ((hS n).hμ.du.const_smul α).add (hS n).hφ.du) (fun n => (hS n).hμ.dz)
      ((Lμ.traj.du.const_smul α).add Lφ.traj.du) Lμ.traj.dz) c₁
      (((Lμ.traj.du.const_smul α).add Lφ.traj.du).add Lμ.traj.dz) hN₁ fun n => (hS n).e1
  · refine WC.unique (((Lφ.d.smul β).add Lφ.z (fun n => (hS n).hφ.du.const_smul β)
      (fun n => (hS n).hφ.dz) (Lφ.traj.du.const_smul β) Lφ.traj.dz).add cf
      (fun n => ((hS n).hφ.du.const_smul β).add (hS n).hφ.dz) (fun n => fL (mL (hS n).hφ))
      ((Lφ.traj.du.const_smul β).add Lφ.traj.dz) (fL (mL Lφ.traj)))
      (cμ.add (cσ.smul χ) (fun n => mL (hS n).hμ) (fun n => (mL (hS n).hσ).const_smul χ)
        (mL Lμ.traj) ((mL Lσ.traj).const_smul χ))
      (((Lφ.traj.du.const_smul β).add Lφ.traj.dz).add (fL (mL Lφ.traj)))
      ((mL Lμ.traj).add ((mL Lσ.traj).const_smul χ)) fun n => (hS n).e2
  · exact WC.unique (Lσ.d.add Lσ.z (fun n => (hS n).hσ.du) (fun n => (hS n).hσ.dz) Lσ.traj.du
      Lσ.traj.dz) ((Lφ.z.smul χ).add c₂ (fun n => (hS n).hφ.dz.const_smul χ) (fun n => (hS n).hn₂)
      (Lφ.traj.dz.const_smul χ) hN₂) (Lσ.traj.du.add Lσ.traj.dz)
      ((Lφ.traj.dz.const_smul χ).add hN₂) fun n => (hS n).e3

end

/-! ### Existence for the abstract system -/

section

open MeasureTheory Set Filter
open scoped Topology NNReal RealInnerProductSpace

/-- Uniformly Lipschitz families. -/
private def UL {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] (g : ℝ → X → Y) : Prop :=
  ∃ K : ℝ≥0, ∀ t, LipschitzWith K (g t)

namespace UL

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

omit [NormedSpace ℝ Y] in
private theorem add {g h : ℝ → X → Y} (hg : UL g) (hh : UL h) : UL fun t x => g t x + h t x := by
  obtain ⟨K, hK⟩ := hg
  obtain ⟨L, hL⟩ := hh
  exact ⟨K + L, fun t => (hK t).add (hL t)⟩

omit [NormedSpace ℝ Y] in
private theorem sub {g h : ℝ → X → Y} (hg : UL g) (hh : UL h) : UL fun t x => g t x - h t x := by
  obtain ⟨K, hK⟩ := hg
  obtain ⟨L, hL⟩ := hh
  exact ⟨K + L, fun t => (hK t).sub (hL t)⟩

private theorem clm (L : Y →L[ℝ] Z) {g : ℝ → X → Y} (hg : UL g) : UL fun t x => L (g t x) := by
  obtain ⟨K, hK⟩ := hg
  exact ⟨‖L‖₊ * K, fun t => L.lipschitzWith.comp (hK t)⟩

private theorem smul (c : ℝ) {g : ℝ → X → Y} (hg : UL g) : UL fun t x => c • g t x :=
  hg.clm (c • ContinuousLinearMap.id ℝ Y)

omit [NormedSpace ℝ Y] [NormedSpace ℝ Z] in
private theorem prodMk {g : ℝ → X → Y} {h : ℝ → X → Z} (hg : UL g) (hh : UL h) :
    UL fun t x => (g t x, h t x) := by
  obtain ⟨K, hK⟩ := hg
  obtain ⟨L, hL⟩ := hh
  exact ⟨max K L, fun t => (hK t).prodMk (hL t)⟩

end UL

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem InitB.mono {𝒢 : Submodule ℝ (H × H)} {h𝒢 : SA 𝒢} {M M' : ℝ} (hM : M ≤ M') {u : H}
    (h : InitB h𝒢 M u) :
    InitB h𝒢 M' u := ⟨h.1.trans hM, fun δ hδ => (h.2 δ hδ).trans hM⟩

variable [SecondCountableTopology H] {𝒢 : Submodule ℝ (H × H)} (h𝒢 : SA 𝒢)
include h𝒢

/-- The regularized system has a solution. -/
private theorem exists_reg {T α β χ : ℝ} (hT : 0 ≤ T) (hα : 0 < α) (hβ : 0 < β) {f : H → H}
    (hf : ∃ K : ℝ≥0, LipschitzWith K f) {n₁ n₂ : ℝ → H × H × H → H} (L₁ : UL n₁) (L₂ : UL n₂)
    (m₁ : ∀ x, StronglyMeasurable fun t => n₁ t x) (m₂ : ∀ x, StronglyMeasurable fun t => n₂ t x)
    {B : ℝ} (B₁ : ∀ t, ‖n₁ t 0‖ ≤ B) (B₂ : ∀ t, ‖n₂ t 0‖ ≤ B) (μ₀ φ₀ σ₀ : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ μ' zμ φ φ' zφ σ σ' zσ : ℝ → H, Sys 𝒢 ε T α β χ f μ μ' zμ φ φ' zφ σ σ' zσ
      (fun t => n₁ t (μ t, φ t, σ t)) (fun t => n₂ t (μ t, φ t, σ t)) ∧
      μ 0 = μ₀ ∧ φ 0 = φ₀ ∧ σ 0 = σ₀ := by
  let Y := h𝒢.yos hε
  let π₁ : H × H × H →L[ℝ] H := .fst ℝ H (H × H)
  let π₂ : H × H × H →L[ℝ] H := (ContinuousLinearMap.fst ℝ H H).comp (.snd ℝ H (H × H))
  let π₃ : H × H × H →L[ℝ] H := (ContinuousLinearMap.snd ℝ H H).comp (.snd ℝ H (H × H))
  let dp : ℝ → H × H × H → H := fun _ x => β⁻¹ • ((x.1 + χ • x.2.2) - f x.2.1 - Y x.2.1)
  let dm : ℝ → H × H × H → H := fun t x => α⁻¹ • (n₁ t x - dp t x - Y x.1)
  let ds : ℝ → H × H × H → H := fun t x => (χ • Y x.2.1 + n₂ t x) - Y x.2.2
  have uid : UL fun (_ : ℝ) (x : H × H × H) => x := ⟨1, fun _ => LipschitzWith.id⟩
  have u1 : UL fun (_ : ℝ) (x : H × H × H) => x.1 := uid.clm π₁
  have u2 : UL fun (_ : ℝ) (x : H × H × H) => x.2.1 := uid.clm π₂
  have u3 : UL fun (_ : ℝ) (x : H × H × H) => x.2.2 := uid.clm π₃
  have uf : UL fun (_ : ℝ) (x : H × H × H) => f x.2.1 := by
    obtain ⟨K, hK⟩ := hf
    obtain ⟨L, hL⟩ := u2
    exact ⟨K * L, fun t => hK.comp (hL t)⟩
  have udp : UL dp := (((u1.add (u3.smul χ)).sub uf).sub (u2.clm Y)).smul β⁻¹
  have udm : UL dm := ((L₁.sub udp).sub (u1.clm Y)).smul α⁻¹
  have uds : UL ds := (((u2.clm Y).smul χ).add L₂).sub (u3.clm Y)
  let F : ℝ → H × H × H → H × H × H := fun t x => (dm t x, dp t x, ds t x)
  have uF : UL F := udm.prodMk (udp.prodMk uds)
  obtain ⟨K, hF⟩ := uF
  have mp : ∀ x, StronglyMeasurable fun t => dp t x := fun x => stronglyMeasurable_const
  have mm : ∀ x, StronglyMeasurable fun t => dm t x := fun x =>
    ((((m₁ x).sub (mp x))).sub stronglyMeasurable_const).const_smul α⁻¹
  have ms : ∀ x, StronglyMeasurable fun t => ds t x := fun x =>
    (stronglyMeasurable_const.add (m₂ x)).sub stronglyMeasurable_const
  have mF : ∀ x, StronglyMeasurable fun t => F t x := fun x =>
    (mm x).prodMk ((mp x).prodMk (ms x))
  have bp : ∀ t, ‖dp t 0‖ ≤ ‖dp 0 0‖ := fun t => le_rfl
  have bm : ∀ t, ‖dm t 0‖ ≤ ‖α⁻¹‖ * (B + ‖dp 0 0‖) := fun t => by
    simp only [dm, norm_smul, Prod.fst_zero, map_zero, sub_zero]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (B₁ t) (bp t)))
        (norm_nonneg _)
  have bs : ∀ t, ‖ds t 0‖ ≤ B := fun t => by
    simp only [ds, Prod.snd_zero, Prod.fst_zero, map_zero, smul_zero, sub_zero, zero_add]
    exact B₂ t
  have bF : ∀ t, ‖F t 0‖ ≤ max (‖α⁻¹‖ * (B + ‖dp 0 0‖)) (max ‖dp 0 0‖ B) := fun t => by
    simp only [F, Prod.norm_mk]
    exact max_le_max (bm t) (max_le_max (bp t) (bs t))
  obtain ⟨x, hxc, hx0, hx⟩ := ode_exists hF mF bF hT (μ₀, φ₀, σ₀)
  have p1 := hx.clm π₁
  have p2 := hx.clm π₂
  have p3 := hx.clm π₃
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).image hxc |>.isBounded.exists_norm_le
  have hR' : ∀ t ∈ Icc 0 T, ‖x t‖ ≤ R := fun t ht => hR _ ⟨t, ht, rfl⟩
  have fin : ∀ (g : ℝ → H × H × H → H), UL g → (∀ y, StronglyMeasurable fun t => g t y) →
      (∃ B, ∀ t, ‖g t 0‖ ≤ B) → MemLp (fun t => g t (x t)) 2 (volume.restrict (Ioc 0 T)) := by
    rintro g ⟨L, hL⟩ hm ⟨B', hB'⟩
    refine MemLp.of_bound (sm_comp hL hm hxc).aestronglyMeasurable (L * R + B') ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h1 := (hL t).dist_le_mul (x t) 0
    rw [dist_eq_norm, dist_zero_right] at h1
    calc ‖g t (x t)‖ = ‖(g t (x t) - g t 0) + g t 0‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (h1.trans
        (mul_le_mul_of_nonneg_left (hR' t ⟨ht.1.le, ht.2⟩) L.2)) (hB' t))
  have zz : ∀ (π : H × H × H →L[ℝ] H), MemLp (fun t => Y (π (x t))) 2 (volume.restrict (Ioc 0 T)) :=
    fun π => fin (fun _ y => Y (π y)) ((uid.clm π).clm Y) (fun _ => stronglyMeasurable_const)
      ⟨0, fun _ => by simp⟩
  refine ⟨fun t => (x t).1, fun t => dm t (x t), fun t => Y (x t).1, fun t => (x t).2.1,
    fun t => dp t (x t), fun t => Y (x t).2.1, fun t => (x t).2.2, fun t => ds t (x t),
    fun t => Y (x t).2.2, ⟨⟨p1, fin dm udm mm ⟨_, bm⟩, zz π₁, .of_forall fun t => h𝒢.yos_spec hε _⟩,
    ⟨p2, fin dp udp mp ⟨_, bp⟩, zz π₂, .of_forall fun t => h𝒢.yos_spec hε _⟩,
    ⟨p3, fin ds uds ms ⟨_, bs⟩, zz π₃, .of_forall fun t => h𝒢.yos_spec hε _⟩,
    fin n₁ L₁ m₁ ⟨_, B₁⟩, fin n₂ L₂ m₂ ⟨_, B₂⟩, .of_forall fun t => ?_, .of_forall fun t => ?_,
    .of_forall fun t => ?_⟩, ?_, ?_, ?_⟩
  · simp only [dm, smul_smul, mul_inv_cancel₀ hα.ne', one_smul]
    abel
  · simp only [dp, smul_smul, mul_inv_cancel₀ hβ.ne', one_smul]
    abel
  · simp only [ds]
    abel
  · exact congrArg (fun y => y.1) hx0
  · exact congrArg (fun y => y.2.1) hx0
  · exact congrArg (fun y => y.2.2) hx0

/-- **Existence for the abstract truncated system.** -/
private theorem exists_sys (hK : Cpt 𝒢) {T α β χ c C₀ : ℝ} (hT : 0 ≤ T) (hα : 0 < α) (hβ : 0 < β)
    (hC₀ : 0 ≤ C₀) {f : H → H} {Φ : H → ℝ} (hf : Pot 𝒢 f Φ c)
    {n₁ n₂ : ℝ → H × H × H → H} (L₁ : UL n₁) (L₂ : UL n₂)
    (m₁ : ∀ x, StronglyMeasurable fun t => n₁ t x) (m₂ : ∀ x, StronglyMeasurable fun t => n₂ t x)
    (g₁ : ∀ t x, ‖n₁ t x‖ ≤ C₀ * (1 + ‖x.1‖ + ‖x.2.1‖ + ‖x.2.2‖))
    (g₂ : ∀ t x, ‖n₂ t x‖ ≤ C₀ * (1 + ‖x.1‖ + ‖x.2.1‖ + ‖x.2.2‖)) {μ₀ φ₀ σ₀ : H} {M : ℝ}
    (iμ : InitB h𝒢 M μ₀) (iφ : InitB h𝒢 M φ₀) (iσ : InitB h𝒢 M σ₀) :
    ∃ μ μ' zμ φ φ' zφ σ σ' zσ : ℝ → H, Sys 𝒢 0 T α β χ f μ μ' zμ φ φ' zφ σ σ' zσ
      (fun t => n₁ t (μ t, φ t, σ t)) (fun t => n₂ t (μ t, φ t, σ t)) ∧
      μ 0 = μ₀ ∧ φ 0 = φ₀ ∧ σ 0 = σ₀ := by
  set M₀ := M + ‖f 0‖ + ‖f φ₀‖ with hM₀
  have hM : 0 ≤ M := (norm_nonneg _).trans iμ.1
  have hMM : M ≤ M₀ := by rw [hM₀]; linarith [norm_nonneg (f 0), norm_nonneg (f φ₀)]
  obtain ⟨C, hC, hap⟩ := apriori h𝒢 (χ := χ) hT hα hβ hf.c_nonneg hC₀ (hM.trans hMM)
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have he : ∀ n, 0 < e n := fun n => by positivity
  have he0 : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have b1 : ∀ t, ‖n₁ t 0‖ ≤ C₀ := fun t => by simpa using g₁ t 0
  have b2 : ∀ t, ‖n₂ t 0‖ ≤ C₀ := fun t => by simpa using g₂ t 0
  choose μ μ' zμ φ φ' zφ σ σ' zσ hS i1 i2 i3 using fun n => exists_reg h𝒢 (χ :=
      χ) hT hα hβ hf.lip L₁ L₂ m₁ m₂
    b1 b2 μ₀ φ₀ σ₀ (he n)
  have hB := fun n => hap (e n) (he n).le f Φ hf _ _ _ _ _ _ _ _ _ _ _ (hS n)
    (.of_forall fun t => ⟨g₁ t _, g₂ t _⟩) (by rw [i1]; exact iμ.mono hMM)
    (by rw [i2]; exact iφ.mono hMM) (by rw [i3]; exact iσ.mono hMM)
    (by rw [hM₀]; linarith [norm_nonneg (f φ₀)]) (by rw [i2, hM₀]; linarith [norm_nonneg (f 0)])
  obtain ⟨ψ₁, h₁, m, m', zm, Lm⟩ := exists_lim h𝒢 hK hT (fun n => (he n).le) he0
    (fun n => (hS n).hμ) i1 (fun n => (hB n).1)
  obtain ⟨ψ₂, h₂, p, p', zp, Lp⟩ := exists_lim h𝒢 hK hT (e :=
      fun n => e (ψ₁ n)) (fun n => (he _).le)
    (he0.comp h₁.tendsto_atTop) (fun n => (hS (ψ₁ n)).hφ) (fun n => i2 _) (fun n => (hB (ψ₁ n)).2.1)
  obtain ⟨ψ₃, h₃, s, s', zs, Ls⟩ := exists_lim h𝒢 hK hT (e := fun n => e (ψ₁ (ψ₂ n)))
      (fun n => (he _).le)
    (he0.comp (h₁.comp h₂).tendsto_atTop) (fun n => (hS (ψ₁ (ψ₂ n))).hσ) (fun n => i3 _)
    (fun n => (hB (ψ₁ (ψ₂ n))).2.2)
  have Lm' := (Lm.subseq h₂).subseq h₃
  have Lp' := Lp.subseq h₃
  have mU : ∀ {u u' z : ℝ → H} {ε : ℝ}, Traj 𝒢 ε T u u' z → AEStronglyMeasurable u
      (volume.restrict (Ioc 0 T)) := fun h =>
    ((h.prim.continuousOn hT).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have src : ∀ g : ℝ → H × H × H → H, UL g →
      (∀ t x, ‖g t x‖ ≤ C₀ * (1 + ‖x.1‖ + ‖x.2.1‖ + ‖x.2.2‖)) →
      (∀ n, AEStronglyMeasurable (fun t => g t (μ n t, φ n t, σ n t)) (volume.restrict (Ioc 0 T))) →
      MemLp (fun t => g t (m t, p t, s t)) 2 (volume.restrict (Ioc 0 T)) ∧
      WC (volume.restrict (Ioc 0 T)) (fun n t => g t (μ (ψ₁ (ψ₂ (ψ₃ n))) t, φ (ψ₁ (ψ₂ (ψ₃ n))) t,
        σ (ψ₁ (ψ₂ (ψ₃ n))) t)) (fun t => g t (m t, p t, s t)) := by
    rintro g ⟨K, hK⟩ hg hm
    have hl : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), Tendsto (fun n => g t (μ (ψ₁ (ψ₂ (ψ₃ n))) t,
        φ (ψ₁ (ψ₂ (ψ₃ n))) t, σ (ψ₁ (ψ₂ (ψ₃ n))) t)) atTop (𝓝 (g t (m t, p t, s t))) := by
      filter_upwards [Lm'.strong, Lp'.strong, Ls.strong] with t a b c
      exact ((hK t).continuous.tendsto _).comp (a.prodMk_nhds (b.prodMk_nhds c))
    have hb : ∀ n, ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖g t (μ n t, φ n t, σ n t)‖ ≤ C₀ *
        (1 + 3 * C) := by
      intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
      refine (hg _ _).trans (mul_le_mul_of_nonneg_left ?_ hC₀)
      simp only
      linarith [(hB n).1.sup t ht', (hB n).2.1.sup t ht', (hB n).2.2.sup t ht']
    refine ⟨MemLp.of_bound (aestronglyMeasurable_of_tendsto_ae atTop (fun n => hm _) hl)
      (C₀ * (1 + 3 * C)) ?_, WC.of_ae (fun n => hm _) (fun n => hb _) hl⟩
    filter_upwards [hl, ae_all_iff.2 hb] with t a b
    exact le_of_tendsto' a.norm fun n => b _
  obtain ⟨r1, r2⟩ := src n₁ L₁ g₁ fun n => (hS n).hn₁.aestronglyMeasurable
  obtain ⟨r3, r4⟩ := src n₂ L₂ g₂ fun n => (hS n).hn₂.aestronglyMeasurable
  refine ⟨m, m', zm, p, p', zp, s, s', zs, sys_limit (C :=
      C) hT hf.lip (fun n => hS (ψ₁ (ψ₂ (ψ₃ n))))
    (fun n => (hB _).1.sup) (fun n => (hB _).2.1.sup) (fun n => (hB _).2.2.sup) Lm' Lp' Ls r1 r3 r2
        r4,
    ?_, ?_, ?_⟩
  · rw [Lm'.init 0, i1]
  · rw [Lp'.init 0, i2]
  · rw [Ls.init 0, i3]

end

/-! ### Lipschitz bounds in time -/

section

open MeasureTheory Set Filter
open scoped Topology NNReal RealInnerProductSpace

/-- Gronwall inequality with an integrable forcing. -/
private theorem Prim.gronwall' {T : ℝ} {y y' g : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (h : Prim T y y')
    (hT : 0 ≤ T)
    (hg : IntervalIntegrable g volume 0 T) (hg0 : ∀ t, 0 ≤ g t)
    (hle : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), y' t ≤ b * y t + g t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    y t ≤ Real.exp (b * t) * (y 0 + ∫ s in (0 : ℝ)..T, g s) := by
  have hG := Prim.ofIntegral hg 0
  have hP := (h.sub hG).add (Prim.const T (∫ s in (0 : ℝ)..T, g s))
  have hn : ∀ t ∈ Icc 0 T, ∫ s in (0 : ℝ)..t, g s ≤ ∫ s in (0 : ℝ)..T, g s := fun t ht =>
    intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 (.of_forall fun s => hg0 s) hg
  have := hP.gronwall le_rfl hb hT (by
    filter_upwards [hle, ae_restrict_mem measurableSet_Ioc] with s hs hsT
    have h1 := hn s ⟨hsT.1.le, hsT.2⟩
    have h2 := mul_le_mul_of_nonneg_left h1 hb
    simp only [zero_add, add_zero]
    linarith) ht
  simp only [zero_add, intervalIntegral.integral_same, sub_zero, zero_mul, add_zero] at this
  linarith [hn t ht]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Contraction estimate for monotone evolution equations. -/
private theorem contr {β c T : ℝ} (hβ : 0 < β) (hc : 0 ≤ c) {S : ℝ} (hS : 0 ≤ S) (hST : S ≤ T)
    {w w' ζ r : ℝ → H} (hw : Prim S w w') (hr : IntervalIntegrable r volume 0 S)
    (e : ∀ᵐ t ∂(volume.restrict (Ioc 0 S)), β • w' t + ζ t = r t)
    (hm : ∀ᵐ t ∂(volume.restrict (Ioc 0 S)), -(c * ‖w t‖ ^ 2) ≤ ⟪ζ t, w t⟫) {t : ℝ}
    (ht : t ∈ Icc 0 S) :
    ‖w t‖ ≤ Real.exp (2 * β⁻¹ * c * T) * (‖w 0‖ + 2 * β⁻¹ * ∫ s in (0 : ℝ)..S, ‖r s‖) := by
  have hβi : 0 < β⁻¹ := inv_pos.2 hβ
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 hS⟩
      (hw.continuousOn hS).norm
  set m := ‖w t₀‖ with hm0
  have hmn : 0 ≤ m := norm_nonneg _
  have hle : ∀ s ∈ Icc 0 S, ‖w s‖ ≤ m := fun s hs => hmax hs
  have h1 := (hw.normSq hS).gronwall' (b := 2 * β⁻¹ * c) (g := fun s => 2 * β⁻¹ * m * ‖r s‖)
    (by positivity) hS (hr.norm.const_mul _) (fun s => by positivity) (by
      filter_upwards [e, hm, ae_restrict_mem measurableSet_Ioc] with s h1 h2 hs
      have h3 := congrArg (fun v => ⟪w s, v⟫) h1
      simp only [inner_add_right, inner_smul_right] at h3
      have h4 : ⟪w s, r s⟫ ≤ m * ‖r s‖ := (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hle s ⟨hs.1.le, hs.2⟩) (norm_nonneg _))
      have h5 : ⟪w s, ζ s⟫ = ⟪ζ s, w s⟫ := real_inner_comm _ _
      have h6 : β * ⟪w s, w' s⟫ ≤ m * ‖r s‖ + c * ‖w s‖ ^ 2 := by linarith
      have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 2 * β⁻¹)
      have h8 : 2 * β⁻¹ * (β * ⟪w s, w' s⟫) = 2 * ⟪w s, w' s⟫ := by field_simp
      linarith) ht₀
  rw [intervalIntegral.integral_const_mul] at h1
  set R := ∫ s in (0 : ℝ)..S, ‖r s‖
  have hR : 0 ≤ R := intervalIntegral.integral_nonneg hS fun s _ => norm_nonneg _
  set X := Real.exp (2 * β⁻¹ * c * T)
  have hX : Real.exp (2 * β⁻¹ * c * t₀) ≤ X :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (ht₀.2.trans hST) (by positivity))
  have hX0 : 0 < X := Real.exp_pos _
  have h0m : ‖w 0‖ ≤ m := hle 0 ⟨le_rfl, hS⟩
  have h2 : ‖w 0‖ ^ 2 + 2 * β⁻¹ * m * R ≤ m * (‖w 0‖ + 2 * β⁻¹ * R) := by
    have : ‖w 0‖ ^ 2 ≤ m * ‖w 0‖ := by
      rw [sq]; exact mul_le_mul_of_nonneg_right h0m (norm_nonneg _)
    linarith
  have h3 : m * m ≤ m * (X * (‖w 0‖ + 2 * β⁻¹ * R)) := by
    have h4 : 0 ≤ ‖w 0‖ ^ 2 + 2 * β⁻¹ * m * R := by positivity
    calc m * m = m ^ 2 := (sq m).symm
      _ ≤ _ := h1
      _ ≤ X * (‖w 0‖ ^ 2 + 2 * β⁻¹ * m * R) := mul_le_mul_of_nonneg_right hX h4
      _ ≤ X * (m * (‖w 0‖ + 2 * β⁻¹ * R)) := mul_le_mul_of_nonneg_left h2 hX0.le
      _ = _ := by ring
  refine (hle t ht).trans ?_
  rcases hmn.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_left h3 h0

private theorem ae_shift {T a : ℝ} (ha : 0 ≤ a) {P : ℝ → Prop}
    (h : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
    P t) :
    ∀ᵐ t ∂(volume.restrict (Ioc 0 (T - a))), P (t + a) := by
  rw [ae_restrict_iff' measurableSet_Ioc] at h ⊢
  have h1 := (measurePreserving_add_right volume a).quasiMeasurePreserving.ae h
  filter_upwards [h1] with t ht htT
  exact ht ⟨by linarith [htT.1], by linarith [htT.2]⟩

private theorem exists_seq_of_ae {T : ℝ} (hT : 0 < T) {P : ℝ → Prop}
    (h : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), P t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∃ s : ℕ → ℝ, (∀ n, s n ∈ Ioc 0 T ∧ P (s n)) ∧ Tendsto s atTop (𝓝 t) := by
  have key : t ∈ closure {s | s ∈ Ioc 0 T ∧ P s} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_contra hcon
    push Not at hcon
    rw [ae_restrict_iff' measurableSet_Ioc] at h
    have h1 : ∀ᵐ s, s ∉ Ioo (max 0 (t - ε)) (min T (t + ε)) := by
      filter_upwards [h] with s hs hs'
      have h2 : s ∈ Ioc 0 T :=
          ⟨(le_max_left _ _).trans_lt hs'.1, (hs'.2.trans_le (min_le_left _ _)).le⟩
      have h3 := hcon s ⟨h2, hs h2⟩
      rw [Real.dist_eq] at h3
      have h4 : |t - s| < ε := by
        rw [abs_lt]
        constructor
        · linarith [hs'.2.trans_le (min_le_right _ _)]
        · linarith [(le_max_right _ _).trans_lt hs'.1]
      linarith
    have h5 := (ae_iff.1 h1)
    simp only [not_not, ofPred_mem_eq, Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at h5
    have : max 0 (t - ε) < min T (t + ε) := by
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨hT, by linarith [ht.1]⟩, by linarith [ht.2], by linarith⟩
    linarith
  obtain ⟨s, hs, hl⟩ := mem_closure_iff_seq_limit.1 key
  exact ⟨s, hs, hl⟩

variable {𝒢 : Submodule ℝ (H × H)} (h𝒢 : SA 𝒢)
include h𝒢

private theorem dom_closed {v ζ : ℕ → H} {w : H} {C : ℝ}
    (h : ∀ n, (v n, ζ n) ∈ 𝒢) (hv : Tendsto v atTop (𝓝 w)) (hC : ∀ n, ‖ζ n‖ ≤ C) :
    ∃ z, (w, z) ∈ 𝒢 ∧ ‖z‖ ≤ C := by
  obtain ⟨z, ψ, hψ, hz⟩ := weak_subseq hC
  refine ⟨z, h𝒢.mem_iff.2 fun b hb => ?_, ?_⟩
  · have h1 := hz b.1
    have h2 := (hv.comp hψ.tendsto_atTop).inner (𝕜 := ℝ) (tendsto_const_nhds (x := b.2))
    rw [real_inner_comm b.1 z]
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    rw [real_inner_comm (ζ (ψ n)) b.1]
    exact (h𝒢.symm _ (h (ψ n)) _ hb).symm
  · have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have h1 := le_of_tendsto' (hz z) fun n => (real_inner_le_norm z (ζ (ψ n))).trans
      (mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
    rw [real_inner_self_eq_norm_sq] at h1
    rcases (norm_nonneg z).eq_or_lt with h0 | h0
    · rw [← h0]; exact hC0
    · exact le_of_mul_le_mul_left (by linarith) h0

/-- Lipschitz estimate in time for `φ`, and uniform bound of `A φ`. -/
private theorem lipschitz_time {T α β χ c C M₀ : ℝ} (hT : 0 < T) (hβ : 0 < β)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hM : 0 ≤ M₀) :
    ∃ D, 0 ≤ D ∧ ∀ (f : H → H) (Φ : H → ℝ) (_ : Pot 𝒢 f Φ c)
      (μ μ' zμ φ φ' zφ σ σ' zσ n₁ n₂ : ℝ → H)
      (_ : Sys 𝒢 0 T α β χ f μ μ' zμ φ φ' zφ σ σ' zσ n₁ n₂) (_ : BT T C μ μ' zμ)
      (_ : BT T C φ φ' zφ) (_ : BT T C σ σ' zσ) (z₀ : H) (_ : (φ 0, z₀) ∈ 𝒢) (_ : ‖z₀‖ ≤ M₀)
      (_ : ‖f (φ 0)‖ ≤ M₀),
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖φ t - φ s‖ ≤ D * |t - s|) ∧
      (∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖φ' t‖ ≤ D ∧ ‖zφ t‖ ≤ D) ∧
      ∀ t ∈ Icc 0 T, ∃ z, (φ t, z) ∈ 𝒢 ∧ ‖z‖ ≤ D := by
  have hβi : 0 < β⁻¹ := inv_pos.2 hβ
  set X := Real.exp (2 * β⁻¹ * c * T) with hX
  have hX0 : 0 < X := Real.exp_pos _
  set G := (1 + |χ|) * C + 2 * M₀ with hG
  have hG0 : 0 ≤ G := by positivity
  set N := T + (2 * C + 2 * (χ ^ 2 * C)) with hN
  have hN0 : 0 ≤ N := by positivity
  set D₁ := X * (X * (2 * β⁻¹ * G) + 2 * β⁻¹ * N) with hD₁
  have hD1 : 0 ≤ D₁ := by positivity
  set D := D₁ + ((1 + |χ|) * C + β * D₁ + c * C) with hD
  have hD0 : 0 ≤ D := by positivity
  have hDD : D₁ ≤ D := by rw [hD]; linarith [(by positivity : 0 ≤ (1 + |χ|) * C + β * D₁ + c * C)]
  refine ⟨D, hD0, ?_⟩
  intro f Φ hf μ μ' zμ φ φ' zφ σ σ' zσ n₁ n₂ hS bμ bφ bσ z₀ hz₀ hz₀M hfφ
  have hgr : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), (φ t, zφ t) ∈ 𝒢 := by
    simpa [yG] using hS.hφ.graph
  have hgP := hS.hμ.prim.add (hS.hσ.prim.const_smul χ)
  have hgb : ∀ t ∈ Icc 0 T, ‖μ t + χ • σ t‖ ≤ (1 + |χ|) * C := fun t ht => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    linarith [bμ.sup t ht, mul_le_mul_of_nonneg_left (bσ.sup t ht) (abs_nonneg χ)]
  -- estimate from the initial time
  have step₀ : ∀ h ∈ Icc 0 T, ‖φ h - φ 0‖ ≤ X * (2 * β⁻¹ * G) * h := by
    intro h hh
    have hsub : Ioc 0 h ⊆ Ioc 0 T := Ioc_subset_Ioc_right hh.2
    have hw := (hS.hφ.prim.sub_const (φ 0)).mono hh
    have hrc : IntervalIntegrable (fun t => (μ t + χ • σ t) - (z₀ + f (φ 0))) volume 0 h := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hh.1]
      exact ((hgP.continuousOn hT.le).mono (Icc_subset_Icc_right hh.2)).sub continuousOn_const
    have := contr hβ hc hh.1 hh.2 hw hrc (ζ := fun t => (zφ t - z₀) + (f (φ t) - f (φ 0))) (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hS.e2] with t ht
      rw [← ht]; abel) (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hgr] with t ht
      have h1 := h𝒢.nonneg _ (𝒢.sub_mem ht hz₀)
      simp only [Prod.mk_sub_mk] at h1
      have h2 := hf.mono (φ t) (φ 0)
      rw [inner_add_left]; linarith) ⟨hh.1, le_rfl⟩
    simp only [sub_self, norm_zero, zero_add] at this
    refine this.trans ?_
    have h2 : ∫ s in (0 : ℝ)..h, ‖(μ s + χ • σ s) - (z₀ + f (φ 0))‖ ≤ G * h := by
      have := intervalIntegral.integral_mono_on hh.1 hrc.norm (intervalIntegrable_const (c := G))
        (fun s hs => ?_)
      · simpa [mul_comm] using this
      · refine (norm_sub_le _ _).trans ?_
        have h3 := norm_add_le z₀ (f (φ 0))
        have h4 := hgb s ⟨hs.1, hs.2.trans hh.2⟩
        rw [hG]; linarith
    calc X * (2 * β⁻¹ * _) ≤ X * (2 * β⁻¹ * (G * h)) := by gcongr
      _ = _ := by ring
  -- estimate for time differences
  have hgi := hgP.int
  have hNb : ∫ s in (0 : ℝ)..T, ‖μ' s + χ • σ' s‖ ≤ N := by
    have h1 : MemLp (fun s => μ' s + χ • σ' s) 2 (volume.restrict (Ioc 0 T)) :=
      hS.hμ.du.add (hS.hσ.du.const_smul χ)
    have h2 := intSq_add_le hT.le hS.hμ.du (hS.hσ.du.const_smul χ)
    have h3 : ∫ t in (0 : ℝ)..T, ‖(χ • σ') t‖ ^ 2 = χ ^ 2 * ∫ t in (0 : ℝ)..T, ‖σ' t‖ ^ 2 :=
      intSq_smul χ σ'
    rw [h3] at h2
    have h4 : ∫ s in (0 : ℝ)..T, ‖μ' s + χ • σ' s‖ ≤ ∫ s in (0 : ℝ)..T,
        (1 + ‖μ' s + χ • σ' s‖ ^ 2) := by
      refine int_mono_ae hT.le hgi.norm (intervalIntegrable_const.add (intSq hT.le h1))
        (.of_forall fun t => ?_)
      nlinarith [sq_nonneg (‖μ' t + χ • σ' t‖ - 1), sq_nonneg ‖μ' t + χ • σ' t‖]
    rw [intervalIntegral.integral_add intervalIntegrable_const (intSq hT.le h1)] at h4
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h4
    have h5 := mul_le_mul_of_nonneg_left bσ.du (sq_nonneg χ)
    have h6 := bμ.du
    simp only [Pi.smul_apply] at h2
    rw [hN]; linarith
  have stepA : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → ‖φ t - φ s‖ ≤ D₁ * (t - s) := by
    intro s hs t ht hst
    set a := t - s with ha
    have ha0 : 0 ≤ a := by linarith
    have haT : a ∈ Icc 0 T := ⟨ha0, by linarith [hs.1, ht.2]⟩
    have hTa : 0 ≤ T - a := by linarith [haT.2]
    have hTa' : T - a ∈ Icc 0 T := ⟨hTa, by linarith⟩
    have hsub : Ioc 0 (T - a) ⊆ Ioc 0 T := Ioc_subset_Ioc_right hTa'.2
    have hw := (hS.hφ.prim.shift haT).sub (hS.hφ.prim.mono hTa')
    have hgd := (hgP.shift haT).sub (hgP.mono hTa')
    have hrc : IntervalIntegrable (fun t => (μ (t + a) + χ • σ (t + a)) - (μ t + χ • σ t)) volume
        0 (T - a) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hTa]
      exact hgd.continuousOn hTa
    have h1 := contr hβ hc hTa hTa'.2 hw hrc
      (ζ := fun t => (zφ (t + a) - zφ t) + (f (φ (t + a)) - f (φ t))) (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hS.e2, ae_shift ha0 hS.e2]
            with r h1 h2
        rw [← h1, ← h2, smul_sub]; abel) (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hgr, ae_shift ha0 hgr]
            with r h1 h2
        have h3 := h𝒢.nonneg _ (𝒢.sub_mem h2 h1)
        simp only [Prod.mk_sub_mk] at h3
        have h4 := hf.mono (φ (r + a)) (φ r)
        rw [inner_add_left]; linarith) (t := s) ⟨hs.1, by linarith [ht.2]⟩
    simp only [zero_add] at h1
    rw [show s + a = t by rw [ha]; ring] at h1
    -- the integral of the increments
    let F : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..t, ‖μ' r + χ • σ' r‖
    have hF := Prim.ofIntegral hgi.norm 0
    simp only [zero_add] at hF
    have hFc : ContinuousOn F (Icc 0 T) := hF.continuousOn hT.le
    have hF0 : ∀ r ∈ Icc 0 T, 0 ≤ F r := fun r hr =>
      intervalIntegral.integral_nonneg hr.1 fun _ _ => norm_nonneg _
    have hFN : ∀ r ∈ Icc 0 T, F r ≤ N := fun r hr =>
      (intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
        (.of_forall fun s => norm_nonneg _) hgi.norm).trans hNb
    have hFi : ∀ {x y}, x ∈ Icc 0 T → y ∈ Icc 0 T → IntervalIntegrable F volume x y := fun hx hy =>
      (hFc.mono (uIcc_subset_Icc hx hy)).intervalIntegrable
    have z0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    have zT : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
    have h2 : ∫ r in (0 : ℝ)..(T - a), ‖(μ (r + a) + χ • σ (r + a)) - (μ r + χ • σ r)‖ ≤ a * N := by
      have hFs : IntervalIntegrable (fun r => F (r + a)) volume 0 (T - a) := by
        have := (hFi haT zT).comp_add_right a
        simpa using this
      have i1 : ∫ r in (0 : ℝ)..(T - a), ‖(μ (r + a) + χ • σ (r + a)) - (μ r + χ • σ r)‖ ≤
          ∫ r in (0 : ℝ)..(T - a), (F (r + a) - F r) := by
        refine intervalIntegral.integral_mono_on hTa hrc.norm (hFs.sub (hFi z0 hTa')) fun r hr => ?_
        have r1 : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans hTa'.2⟩
        have r2 : r + a ∈ Icc 0 T := ⟨by linarith [hr.1], by linarith [hr.2]⟩
        rw [hgP.sub_eq r1 r2, hF.sub_eq r1 r2]
        exact intervalIntegral.norm_integral_le_integral_norm (by linarith)
      refine i1.trans ?_
      rw [intervalIntegral.integral_sub hFs (hFi z0 hTa'),
        intervalIntegral.integral_comp_add_right (fun r => F r) a, zero_add, sub_add_cancel]
      have i2 : (∫ r in a..T, F r) - ∫ r in (0 : ℝ)..(T - a), F r =
          (∫ r in (T - a)..T, F r) - ∫ r in (0 : ℝ)..a, F r := by
        have j1 := intervalIntegral.integral_add_adjacent_intervals (hFi z0 haT) (hFi haT zT)
        have j2 := intervalIntegral.integral_add_adjacent_intervals (hFi z0 hTa') (hFi hTa' zT)
        linarith
      rw [i2]
      have i3 : 0 ≤ ∫ r in (0 : ℝ)..a, F r := intervalIntegral.integral_nonneg ha0 fun r hr =>
        hF0 r ⟨hr.1, hr.2.trans haT.2⟩
      have i4 : ∫ r in (T - a)..T, F r ≤ a * N := by
        have := intervalIntegral.integral_mono_on (by linarith) (hFi hTa' zT)
          (intervalIntegrable_const (c := N)) (fun r hr => hFN r ⟨hTa.trans hr.1, hr.2⟩)
        simpa using this
      linarith
    have h3 := step₀ a haT
    refine h1.trans ?_
    calc X * (‖φ a - φ 0‖ + 2 * β⁻¹ * _) ≤ X * (X * (2 * β⁻¹ * G) * a + 2 * β⁻¹ * (a * N)) :=
            by gcongr
      _ = D₁ * a := by rw [hD₁]; ring
  have stepB : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖φ t - φ s‖ ≤ D₁ * |t - s| := by
    intro s hs t ht
    rcases le_total s t with h | h
    · rw [abs_of_nonneg (by linarith)]; exact stepA s hs t ht h
    · rw [abs_of_nonpos (by linarith), norm_sub_rev, neg_sub]; exact stepA t ht s hs h
  have hae : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖φ' t‖ ≤ D₁ ∧ ‖zφ t‖ ≤ (1 + |χ|) * C + β * D₁ + c *
      C := by
    have hd : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), t ∈ Ioo 0 T → HasDerivAt φ (φ' t) t :=
      ae_restrict_of_ae (hS.hφ.prim.ae_hasDerivAt hT.le)
    have hoo : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), t ∈ Ioo 0 T := by
      rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := T))]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hd, hoo, hS.e2, hgr] with t h1 h2 h3 h4
    have ht : t ∈ Icc 0 T := ⟨h2.1.le, h2.2.le⟩
    have h5 : ‖φ' t‖ ≤ D₁ := by
      refine (h1 h2).le_of_lip' hD1 ?_
      filter_upwards [Ioo_mem_nhds h2.1 h2.2] with r hr
      exact stepB t ht r ⟨hr.1.le, hr.2.le⟩
    refine ⟨h5, ?_⟩
    have h6 := congrArg (fun v => ⟪zφ t, v⟫) h3
    simp only [inner_add_right _ _ (f _), inner_add_right _ _ (zφ t), real_inner_self_eq_norm_sq]
        at h6
    have h7 := hf.graph _ h4
    simp only at h7
    have n0 := norm_nonneg (zφ t)
    have h8 : ⟪zφ t, μ t + χ • σ t⟫ ≤ ‖zφ t‖ * ((1 + |χ|) * C) :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hgb t ht) n0)
    have h9 : -⟪zφ t, β • φ' t⟫ ≤ ‖zφ t‖ * (β * D₁) := by
      refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left ?_ n0))
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hβ]
      exact mul_le_mul_of_nonneg_left h5 hβ.le
    have h10 : c * ⟪zφ t, φ t⟫ ≤ ‖zφ t‖ * (c * C) := by
      have := mul_le_mul_of_nonneg_left ((real_inner_le_norm (zφ t) (φ t)).trans
        (mul_le_mul_of_nonneg_left (bφ.sup t ht) n0)) hc
      linarith
    have h11 : ‖zφ t‖ * ‖zφ t‖ ≤ ‖zφ t‖ * ((1 + |χ|) * C + β * D₁ + c * C) := by
      rw [sq] at h6; linarith
    rcases n0.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · exact le_of_mul_le_mul_left h11 h0
  have hzD : (1 + |χ|) * C + β * D₁ + c * C ≤ D := by rw [hD]; linarith
  refine ⟨fun s hs t ht => (stepB s hs t ht).trans (mul_le_mul_of_nonneg_right hDD (abs_nonneg _)),
    hae.mono fun t ht => ⟨ht.1.trans hDD, ht.2.trans hzD⟩, fun t ht => ?_⟩
  obtain ⟨s, hs, hl⟩ := exists_seq_of_ae hT (hae.and hgr) ht
  have hcont : Tendsto (fun n => φ (s n)) atTop (𝓝 (φ t)) :=
    ((hS.hφ.prim.continuousOn hT.le) t ht).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hl, .of_forall fun n => ⟨(hs n).1.1.le, (hs n).1.2⟩⟩)
  exact dom_closed h𝒢 (fun n => (hs n).2.2) hcont fun n => (hs n).2.1.2.trans hzD

end

/-! ### The Neumann operator on `L²(Ω)` -/

section

open MeasureTheory Set Filter
open scoped Topology NNReal RealInnerProductSpace ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

variable {n : ℕ}

/-- Smooth compactly supported functions on `ℝⁿ`. -/
private def Tst (n : ℕ) : Submodule ℝ (E n → ℝ) where
  carrier := {v | ContDiff ℝ ∞ v ∧ HasCompactSupport v}
  add_mem' h k := ⟨h.1.add k.1, h.2.add k.2⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  smul_mem' c _ h := ⟨h.1.const_smul c, h.2.smul_left⟩

/-- The gradient, in coordinates. -/
private noncomputable def gr (v : E n → ℝ) (x : E n) : E n :=
    WithLp.toLp 2 fun i => partialDeriv i v x

private theorem gr_apply (v : E n → ℝ) (x : E n) (i : Fin n) : gr v x i = partialDeriv i v x := rfl

private theorem inner_eq_sum (a b : E n) : ⟪a, b⟫ = ∑ i, a i * b i := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

private theorem sum_single (w : E n) : w = ∑ i, w i • (EuclideanSpace.single i (1 : ℝ)) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private theorem inner_gr (v : E n → ℝ) (x w : E n) : ⟪gr v x, w⟫ = fderiv ℝ v x w := by
  conv_rhs => rw [sum_single w]
  rw [inner_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl

private theorem gr_smooth {v : E n → ℝ} (h : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (gr v) := by
  rw [contDiff_euclidean]
  intro i
  exact (h.fderiv_right (by simp)).clm_apply contDiff_const

private theorem gr_compact {v : E n → ℝ} (h : HasCompactSupport v) : HasCompactSupport (gr v) := by
  refine (h.fderiv (𝕜 := ℝ)).mono' ?_
  intro x hx
  apply subset_tsupport
  intro h0
  refine hx ?_
  ext i
  simp [gr_apply, partialDeriv, h0]

private theorem gr_add {v w : E n → ℝ} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (x : E n) :
    gr (v + w) x = gr v x + gr w x := by
  ext i
  simp only [gr_apply, partialDeriv, PiLp.add_apply]
  rw [fderiv_add (hv.differentiable (by simp) x) (hw.differentiable (by simp) x)]
  rfl

private theorem gr_smul {v : E n → ℝ} (c : ℝ) (hv : ContDiff ℝ ∞ v) (x : E n) :
    gr (c • v) x = c • gr v x := by
  ext i
  simp only [gr_apply, partialDeriv, PiLp.smul_apply]
  rw [fderiv_const_smul (hv.differentiable (by simp) x)]
  rfl

variable (Ω : Set (E n))

/-- `L²(Ω)`. -/
private noncomputable abbrev HL := Lp ℝ 2 (volume.restrict Ω)
/-- `L²(Ω; ℝⁿ)`. -/
private noncomputable abbrev VL := Lp (E n) 2 (volume.restrict Ω)

private theorem tst_memLp {v : E n → ℝ} (h : v ∈ Tst n) (p : ℝ≥0∞) : MemLp v p
    (volume.restrict Ω) :=
  h.1.continuous.memLp_of_hasCompactSupport h.2

private theorem gr_memLp {v : E n → ℝ} (h : v ∈ Tst n) (p : ℝ≥0∞) : MemLp (gr v) p
    (volume.restrict Ω) :=
  (gr_smooth h.1).continuous.memLp_of_hasCompactSupport (gr_compact h.2)

/-- The value and gradient of a test function on `Ω`. -/
private noncomputable def jet : Tst n →ₗ[ℝ] HL Ω × VL Ω where
  toFun v := ((tst_memLp Ω v.2 2).toLp v.1, (gr_memLp Ω v.2 2).toLp (gr v.1))
  map_add' v w := by
    ext1
    · rfl
    · refine Lp.ext ?_
      simp only [Prod.snd_add]
      filter_upwards [MemLp.coeFn_toLp (gr_memLp Ω (v + w).2 2), MemLp.coeFn_toLp
          (gr_memLp Ω v.2 2),
        MemLp.coeFn_toLp (gr_memLp Ω w.2 2), Lp.coeFn_add ((gr_memLp Ω v.2 2).toLp (gr v.1))
          ((gr_memLp Ω w.2 2).toLp (gr w.1))] with x h1 h2 h3 h4
      rw [h1, h4, Pi.add_apply, h2, h3]
      exact gr_add v.2.1 w.2.1 x
  map_smul' c v := by
    ext1
    · rfl
    · refine Lp.ext ?_
      simp only [Prod.smul_snd, RingHom.id_apply]
      filter_upwards [MemLp.coeFn_toLp (gr_memLp Ω (c • v).2 2), MemLp.coeFn_toLp
          (gr_memLp Ω v.2 2),
        Lp.coeFn_smul c ((gr_memLp Ω v.2 2).toLp (gr v.1))] with x h1 h2 h4
      rw [h1, h4, Pi.smul_apply, h2]
      exact gr_smul c v.2.1 x

/-- `H¹(Ω)` as the closure of the restrictions of test functions on `ℝⁿ`. -/
private noncomputable def Vs : Submodule ℝ (HL Ω × VL Ω) :=
    (LinearMap.range (jet Ω)).topologicalClosure

variable {Ω}

private theorem jet_mem (v : Tst n) : jet Ω v ∈ Vs Ω :=
  Submodule.le_topologicalClosure _ ⟨v, rfl⟩

private theorem Vs_induct {P : HL Ω × VL Ω → Prop} (hc : IsClosed {x | P x}) (h : ∀ v, P (jet Ω v))
    {x : HL Ω × VL Ω} (hx : x ∈ Vs Ω) : P x := by
  have h1 : (LinearMap.range (jet Ω) : Set (HL Ω × VL Ω)) ⊆ {x | P x} := by
    rintro _ ⟨v, rfl⟩
    exact h v
  exact closure_minimal h1 hc hx

private theorem jet_fst (v : Tst n) : ⇑(jet Ω v).1 =ᵐ[volume.restrict Ω] v.1 :=
  MemLp.coeFn_toLp (tst_memLp Ω v.2 2)

private theorem jet_snd (v : Tst n) : ⇑(jet Ω v).2 =ᵐ[volume.restrict Ω] gr v.1 :=
  MemLp.coeFn_toLp (gr_memLp Ω v.2 2)

variable (Ω)

/-- The graph of the Neumann operator `-Δ` on `Ω`. -/
private noncomputable def Neu : Submodule ℝ (HL Ω × HL Ω) where
  carrier := {a | ∃ p, (a.1, p) ∈ Vs Ω ∧ ∀ b ∈ Vs Ω, ⟪p, b.2⟫ = ⟪a.2, b.1⟫}
  add_mem' := by
    rintro a b ⟨p, hp, hp'⟩ ⟨q, hq, hq'⟩
    refine ⟨p + q, (Vs Ω).add_mem hp hq, fun c hc => ?_⟩
    rw [inner_add_left, hp' c hc, hq' c hc, Prod.snd_add, inner_add_left]
  zero_mem' := ⟨0, (Vs Ω).zero_mem, fun b _ => by simp⟩
  smul_mem' := by
    rintro c a ⟨p, hp, hp'⟩
    refine ⟨c • p, (Vs Ω).smul_mem c hp, fun b hb => ?_⟩
    rw [real_inner_smul_left, hp' b hb, Prod.smul_snd, real_inner_smul_left]

variable {Ω}

private theorem mem_Neu {u z : HL Ω} : (u, z) ∈ Neu Ω ↔ ∃ p, (u, p) ∈ Vs Ω ∧ ∀ b ∈ Vs Ω, ⟪p, b.2⟫ =
    ⟪z, b.1⟫ :=
  Iff.rfl

private theorem mem_Neu_of_tst {u z : HL Ω} {p : VL Ω} (h : (u, p) ∈ Vs Ω)
    (h' : ∀ v : Tst n, ⟪p, (jet Ω v).2⟫ = ⟪z, (jet Ω v).1⟫) : (u, z) ∈ Neu Ω :=
  ⟨p, h, fun _ hb => Vs_induct (P := fun b => ⟪p, b.2⟫ = ⟪z, b.1⟫)
    (isClosed_eq (by fun_prop) (by fun_prop)) h' hb⟩

private theorem inner_HL {f g : E n → ℝ} {a b : HL Ω} (ha : ⇑a =ᵐ[volume.restrict Ω] f)
    (hb : ⇑b =ᵐ[volume.restrict Ω] g) : ⟪a, b⟫ = ∫ x in Ω, f x * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ha, hb] with x h1 h2
  rw [h1, h2]; simp [mul_comm]

private theorem inner_VL {f g : E n → E n} {a b : VL Ω} (ha : ⇑a =ᵐ[volume.restrict Ω] f)
    (hb : ⇑b =ᵐ[volume.restrict Ω] g) : ⟪a, b⟫ = ∫ x in Ω, ⟪f x, g x⟫ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ha, hb] with x h1 h2
  rw [h1, h2]

/-- The Laplacian of a smooth function. -/
private noncomputable def lap (v : E n → ℝ) (x : E n) : ℝ :=
    ∑ i, partialDeriv i (partialDeriv i v) x

private theorem partial_tst {v : E n → ℝ} (hv : v ∈ Tst n) (i : Fin n) : partialDeriv i v ∈ Tst n :=
  ⟨(hv.1.fderiv_right (by simp)).clm_apply contDiff_const, hv.2.fderiv_apply (𝕜 := ℝ) _⟩

private theorem ibp_tst {v w : E n → ℝ} (hv : v ∈ Tst n) (hw : w ∈ Tst n) (i : Fin n) :
    ∫ x, v x * partialDeriv i w x = -∫ x, partialDeriv i v x * w x := by
  have h1 := partial_tst hv i
  have h2 := partial_tst hw i
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
    (fun x _ => hv.1.differentiable (by simp) x) (fun x _ => hw.1.differentiable (by simp) x)
  · exact (h1.1.continuous.mul hw.1.continuous).integrable_of_hasCompactSupport hw.2.mul_left
  · exact (hv.1.continuous.mul h2.1.continuous).integrable_of_hasCompactSupport h2.2.mul_left
  · exact (hv.1.continuous.mul hw.1.continuous).integrable_of_hasCompactSupport hw.2.mul_left

private theorem partial_tsupport (v : E n → ℝ) (i : Fin n) : tsupport (partialDeriv i v) ⊆
    tsupport v :=
  tsupport_fderiv_apply_subset ℝ _

/-- Test functions supported in `Ω` belong to the domain of the Neumann operator. -/
private theorem tst_mem_Neu {v : E n → ℝ} (hv : v ∈ Tst n) (hs : tsupport v ⊆ Ω) :
    ∃ z : HL Ω, (hv' : MemLp v 2 (volume.restrict Ω)) → (hv'.toLp v, z) ∈ Neu Ω := by
  have hl : (fun x => - lap v x) ∈ Tst n := by
    have : (fun x => - lap v x) = - ∑ i, partialDeriv i (partialDeriv i v) := by
      ext x; simp [lap]
    rw [this]
    exact (Tst n).neg_mem ((Tst n).sum_mem fun i _ => partial_tst (partial_tst hv i) i)
  refine ⟨(tst_memLp Ω hl 2).toLp _, fun hv' => mem_Neu_of_tst (p := (jet Ω ⟨v, hv⟩).2)
    (jet_mem ⟨v, hv⟩) fun w => ?_⟩
  rw [inner_VL (jet_snd ⟨v, hv⟩) (jet_snd w), inner_HL (MemLp.coeFn_toLp _) (jet_fst w)]
  have e1 : ∫ x in Ω, ⟪gr v x, gr w.1 x⟫ = ∫ x, ⟪gr v x, gr w.1 x⟫ := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have : gr v x = 0 := by
      ext i
      change partialDeriv i v x = 0
      exact image_eq_zero_of_notMem_tsupport fun h => hx (hs (partial_tsupport v i h))
    rw [this, inner_zero_left]
  have e2 : ∫ x in Ω, - lap v x * w.1 x = ∫ x, - lap v x * w.1 x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have : lap v x = 0 := Finset.sum_eq_zero fun i _ => image_eq_zero_of_notMem_tsupport fun h =>
      hx (hs (partial_tsupport v i (partial_tsupport _ i h)))
    rw [this, neg_zero, zero_mul]
  change ∫ x in Ω, ⟪gr v x, gr w.1 x⟫ = _
  rw [e1, e2]
  simp only [inner_eq_sum, gr_apply, lap, neg_mul, Finset.sum_mul]
  have int1 : ∀ i, Integrable fun x => partialDeriv i v x * partialDeriv i w.1 x := fun i =>
    ((partial_tst hv i).1.continuous.mul
        (partial_tst w.2 i).1.continuous).integrable_of_hasCompactSupport
      (partial_tst w.2 i).2.mul_left
  have int2 : ∀ i, Integrable fun x => partialDeriv i (partialDeriv i v) x * w.1 x := fun i =>
    ((partial_tst (partial_tst hv i) i).1.continuous.mul
        w.2.1.continuous).integrable_of_hasCompactSupport
      w.2.2.mul_left
  rw [integral_neg, integral_finsetSum _ fun i _ => int1 i, integral_finsetSum _ fun i _ => int2 i,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => ibp_tst (partial_tst hv i) w.2 i

/-- Density of test functions supported in `Ω`. -/
private theorem dense_tst (hΩ : IsOpen Ω) [IsFiniteMeasure (volume.restrict Ω)] :
    Dense {u : HL Ω | ∃ v ∈ Tst n, tsupport v ⊆ Ω ∧ ⇑u =ᵐ[volume.restrict Ω] v} := by
  let K : Submodule ℝ (HL Ω) :=
    { carrier := {u : HL Ω | ∃ v ∈ Tst n, tsupport v ⊆ Ω ∧ ⇑u =ᵐ[volume.restrict Ω] v}
      add_mem' := by
        rintro a b ⟨v, hv, hv1, hv2⟩ ⟨w, hw, hw1, hw2⟩
        refine ⟨v + w, (Tst n).add_mem hv hw, (tsupport_add _ _).trans (union_subset hv1 hw1), ?_⟩
        filter_upwards [Lp.coeFn_add a b, hv2, hw2] with x h1 h2 h3
        rw [h1, Pi.add_apply, h2, h3]; rfl
      zero_mem' := ⟨0, (Tst n).zero_mem, by simp [tsupport_eq_empty_iff.2], Lp.coeFn_zero _ _ _⟩
      smul_mem' := by
        rintro c a ⟨v, hv, hv1, hv2⟩
        refine ⟨c • v, (Tst n).smul_mem c hv, (tsupport_smul_subset_right (fun _ => c) v).trans hv1,
            ?_⟩
        filter_upwards [Lp.coeFn_smul c a, hv2] with x h1 h2
        rw [h1, Pi.smul_apply, h2]; rfl }
  change Dense (K : Set (HL Ω))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro g hg
  have h1 : ∀ᵐ x ∂volume, x ∈ Ω → g x = 0 := by
    refine hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero ?_ fun v hv hvc hvs => ?_
    · exact IntegrableOn.locallyIntegrableOn ((Lp.memLp g).integrable one_le_two)
    · have hvT : v ∈ Tst n := ⟨hv, hvc⟩
      have h2 := (K.mem_orthogonal g).1 hg ((tst_memLp Ω hvT 2).toLp v)
        ⟨v, hvT, hvs, MemLp.coeFn_toLp _⟩
      rw [inner_HL (MemLp.coeFn_toLp _) (ae_eq_refl _)] at h2
      rw [← h2]
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (hvs h), zero_mul]
  refine Lp.ext ?_
  filter_upwards [(ae_restrict_iff' hΩ.measurableSet).2 h1, Lp.coeFn_zero ℝ 2 (volume.restrict Ω)]
    with x h1 h2
  rw [h1, h2]; rfl

end

/-! ### Self-adjointness and monotonicity of the Neumann operator -/

section

open MeasureTheory Set Filter
open scoped Topology NNReal RealInnerProductSpace ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

variable {n : ℕ} {Ω : Set (E n)}

private theorem Vs_closed : IsClosed (Vs Ω : Set (HL Ω × VL Ω)) :=
    Submodule.isClosed_topologicalClosure _

private theorem Neu_surj {ε : ℝ} (hε : 0 < ε) (f : HL Ω) : ∃ z, (f - ε • z, z) ∈ Neu Ω := by
  set s := √ε with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hε
  have hss : s * s = ε := Real.mul_self_sqrt hε.le
  let L : WithLp 2 (HL Ω × VL Ω) →L[ℝ] HL Ω × VL Ω :=
    ((ContinuousLinearMap.fst ℝ (HL Ω) (VL Ω)).prod (s⁻¹ • ContinuousLinearMap.snd ℝ (HL Ω)
        (VL Ω))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (HL Ω) (VL Ω)).toContinuousLinearMap
  let W : Submodule ℝ (WithLp 2 (HL Ω × VL Ω)) := (Vs Ω).comap L.toLinearMap
  have hW : IsClosed (W : Set (WithLp 2 (HL Ω × VL Ω))) := Vs_closed.preimage L.continuous
  have : CompleteSpace W := hW.completeSpace_coe
  obtain ⟨y, hy, r, hr, hyr⟩ := W.exists_add_mem_mem_orthogonal (WithLp.toLp 2 (f, 0))
  have hy' : (y.fst, s⁻¹ • y.snd) ∈ Vs Ω := hy
  have e1 : f = y.fst + r.fst := congrArg WithLp.fst hyr
  have e2 : 0 = y.snd + r.snd := congrArg WithLp.snd hyr
  refine ⟨ε⁻¹ • r.fst, ?_⟩
  rw [smul_smul, mul_inv_cancel₀ hε.ne', one_smul, e1, add_sub_cancel_right]
  refine ⟨s⁻¹ • y.snd, hy', fun b hb => ?_⟩
  have hb' : (WithLp.toLp 2 (b.1, s • b.2) : WithLp 2 (HL Ω × VL Ω)) ∈ W := by
    change (b.1, s⁻¹ • (s • b.2)) ∈ Vs Ω
    rwa [smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]
  have h1 := (W.mem_orthogonal r).1 hr _ hb'
  rw [WithLp.prod_inner_apply] at h1
  simp only [real_inner_smul_left] at h1
  change ⟪b.1, r.fst⟫ + s * ⟪b.2, r.snd⟫ = 0 at h1
  have e3 : r.snd = - y.snd := (neg_eq_of_add_eq_zero_right e2.symm).symm
  rw [e3, inner_neg_right] at h1
  simp only [real_inner_smul_left]
  rw [real_inner_comm b.1 r.fst, real_inner_comm b.2 y.snd]
  have h2 : ⟪b.1, r.fst⟫ = s * ⟪b.2, y.snd⟫ := by linarith
  rw [h2, ← hss]
  field_simp

private theorem Neu_SA (hΩ : IsOpen Ω) [IsFiniteMeasure (volume.restrict Ω)] : SA (Neu Ω) where
  symm := by
    rintro a ⟨p, hp, hp'⟩ b ⟨q, hq, hq'⟩
    have h1 := hp' _ hq
    have h2 := hq' _ hp
    simp only at h1 h2
    rw [← h1, real_inner_comm b.2 a.1, ← h2, real_inner_comm]
  nonneg := by
    rintro a ⟨p, hp, hp'⟩
    have h1 := hp' _ hp
    simp only at h1
    rw [← h1]
    exact real_inner_self_nonneg
  surj ε hε f := Neu_surj hε f
  dense := by
    refine (dense_tst hΩ).mono ?_
    rintro u ⟨v, hv, hvs, huv⟩
    obtain ⟨z, hz⟩ := tst_mem_Neu hv hvs
    have h1 := hz (tst_memLp Ω hv 2)
    have h2 : u = (tst_memLp Ω hv 2).toLp v := Lp.ext (huv.trans (MemLp.coeFn_toLp _).symm)
    exact ⟨z, h2 ▸ h1⟩

section Nem

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

open Classical in
/-- The superposition operator on `L²`. -/
private noncomputable def nem (g : ℝ → ℝ) (u : Lp ℝ 2 ν) : Lp ℝ 2 ν :=
  if h : MemLp (fun x => g (u x)) 2 ν then h.toLp _ else 0

variable [IsFiniteMeasure ν]

private theorem lip_memLp {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) {u : X → ℝ} {p : ℝ≥0∞}
    (hu : MemLp u p ν) : MemLp (fun x => g (u x)) p ν := by
  refine MemLp.mono' ((hu.norm.const_mul (K : ℝ)).add (memLp_const |g 0|))
    (hg.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable) (.of_forall fun x => ?_)
  have h := hg.dist_le_mul (u x) 0
  rw [Real.dist_eq, dist_zero_right] at h
  calc ‖g (u x)‖ = |(g (u x) - g 0) + g 0| := by rw [sub_add_cancel]; rfl
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h le_rfl)

private theorem nem_ae {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) (u : Lp ℝ 2 ν) :
    ⇑(nem g u) =ᵐ[ν] fun x => g (u x) := by
  rw [nem, dite_eq_left_of_eq_true (eq_true (lip_memLp hg (Lp.memLp u)))]
  exact MemLp.coeFn_toLp _

private theorem nem_lip {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) :
    LipschitzWith K (nem g : Lp ℝ 2 ν → Lp ℝ 2 ν) := by
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (nem g u) (nem g v), Lp.coeFn_sub u v, nem_ae hg u, nem_ae hg v]
    with x h1 h2 h3 h4
  rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4]
  exact hg.dist_le_mul _ _

end Nem

/-- A cutoff equal to one on a bounded set. -/
private theorem exists_cut (hb : Bornology.IsBounded Ω) : ∃ χ ∈ Tst n, ∀ x ∈ Ω, χ x = 1 := by
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  let b : ContDiffBump (0 : E n) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  refine ⟨b, ⟨b.contDiff, b.hasCompactSupport⟩, fun x hx => b.one_of_mem_closedBall ?_⟩
  rw [mem_closedBall_zero_iff]
  exact (hR x hx).trans ((le_abs_self R).trans (by linarith [abs_nonneg R]))

private theorem mono_smooth (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) [IsFiniteMeasure
    (volume.restrict Ω)]
    {g : ℝ → ℝ} (hgs : ContDiff ℝ ∞ g) (hg : Monotone g) {K : ℝ≥0} (hL : LipschitzWith K g)
    {u z : HL Ω} (h : (u, z) ∈ Neu Ω) : 0 ≤ ⟪z, nem g u⟫ := by
  obtain ⟨p, hp, hpz⟩ := h
  simp only at hp hpz
  obtain ⟨χ, hχ, hχ1⟩ := exists_cut hb
  have key : ∀ b ∈ Vs Ω, 0 ≤ ⟪z, nem g b.1⟫ + K * (‖p - b.2‖ * ‖b.2‖) := by
    intro b hb
    have hc := (nem_lip (ν := volume.restrict Ω) hL).continuous
    refine Vs_induct (P := fun b => 0 ≤ ⟪z, nem g b.1⟫ + K * (‖p - b.2‖ * ‖b.2‖))
      (isClosed_le continuous_const (by fun_prop)) (fun v => ?_) hb
    let w : Tst n := ⟨fun x => χ x * g (v.1 x), hχ.1.mul (hgs.comp v.2.1), hχ.2.mul_right⟩
    have hw1 : ∀ x ∈ Ω, w.1 x = g (v.1 x) := fun x hx => by simp [w, hχ1 x hx]
    have hw2 : ∀ x ∈ Ω, gr w.1 x = deriv g (v.1 x) • gr v.1 x := fun x hx => by
      have h1 : w.1 =ᶠ[𝓝 x] fun y => g (v.1 y) := by
        filter_upwards [hΩ.mem_nhds hx] with y hy using hw1 y hy
      ext i
      simp only [gr_apply, partialDeriv, PiLp.smul_apply, h1.fderiv_eq]
      have h2 := ((hgs.differentiable (by simp)) (v.1 x)).hasDerivAt.comp_hasFDerivAt x
        ((v.2.1.differentiable (by simp)) x).hasFDerivAt
      rw [show (fun y => g (v.1 y)) = g ∘ v.1 from rfl, h2.fderiv]
      rfl
    have e1 : nem g (jet Ω v).1 = (jet Ω w).1 := by
      refine Lp.ext ?_
      filter_upwards [nem_ae hL (jet Ω v).1, jet_fst v, jet_fst (Ω := Ω) w,
        self_mem_ae_restrict hΩ.measurableSet] with x h1 h2 h3 hx
      rw [h1, h2, h3, hw1 x hx]
    have hr : ⇑(jet Ω w).2 =ᵐ[volume.restrict Ω] fun x => deriv g (v.1 x) • (jet Ω v).2 x := by
      filter_upwards [jet_snd (Ω := Ω) w, jet_snd (Ω := Ω) v, self_mem_ae_restrict hΩ.measurableSet]
        with x h1 h2 hx
      rw [h1, h2, hw2 x hx]
    have hd0 : ∀ x, 0 ≤ deriv g x := fun x => hg.deriv_nonneg
    have hdK : ∀ x, ‖deriv g x‖ ≤ K := fun x => norm_deriv_le_of_lipschitz hL
    have e2 : ‖(jet Ω w).2‖ ≤ K * ‖(jet Ω v).2‖ := by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [hr] with x hx
      rw [hx, norm_smul]
      exact mul_le_mul_of_nonneg_right (hdK _) (norm_nonneg _)
    have e3 : 0 ≤ ⟪(jet Ω v).2, (jet Ω w).2⟫ := by
      rw [inner_VL (ae_eq_refl _) hr]
      refine integral_nonneg fun x => ?_
      simp only [Pi.zero_apply, inner_smul_right, real_inner_self_eq_norm_sq]
      exact mul_nonneg (hd0 _) (sq_nonneg _)
    rw [e1, ← hpz _ (jet_mem w)]
    have e4 : ⟪p, (jet Ω w).2⟫ = ⟪p - (jet Ω v).2, (jet Ω w).2⟫ + ⟪(jet Ω v).2, (jet Ω w).2⟫ := by
      rw [← inner_add_left, sub_add_cancel]
    have e5 := (neg_le_abs _).trans ((abs_real_inner_le_norm (p - (jet Ω v).2) (jet Ω w).2).trans
      (mul_le_mul_of_nonneg_left e2 (norm_nonneg _)))
    rw [e4]
    linarith
  simpa using key _ hp

/-- Uniform approximation of a monotone Lipschitz function by smooth ones. -/
private theorem exists_smooth_mono {g : ℝ → ℝ} (hg : Monotone g) {K : ℝ≥0} (hL : LipschitzWith K g)
    {ε : ℝ}
    (hε : 0 < ε) : ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ Monotone k ∧ LipschitzWith K k ∧ ∀ x, |k x - g x| ≤
        ε := by
  let φ : ContDiffBump (0 : ℝ) := ⟨ε / (2 * (K + 1)), ε / (K + 1), by positivity, by
    refine div_lt_div_of_pos_left hε (by positivity) ?_
    linarith [show (0 : ℝ) < K + 1 by positivity]⟩
  let k : ℝ → ℝ := fun x => ∫ t, φ.normed volume t * g (x - t)
  have hi : ∀ x, Integrable fun t => φ.normed volume t * g (x - t) := fun x =>
    (φ.continuous_normed.mul
        (hL.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      φ.hasCompactSupport_normed.mul_right
  have hkc : k = convolution (φ.normed volume) g (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
    ext x; rfl
  refine ⟨k, ?_, fun x y hxy => ?_, LipschitzWith.of_dist_le_mul fun x y => ?_, fun x => ?_⟩
  · rw [hkc]
    exact φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hL.continuous.locallyIntegrable
  · exact integral_mono (hi x) (hi y) fun t =>
      mul_le_mul_of_nonneg_left (hg (by linarith)) (φ.nonneg_normed t)
  · rw [dist_eq_norm]
    simp only [k]
    rw [← integral_sub (hi x) (hi y)]
    have h1 : ∀ t, ‖φ.normed volume t * g (x - t) - φ.normed volume t * g (y - t)‖ ≤
        φ.normed volume t * (K * dist x y) := fun t => by
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg (φ.nonneg_normed t)]
      refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed t)
      have := hL.dist_le_mul (x - t) (y - t)
      rwa [dist_sub_right, dist_eq_norm] at this
    refine (norm_integral_le_of_norm_le (φ.integrable_normed.mul_const _) (.of_forall h1)).trans ?_
    rw [integral_mul_const, φ.integral_normed, one_mul]
  · have := φ.dist_normed_convolution_le (μ := volume) (g := g) (x₀ := x) (ε := ε)
      hL.continuous.aestronglyMeasurable (fun y hy => ?_)
    · rw [← hkc, Real.dist_eq] at this; exact this
    · refine (hL.dist_le_mul y x).trans ?_
      have h2 : dist y x ≤ ε / (K + 1) := (Metric.mem_ball.1 hy).le
      calc (K : ℝ) * dist y x ≤ (K + 1) * (ε / (K + 1)) := by
            refine mul_le_mul (by linarith) h2 dist_nonneg (by positivity)
        _ = ε := by field_simp

/-- **Monotonicity**: `⟪A u, g(u)⟫ ≥ 0` for monotone Lipschitz `g`. -/
private theorem mono_Neu (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) [IsFiniteMeasure
    (volume.restrict Ω)]
    {g : ℝ → ℝ} (hg : Monotone g) {K : ℝ≥0} (hL : LipschitzWith K g)
    {u z : HL Ω} (h : (u, z) ∈ Neu Ω) : 0 ≤ ⟪z, nem g u⟫ := by
  set c := ‖z‖ * ((measureUnivNNReal (volume.restrict Ω) : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹)
  have hc : 0 ≤ c := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨k, hk1, hk2, hk3, hk4⟩ := exists_smooth_mono hg hL (ε := ε / (c + 1)) (by positivity)
  have h1 := mono_smooth hΩ hb hk1 hk2 hk3 h
  have h2 : ‖nem k u - nem g u‖ ≤
      ((measureUnivNNReal (volume.restrict Ω) : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹) * (ε / (c + 1)) := by
    refine Lp.norm_le_of_ae_bound (C := ε / (c + 1)) (by positivity) ?_
    filter_upwards [Lp.coeFn_sub (nem k u) (nem g u), nem_ae hk3 u, nem_ae hL u] with x a b d
    rw [a, Pi.sub_apply, b, d]
    exact hk4 _
  have h3 : ⟪z, nem k u⟫ = ⟪z, nem g u⟫ + ⟪z, nem k u - nem g u⟫ := by
    rw [← inner_add_right, add_sub_cancel]
  have h4 := (real_inner_le_norm z (nem k u - nem g u)).trans (mul_le_mul_of_nonneg_left h2
      (norm_nonneg z))
  have h5 : ‖z‖ * (((measureUnivNNReal (volume.restrict Ω) : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹) *
      (ε / (c + 1))) ≤ ε := by
    rw [← mul_assoc]
    change c * (ε / (c + 1)) ≤ ε
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  linarith

end

/-! ### Superposition operators and their potentials -/

section

open MeasureTheory Set Filter
open scoped Topology NNReal RealInnerProductSpace ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

variable {n : ℕ} {Ω : Set (E n)}

/-- The primitive of `f`. -/
private noncomputable def prm (f : ℝ → ℝ) (r : ℝ) : ℝ := ∫ s in (0 : ℝ)..r, f s

private theorem prm_sub {f : ℝ → ℝ} {K : ℝ≥0} (hL : LipschitzWith K f) {c : ℝ}
    (hm : Monotone fun r => f r + c * r) (a b : ℝ) :
    f a * (b - a) - c / 2 * (b - a) ^ 2 ≤ prm f b - prm f a := by
  have hi : ∀ x y, IntervalIntegrable f volume x y :=
      fun x y => hL.continuous.intervalIntegrable x y
  have hk : ∀ x y, IntervalIntegrable (fun r => f r + c * r) volume x y := fun x y =>
    (hL.continuous.add (continuous_const.mul continuous_id)).intervalIntegrable x y
  have h1 : prm f b - prm f a = (∫ s in a..b, (f s + c * s)) - c * ((b ^ 2 - a ^ 2) / 2) := by
    rw [prm, prm, intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _),
      intervalIntegral.integral_add (hi _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, integral_id]
    ring
  have h2 : (f a + c * a) * (b - a) ≤ ∫ s in a..b, (f s + c * s) := by
    rcases le_total a b with h | h
    · have := intervalIntegral.integral_mono_on h (intervalIntegrable_const (c := f a + c * a))
        (hk a b)
        fun s hs => hm hs.1
      simp only [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    · have := intervalIntegral.integral_mono_on h (hk b a) (intervalIntegrable_const (c :=
        f a + c * a))
        fun s hs => hm hs.2
      simp only [intervalIntegral.integral_const, smul_eq_mul] at this
      rw [intervalIntegral.integral_symm]
      linarith
  rw [h1]
  linarith

private theorem prm_bound {f : ℝ → ℝ} {K : ℝ≥0} (hL : LipschitzWith K f) (r : ℝ) :
    ‖prm f r‖ ≤ |f 0| * |r| + K * r ^ 2 := by
  have h1 : ∀ s ∈ uIoc 0 r, ‖f s‖ ≤ |f 0| + K * |r| := fun s hs => by
    have h := hL.dist_le_mul s 0
    rw [Real.dist_eq, dist_zero_right] at h
    have h2 : |s| ≤ |r| := by
      have := abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hs)
      simpa using this
    calc ‖f s‖ = |(f s - f 0) + f 0| := by rw [sub_add_cancel]; rfl
      _ ≤ |f s - f 0| + |f 0| := abs_add_le _ _
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left h2 K.coe_nonneg
        rw [Real.norm_eq_abs] at h
        linarith
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const h1
  rw [sub_zero] at h2
  refine h2.trans (le_of_eq ?_)
  rw [add_mul, mul_assoc, abs_mul_abs_self, sq]

private theorem prm_int {f : ℝ → ℝ} {K : ℝ≥0} (hL : LipschitzWith K f) [IsFiniteMeasure
    (volume.restrict Ω)]
    (u : HL Ω) : Integrable (fun x => prm f (u x)) (volume.restrict Ω) := by
  have hc : Continuous (prm f) :=
      intervalIntegral.continuous_primitive (fun a b => hL.continuous.intervalIntegrable a b) 0
  have h1 := (Lp.memLp u)
  refine Integrable.mono' (((h1.integrable one_le_two).abs.const_mul |f 0|).add
      (h1.integrable_sq.const_mul (K : ℝ)))
    (hc.comp_aestronglyMeasurable h1.aestronglyMeasurable) (.of_forall fun x => prm_bound hL _)

/-- The potential of the superposition operator. -/
private noncomputable def pot (f : ℝ → ℝ) (u : HL Ω) : ℝ := ∫ x in Ω, prm f (u x)

private theorem nem_add_id {f : ℝ → ℝ} {K : ℝ≥0} (hL : LipschitzWith K f) (c : ℝ) {L : ℝ≥0}
    (hL' : LipschitzWith L fun r => f r + c * r) [IsFiniteMeasure (volume.restrict Ω)] (u : HL Ω) :
    nem (fun r => f r + c * r) u = nem f u + c • u := by
  refine Lp.ext ?_
  filter_upwards [nem_ae hL' u, nem_ae hL u, Lp.coeFn_add (nem f u) (c • u), Lp.coeFn_smul c u]
    with x h1 h2 h3 h4
  rw [h1, h3, Pi.add_apply, h2, h4]; rfl

private theorem pot_Pot (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) [IsFiniteMeasure
    (volume.restrict Ω)]
    {f : ℝ → ℝ} {K : ℝ≥0} (hL : LipschitzWith K f) {c : ℝ} (hc : 0 ≤ c)
    (hm : Monotone fun r => f r + c * r) : Pot (Neu Ω) (nem f) (pot f) c where
  c_nonneg := hc
  lip := ⟨K, nem_lip hL⟩
  sub a b := by
    have h1 : ⟪nem f a, b - a⟫ = ∫ x in Ω, f (a x) * (b x - a x) :=
      inner_HL (nem_ae hL a) (Lp.coeFn_sub b a)
    have h2 : ‖b - a‖ ^ 2 = ∫ x in Ω, (b x - a x) * (b x - a x) := by
      rw [← real_inner_self_eq_norm_sq, inner_HL (Lp.coeFn_sub b a) (Lp.coeFn_sub b a)]; rfl
    have hd : MemLp (fun x => b x - a x) 2 (volume.restrict Ω) := (Lp.memLp b).sub (Lp.memLp a)
    have i1 : Integrable (fun x => f (a x) * (b x - a x)) (volume.restrict Ω) :=
      (lip_memLp hL (Lp.memLp a)).integrable_mul hd
    have i2 : Integrable (fun x => (b x - a x) * (b x - a x)) (volume.restrict Ω) :=
        hd.integrable_mul hd
    rw [h1, h2, pot, pot, ← integral_const_mul, ← integral_sub i1 (i2.const_mul _),
      ← integral_sub (prm_int hL b) (prm_int hL a)]
    refine integral_mono (i1.sub (i2.const_mul _)) ((prm_int hL b).sub (prm_int hL a)) fun x => ?_
    have := prm_sub hL hm (a x) (b x)
    simp only
    linarith
  zero := by
    rw [pot]
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx
    rw [hx]; simp [prm]
  graph := by
    rintro ⟨u, z⟩ h
    have hL' : LipschitzWith (K + ‖c‖₊) fun r => f r + c * r := hL.add (by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.dist_eq, ← mul_sub, abs_mul]; rfl)
    have h1 := mono_Neu hΩ hb hm hL' h
    rw [nem_add_id hL c hL', inner_add_right, inner_smul_right] at h1
    simp only
    linarith

private theorem InitB_of_Vs (h𝒢 : SA (Neu Ω)) {u₀ : HL Ω} {p₀ : VL Ω} (h : (u₀, p₀) ∈ Vs Ω) :
    ∃ M, InitB h𝒢 M u₀ := by
  refine ⟨‖u₀‖ + ‖p₀‖ ^ 2, by linarith [sq_nonneg ‖p₀‖], fun δ hδ => ?_⟩
  set w := h𝒢.yos hδ u₀
  obtain ⟨p, hp, hpw⟩ := h𝒢.yos_spec hδ u₀
  change ∀ b ∈ Vs Ω, ⟪p, b.2⟫ = ⟪w, b.1⟫ at hpw
  have h1 := hpw _ h
  have h2 := hpw _ hp
  simp only at h1 h2
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      at h2
  have h3 : ‖p‖ ^ 2 ≤ ⟪w, u₀⟫ := by
    rw [h2]; linarith [mul_nonneg hδ.le (sq_nonneg ‖w‖)]
  have h4 : ⟪w, u₀⟫ ≤ 1 / 2 * ‖p‖ ^ 2 + 1 / 2 * ‖p₀‖ ^ 2 := h1 ▸ inner_le_half p p₀
  linarith [norm_nonneg u₀]

end

/-! ### Translation estimates -/

section

open MeasureTheory Set Filter Metric
open scoped Topology NNReal RealInnerProductSpace ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

variable {n : ℕ} {Ω : Set (E n)}

private theorem sq_int_le {h : ℝ → ℝ} (hc : Continuous h) :
    (∫ s in (0 : ℝ)..1, h s) ^ 2 ≤ ∫ s in (0 : ℝ)..1, h s ^ 2 := by
  set I := ∫ s in (0 : ℝ)..1, h s with hI
  have h1 : 0 ≤ ∫ s in (0 : ℝ)..1, (h s - I) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ => sq_nonneg _
  have h2 : ∀ s, (h s - I) ^ 2 = h s ^ 2 - 2 * I * h s + I ^ 2 := fun s => by ring
  simp only [h2] at h1
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, ← hI] at h1
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at h1
  linarith

/-- Average version of `(∫ h)² ≤ ∫ h²`. -/
private theorem sq_avg_le {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {h : X →
    ℝ}
    (h1 : Integrable h ν) (h2 : Integrable (fun x => h x ^ 2) ν) :
    (∫ x, h x ∂ν) ^ 2 ≤ ∫ x, h x ^ 2 ∂ν := by
  set I := ∫ x, h x ∂ν with hI
  have h3 : 0 ≤ ∫ x, (h x - I) ^ 2 ∂ν := integral_nonneg fun s => sq_nonneg _
  have h4 : ∀ s, (h s - I) ^ 2 = h s ^ 2 - 2 * I * h s + I ^ 2 := fun s => by ring
  simp only [h4] at h3
  have h5 : Integrable (fun x => 2 * I * h x) ν := h1.const_mul _
  have h6 : Integrable (fun x => h x ^ 2 - 2 * I * h x) ν := h2.sub h5
  rw [integral_add h6 (integrable_const _), integral_sub h2 h5, integral_const_mul, ← hI] at h3
  simp only [integral_const, probReal_univ, one_smul] at h3
  linarith

private theorem shift_le {g : E n → ℝ} (hg : Integrable g) (hg0 : ∀ x, 0 ≤ g x) {P : Set (E n)}
    (hP : MeasurableSet P) (hΩ : MeasurableSet Ω) {c : E n} (h : ∀ x ∈ P, x + c ∈ Ω) :
    ∫ x in P, g (x + c) ≤ ∫ x in Ω, g x := by
  rw [← integral_indicator hP, ← integral_indicator hΩ,
    ← integral_add_right_eq_self (μ := volume) (fun x => Ω.indicator g x) c]
  refine integral_mono ((hg.comp_add_right c).indicator hP) ((hg.indicator hΩ).comp_add_right c)
      fun x => ?_
  by_cases hx : x ∈ P
  · simp [indicator_of_mem hx, indicator_of_mem (h x hx)]
  · simp only [indicator_of_notMem hx]
    exact indicator_nonneg (fun _ _ => hg0 _) _

private theorem int_cb {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X]
    [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] [SecondCountableTopology X]
        [SecondCountableTopology Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : X × Y → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) : Integrable f (μ.prod ν) :=
  Integrable.of_bound hf.aestronglyMeasurable C (.of_forall hC)

private theorem tst_bdd {v : E n → ℝ} (hv : v ∈ Tst n) : ∃ C, ∀ x, ‖v x‖ ≤ C :=
  hv.2.exists_bound_of_continuous hv.1.continuous

private theorem gr_bdd {v : E n → ℝ} (hv : v ∈ Tst n) : ∃ C, ∀ x, ‖gr v x‖ ≤ C :=
  (gr_compact hv.2).exists_bound_of_continuous (gr_smooth hv.1).continuous

/-- Translation estimate. -/
private theorem trans_le {v : E n → ℝ} (hv : v ∈ Tst n) {P : Set (E n)} (hP : MeasurableSet P)
    [IsFiniteMeasure (volume.restrict P)] (hΩ : MeasurableSet Ω) {y : E n}
    (h : ∀ x ∈ P, ∀ s ∈ Ioc (0 : ℝ) 1, x + s • y ∈ Ω) :
    ∫ x in P, (v x - v (x + y)) ^ 2 ≤ ‖y‖ ^ 2 * ∫ x in Ω, ‖gr v x‖ ^ 2 := by
  have hgc : Continuous (gr v) := (gr_smooth hv.1).continuous
  have hvc : Continuous v := hv.1.continuous
  obtain ⟨C, hC⟩ := gr_bdd hv
  obtain ⟨B, hB⟩ := tst_bdd hv
  have hg : Integrable fun x => ‖gr v x‖ ^ 2 :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      ((gr_compact hv.2).comp_left (g := fun a : E n => ‖a‖ ^ 2) (by simp))
  have h1 : ∀ x, (v x - v (x + y)) ^ 2 ≤ ‖y‖ ^ 2 * ∫ s in (0 : ℝ)..1, ‖gr v (x + s • y)‖ ^ 2 := by
    intro x
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => v (x + s • y)) ⟪gr v (x + s • y), y⟫
        s := by
      intro s _
      rw [inner_gr]
      have h2 : HasDerivAt (fun s : ℝ => x + s • y) y s := by
        simpa using ((hasDerivAt_id s).smul_const y).const_add x
      exact (hv.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h2
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    simp only [one_smul, zero_smul, add_zero] at h3
    have h4 : (v x - v (x + y)) ^ 2 = (v (x + y) - v x) ^ 2 := by ring
    rw [h4, ← h3, ← intervalIntegral.integral_const_mul]
    refine (sq_int_le (by fun_prop)).trans ?_
    refine intervalIntegral.integral_mono_on zero_le_one (Continuous.intervalIntegrable (by
        fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun s _ => ?_
    rw [← mul_pow, ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [mul_comm]
    exact abs_real_inner_le_norm _ _
  have hci : Continuous fun x => ∫ s in (0 : ℝ)..1, ‖gr v (x + s • y)‖ ^ 2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1
  have hint1 : Integrable (fun x => (v x - v (x + y)) ^ 2) (volume.restrict P) := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) ((B + B) ^ 2)
        (.of_forall fun x => ?_)
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hB _) (hB _))) 2
  have hint2 : Integrable (Function.uncurry fun x (s : ℝ) => ‖gr v (x + s • y)‖ ^ 2)
      ((volume.restrict P).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    refine int_cb (by unfold Function.uncurry; fun_prop) (C := C ^ 2) fun x => ?_
    simp only [Function.uncurry]
    rw [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC _) 2
  have hint3 : Integrable (fun x => ∫ s in (0 : ℝ)..1, ‖gr v (x + s • y)‖ ^ 2)
      (volume.restrict P) := by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    exact hint2.integral_prod_left
  calc ∫ x in P, (v x - v (x + y)) ^ 2
      ≤ ∫ x in P, ‖y‖ ^ 2 * ∫ s in (0 : ℝ)..1, ‖gr v (x + s • y)‖ ^ 2 :=
        integral_mono hint1 (hint3.const_mul _) h1
    _ = ‖y‖ ^ 2 * ∫ s in Ioc (0 : ℝ) 1, ∫ x in P, ‖gr v (x + s • y)‖ ^ 2 := by
        rw [integral_const_mul]
        simp only [intervalIntegral.integral_of_le zero_le_one]
        rw [integral_integral_swap hint2]
    _ ≤ ‖y‖ ^ 2 * ∫ s in Ioc (0 : ℝ) 1, ∫ x in Ω, ‖gr v x‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        refine setIntegral_mono_on hint2.integral_prod_right (by simp) measurableSet_Ioc fun s hs =>
            ?_
        exact shift_le hg (fun x => by positivity) hP hΩ fun x hx => h x hx s hs
    _ = _ := by simp

end

/-! ### Averages over cones -/

section

open MeasureTheory Set Filter Metric
open scoped Topology NNReal RealInnerProductSpace ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

variable {n : ℕ} {Ω : Set (E n)}

/-- The averaging kernel at scale `t` over the ball `B(a, δ)`. -/
private noncomputable def ker (a : E n) (δ t : ℝ) (x y : E n) : ℝ :=
  (ball a δ).indicator (fun _ => (volume.real (ball a δ))⁻¹ * (t ^ n)⁻¹) (t⁻¹ • (y - x))

private theorem ker_nonneg (a : E n) (δ : ℝ) {t : ℝ} (ht : 0 < t) (x y : E n) : 0 ≤ ker a δ t x y :=
  indicator_nonneg (fun _ _ => by positivity) _

private theorem ker_le (a : E n) (δ : ℝ) {t : ℝ} (ht : 0 < t) (x y : E n) :
    ker a δ t x y ≤ (volume.real (ball a δ))⁻¹ * (t ^ n)⁻¹ :=
  indicator_le_self' (fun _ _ => by positivity) _

private theorem ker_meas (a : E n) (δ t : ℝ) : Measurable (Function.uncurry (ker a δ t)) := by
  unfold ker Function.uncurry
  exact (measurable_const.indicator measurableSet_ball).comp (by fun_prop)

/-- Averages over cones, as an integral against the kernel. -/
private theorem avg_eq (v : E n → ℝ) {a : E n} {δ t : ℝ} (ht : 0 < t) {x : E n}
    (hx : ∀ w ∈ ball a δ, x + t • w ∈ Ω) :
    ∫ w, v (x + t • w) ∂(ProbabilityTheory.cond volume (ball a δ)) = ∫ y in Ω, ker a δ t x y *
        v y := by
  have h1 : ∫ y in Ω, ker a δ t x y * v y = ∫ y, ker a δ t x y * v y := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    have : t⁻¹ • (y - x) ∉ ball a δ := fun h => hy (by
      have := hx _ h
      rwa [smul_smul, mul_inv_cancel₀ ht.ne', one_smul, add_sub_cancel] at this)
    rw [ker, indicator_of_notMem this, zero_mul]
  rw [h1, ← integral_add_left_eq_self (fun y => ker a δ t x y * v y) x]
  let F : E n → ℝ := fun w =>
    (ball a δ).indicator (fun _ => (volume.real (ball a δ))⁻¹ * (t ^ n)⁻¹) w * v (x + t • w)
  have h2 : ∀ y, ker a δ t x (x + y) * v (x + y) = F (t⁻¹ • y) := by
    intro y
    simp only [F, ker, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  rw [integral_congr_ae (.of_forall h2)]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume _ ht.le, finrank_euclideanSpace_fin,
    ProbabilityTheory.cond, integral_smul_measure]
  have h3 : ∀ w, F w =
      ((volume.real (ball a δ))⁻¹ * (t ^ n)⁻¹) * (ball a δ).indicator (fun w => v (x + t • w)) w :=
          by
    intro w
    by_cases hw : w ∈ ball a δ <;> simp [F, hw]
  simp only [h3]
  rw [integral_const_mul, integral_indicator measurableSet_ball, ENNReal.toReal_inv, smul_eq_mul,
      smul_eq_mul]
  have := (pow_pos ht n).ne'
  change _ = t ^ n * ((volume.real (ball a δ))⁻¹ * (t ^ n)⁻¹ * _)
  rw [measureReal_def]
  field_simp

private theorem patch_le {v : E n → ℝ} (hv : v ∈ Tst n) (hΩ : MeasurableSet Ω) {P : Set (E n)}
    (hP : MeasurableSet P) [IsFiniteMeasure (volume.restrict P)] {a : E n} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x ∈ P, ∀ w ∈ ball a δ, ∀ t ∈ Ioc (0 : ℝ) 1, x + t • w ∈ Ω) {t : ℝ}
        (ht : t ∈ Ioc (0 : ℝ) 1) :
    ∫ x in P, v x ^ 2 ≤ 2 * (t * (‖a‖ + δ)) ^ 2 * (∫ x in Ω, ‖gr v x‖ ^ 2) +
      2 * ∫ x in P, (∫ y in Ω, ker a δ t x y * v y) ^ 2 := by
  set ν := ProbabilityTheory.cond volume (ball a δ) with hν
  have hνp : IsProbabilityMeasure ν :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite (measure_ball_pos volume a hδ).ne'
      measure_ball_lt_top.ne
  have hvc : Continuous v := hv.1.continuous
  obtain ⟨B, hB⟩ := tst_bdd hv
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hae : ∀ᵐ w ∂ν, w ∈ ball a δ := ProbabilityTheory.ae_cond_mem measurableSet_ball
  have hdb : ∀ x y, ‖(v x - v y) ^ 2‖ ≤ (B + B) ^ 2 := fun x y => by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hB _) (hB _))) 2
  have i1 : Integrable (Function.uncurry fun x w => (v x - v (x + t • w)) ^ 2)
      ((volume.restrict P).prod ν) :=
    int_cb (by unfold Function.uncurry; fun_prop) fun x => hdb _ _
  have hav : Continuous fun x => ∫ w, v (x + t • w) ∂ν := by
    refine continuous_of_dominated (bound := fun _ => B) (fun x => Continuous.aestronglyMeasurable
        (by fun_prop))
      (fun x => .of_forall fun w => hB _) (integrable_const _) (.of_forall fun w => by fun_prop)
  have havb : ∀ x, ‖∫ w, v (x + t • w) ∂ν‖ ≤ B := fun x => by
    refine (norm_integral_le_of_norm_le_const (.of_forall fun w => hB _)).trans (le_of_eq ?_)
    simp
  have iv : ∀ x, Integrable (fun w => v (x + t • w)) ν := fun x =>
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) B (.of_forall fun w => hB _)
  -- the difference with the average
  have d1 : ∀ x, (v x - ∫ w, v (x + t • w) ∂ν) ^ 2 ≤ ∫ w, (v x - v (x + t • w)) ^ 2 ∂ν :=
      fun x => by
    have e : v x - ∫ w, v (x + t • w) ∂ν = ∫ w, (v x - v (x + t • w)) ∂ν := by
      rw [integral_sub (integrable_const _) (iv x)]; simp
    rw [e]
    refine sq_avg_le ((integrable_const _).sub (iv x)) ?_
    exact Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) ((B + B) ^ 2)
      (.of_forall fun w => hdb _ _)
  have bcp : ∀ {g : E n → ℝ}, Continuous g → (∃ C, ∀ x, ‖g x‖ ≤ C) →
      Integrable g (volume.restrict P) :=
    fun hg ⟨C, hC⟩ => Integrable.of_bound hg.aestronglyMeasurable C (.of_forall hC)
  have d2 : ∫ x in P, (v x - ∫ w, v (x + t • w) ∂ν) ^ 2 ≤ (t * (‖a‖ + δ)) ^ 2 * ∫ x in Ω,
      ‖gr v x‖ ^ 2 := by
    have j1 : ∫ x in P, (v x - ∫ w, v (x + t • w) ∂ν) ^ 2 ≤ ∫ x in P, ∫ w,
        (v x - v (x + t • w)) ^ 2 ∂ν := by
      refine integral_mono (bcp (by fun_prop) ⟨(B + B) ^ 2, fun x => ?_⟩) i1.integral_prod_left d1
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hB _) (havb _)))
          2
    refine j1.trans ?_
    rw [integral_integral_swap i1]
    have j2 : ∫ w, (∫ x in P, (v x - v (x + t • w)) ^ 2) ∂ν ≤ ∫ _w, (t * (‖a‖ + δ)) ^ 2 *
        (∫ x in Ω, ‖gr v x‖ ^ 2) ∂ν := by
      refine integral_mono_ae i1.integral_prod_right (integrable_const _) ?_
      filter_upwards [hae] with w hw
      refine (trans_le hv hP hΩ (y := t • w) fun x hx s hs => ?_).trans ?_
      · rw [smul_smul]
        exact h x hx w hw _ ⟨mul_pos hs.1 ht.1, (mul_le_mul hs.2 ht.2 ht.1.le zero_le_one).trans_eq
            (one_mul 1)⟩
      · refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
          (integral_nonneg fun x => by positivity)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
        refine mul_le_mul_of_nonneg_left ?_ ht.1.le
        have : ‖w‖ ≤ ‖a‖ + dist w a := by
          rw [dist_eq_norm]
          calc ‖w‖ = ‖a + (w - a)‖ := by rw [add_sub_cancel]
            _ ≤ _ := norm_add_le _ _
        linarith [mem_ball.1 hw]
    refine j2.trans (le_of_eq ?_)
    simp
  have d3 : ∫ x in P, (∫ y in Ω, ker a δ t x y * v y) ^ 2 = ∫ x in P, (∫ w, v (x + t • w) ∂ν) ^ 2 :=
      by
    refine setIntegral_congr_fun hP fun x hx => ?_
    rw [← avg_eq v ht.1 fun w hw => h x hx w hw t ht]
  rw [d3]
  have hsb : ∀ {g : E n → ℝ}, (∀ x, ‖g x‖ ≤ B) → ∀ x, ‖g x ^ 2‖ ≤ B ^ 2 := fun hg x => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hg x) 2
  have k1 : ∫ x in P, v x ^ 2 ≤ ∫ x in P, (2 * (v x - ∫ w, v (x + t • w) ∂ν) ^ 2 + 2 *
      (∫ w, v (x + t • w) ∂ν) ^ 2) := by
    have m1 : Integrable (fun x => (v x - ∫ w, v (x + t • w) ∂ν) ^ 2) (volume.restrict P) :=
      bcp (by fun_prop) ⟨(B + B) ^ 2, fun x => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
            (add_le_add (hB _) (havb _))) 2⟩
    have m2 : Integrable (fun x => (∫ w, v (x + t • w) ∂ν) ^ 2) (volume.restrict P) :=
      bcp (by fun_prop) ⟨B ^ 2, hsb havb⟩
    refine integral_mono (bcp (by fun_prop) ⟨B ^ 2, hsb hB⟩) ((m1.const_mul 2).add (m2.const_mul 2))
        fun x => ?_
    simp only
    nlinarith [sq_nonneg (v x - 2 * ∫ w, v (x + t • w) ∂ν)]
  rw [integral_add ((bcp (by fun_prop) ⟨(B + B) ^ 2, fun x => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
            (add_le_add (hB _) (havb _))) 2⟩).const_mul 2)
    ((bcp (by fun_prop) ⟨B ^ 2, hsb havb⟩).const_mul 2), integral_const_mul, integral_const_mul]
        at k1
  linarith

/-- The averaged part in terms of the `L¹` norm. -/
private theorem patch_L1 {v : E n → ℝ} (hv : v ∈ Tst n) (hΩ : MeasurableSet Ω) {P : Set (E n)}
    (hP : MeasurableSet P) [IsFiniteMeasure (volume.restrict P)] {a : E n} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x ∈ P, ∀ w ∈ ball a δ, ∀ t ∈ Ioc (0 : ℝ) 1, x + t • w ∈ Ω) {t : ℝ}
        (ht : t ∈ Ioc (0 : ℝ) 1) :
    ∫ x in P, (∫ y in Ω, ker a δ t x y * v y) ^ 2 ≤
      (volume.real (ball a δ))⁻¹ * (t ^ n)⁻¹ * (∫ y in Ω, |v y|) ^ 2 := by
  set ν := ProbabilityTheory.cond volume (ball a δ) with hν
  have hνp : IsProbabilityMeasure ν :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite (measure_ball_pos volume a hδ).ne'
      measure_ball_lt_top.ne
  have hvc : Continuous v := hv.1.continuous
  obtain ⟨B, hB⟩ := tst_bdd hv
  have hae : ∀ᵐ w ∂ν, w ∈ ball a δ := ProbabilityTheory.ae_cond_mem measurableSet_ball
  have hva : Integrable fun x => |v x| := (hvc.integrable_of_hasCompactSupport hv.2).abs
  set M := (volume.real (ball a δ))⁻¹ * (t ^ n)⁻¹ with hM
  have hM0 : 0 ≤ M := by have := ht.1; positivity
  set N := ∫ y in Ω, |v y| with hN
  have hN0 : 0 ≤ N := integral_nonneg fun _ => abs_nonneg _
  have iv : ∀ x, Integrable (fun w => |v (x + t • w)|) ν := fun x =>
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) B (.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_abs]; exact hB _)
  have hav : Continuous fun x => ∫ w, |v (x + t • w)| ∂ν := by
    refine continuous_of_dominated (bound := fun _ => B) (fun x => Continuous.aestronglyMeasurable
        (by fun_prop))
      (fun x => .of_forall fun w => ?_) (integrable_const _) (.of_forall fun w => by fun_prop)
    rw [Real.norm_eq_abs, abs_abs]; exact hB _
  have i1 : Integrable (Function.uncurry fun x w => |v (x + t • w)|) ((volume.restrict P).prod ν) :=
    int_cb (by unfold Function.uncurry; fun_prop) (C := B) fun x => by
      simp only [Function.uncurry]
      rw [Real.norm_eq_abs, abs_abs]; exact hB _
  have e1 : ∀ x ∈ P, |∫ y in Ω, ker a δ t x y * v y| ≤ M * N := fun x hx => by
    refine (abs_integral_le_integral_abs).trans ?_
    rw [hN, ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun y => abs_nonneg _) (hva.restrict.const_mul M)
        (.of_forall fun y => ?_)
    simp only
    rw [abs_mul, abs_of_nonneg (ker_nonneg a δ ht.1 x y)]
    exact mul_le_mul_of_nonneg_right (ker_le a δ ht.1 x y) (abs_nonneg _)
  have e2 : ∀ x ∈ P, |∫ y in Ω, ker a δ t x y * v y| ≤ ∫ w, |v (x + t • w)| ∂ν := fun x hx => by
    rw [← avg_eq v ht.1 fun w hw => h x hx w hw t ht]
    exact abs_integral_le_integral_abs
  have e3 : ∫ x in P, ∫ w, |v (x + t • w)| ∂ν ≤ N := by
    rw [integral_integral_swap i1]
    have : ∫ w, (∫ x in P, |v (x + t • w)|) ∂ν ≤ ∫ _w, N ∂ν := by
      refine integral_mono_ae i1.integral_prod_right (integrable_const _) ?_
      filter_upwards [hae] with w hw
      exact shift_le hva (fun _ => abs_nonneg _) hP hΩ fun x hx => h x hx w hw t ht
    simpa using this
  calc ∫ x in P, (∫ y in Ω, ker a δ t x y * v y) ^ 2
      ≤ ∫ x in P, M * N * ∫ w, |v (x + t • w)| ∂ν := by
        refine integral_mono_of_nonneg (.of_forall fun x => sq_nonneg _)
            (i1.integral_prod_left.const_mul _) ?_
        filter_upwards [ae_restrict_mem hP] with x hx
        rw [← sq_abs, sq]
        exact mul_le_mul (e1 x hx) (e2 x hx) (abs_nonneg _) (mul_nonneg hM0 hN0)
    _ ≤ M * N * N := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left e3 (mul_nonneg hM0 hN0)
    _ = _ := by ring

end

/-! ### Inward cones of smooth bounded domains -/

section

open MeasureTheory Set Filter Metric
open scoped Topology NNReal RealInnerProductSpace ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.NeumannCylinder

variable {n : ℕ} {Ω : Set (E n)}

/-- `Ω̄` is covered by finitely many balls that carry a common inward cone. -/
private def ConeCover (Ω : Set (E n)) : Prop :=
  ∃ (s : Finset (E n)) (r : E n → ℝ) (a : E n → E n) (δ : E n → ℝ),
    closure Ω ⊆ ⋃ b ∈ s, ball b (r b) ∧ ∀ b ∈ s, 0 < r b ∧ 0 < δ b ∧
      ∀ x ∈ closure Ω ∩ ball b (r b), ∀ w ∈ ball (a b) (δ b), ∀ t ∈ Ioc (0 : ℝ) 1, x + t • w ∈ Ω

private theorem domain_isOpen (h : IsSmoothBoundedDomain Ω) : IsOpen Ω := by
  obtain ⟨ρ, hρ, rfl, -⟩ := h.exists_definingFunction
  exact isOpen_lt hρ.continuous continuous_const

private theorem cone_at {ρ : E n → ℝ} (hρ : ContDiff ℝ ∞ ρ) (h0 : ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0)
    {x₀ : E n}
    (hx₀ : ρ x₀ ≤ 0) : ∃ r > 0, ∃ a : E n, ∃ δ > 0, ∀ x, ρ x ≤ 0 → x ∈ ball x₀ r →
      ∀ w ∈ ball a δ, ∀ t ∈ Ioc (0 : ℝ) 1, ρ (x + t • w) < 0 := by
  rcases hx₀.lt_or_eq with h | h
  · obtain ⟨η, hη, hb⟩ := Metric.isOpen_iff.1 (isOpen_lt hρ.continuous continuous_const) x₀ h
    refine ⟨η / 2, by positivity, 0, η / 2, by positivity, fun x _ hx w hw t ht => hb ?_⟩
    rw [mem_ball, dist_eq_norm] at hx hw ⊢
    rw [sub_zero] at hw
    calc ‖x + t • w - x₀‖ = ‖(x - x₀) + t • w‖ := by congr 1; abel
      _ ≤ ‖x - x₀‖ + t * ‖w‖ := (norm_add_le _ _).trans (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1])
      _ ≤ ‖x - x₀‖ + 1 * ‖w‖ := by gcongr; exact ht.2
      _ < η := by linarith
  · have hN := h0 x₀ h
    obtain ⟨e, he⟩ : ∃ e, fderiv ℝ ρ x₀ e < 0 := by
      obtain ⟨e, he⟩ := DFunLike.ne_iff.1 hN
      rcases lt_or_gt_of_ne he with h1 | h1
      · exact ⟨e, h1⟩
      · exact ⟨-e, by rw [map_neg]; simpa using h1⟩
    have hcont : Continuous fun q : E n × E n => fderiv ℝ ρ q.1 q.2 :=
      ((hρ.continuous_fderiv (by simp)).comp continuous_fst).clm_apply continuous_snd
    obtain ⟨η, hη, hb⟩ := Metric.isOpen_iff.1 (isOpen_lt hcont continuous_const) (x₀, e) he
    have hb' : ∀ y ∈ ball x₀ η, ∀ w ∈ ball e η, fderiv ℝ ρ y w < 0 := fun y hy w hw =>
      hb (show (y, w) ∈ ball (x₀, e) η by rw [← ball_prod_same]; exact ⟨hy, hw⟩)
    set c := η / (2 * (‖e‖ + η)) with hc
    have hc0 : 0 < c := by positivity
    refine ⟨η / 2, by positivity, c • e, c * η, by positivity, fun x hx0 hx w hw t ht => ?_⟩
    have hw' : c⁻¹ • w ∈ ball e η := by
      rw [mem_ball, dist_eq_norm] at hw ⊢
      have : c⁻¹ • w - e = c⁻¹ • (w - c • e) :=
          by rw [smul_sub, smul_smul, inv_mul_cancel₀ hc0.ne', one_smul]
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc0), inv_mul_lt_iff₀ hc0]
      exact hw
    have hwn : ‖w‖ ≤ η / 2 := by
      rw [mem_ball, dist_eq_norm] at hw
      calc ‖w‖ = ‖(w - c • e) + c • e‖ := by rw [sub_add_cancel]
        _ ≤ c * η + c * ‖e‖ := (norm_add_le _ _).trans (add_le_add hw.le (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc0]))
        _ = η / 2 := by rw [hc]; field_simp; ring
    have hin : ∀ s ∈ Icc (0 : ℝ) 1, x + s • w ∈ ball x₀ η := fun s hs => by
      rw [mem_ball, dist_eq_norm] at hx ⊢
      calc ‖x + s • w - x₀‖ = ‖(x - x₀) + s • w‖ := by congr 1; abel
        _ ≤ ‖x - x₀‖ + s * ‖w‖ := (norm_add_le _ _).trans (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1])
        _ ≤ ‖x - x₀‖ + 1 * ‖w‖ := by gcongr; exact hs.2
        _ < η := by linarith
    have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ρ (x + s • w)) (fderiv ℝ ρ (x + s • w) w) s :=
        fun s => by
      have h2 : HasDerivAt (fun s : ℝ => x + s • w) w s := by
        simpa using ((hasDerivAt_id s).smul_const w).const_add x
      exact (hρ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h2
    have hanti : StrictAntiOn (fun s : ℝ => ρ (x + s • w)) (Icc 0 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) (fun s _ =>
          (hd s).continuousAt.continuousWithinAt) fun s hs => ?_
      rw [interior_Icc] at hs
      rw [(hd s).deriv]
      have h1 := hb' _ (hin s ⟨hs.1.le, hs.2.le⟩) _ hw'
      rw [map_smul, smul_eq_mul] at h1
      exact (pos_iff_neg_of_mul_neg h1).1 (inv_pos.2 hc0)
    have := hanti ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2⟩ ht.1
    simp only [zero_smul, add_zero] at this
    linarith

private theorem coneCover (h : IsSmoothBoundedDomain Ω) : ConeCover Ω := by
  obtain ⟨ρ, hρ, hΩ, h0⟩ := h.exists_definingFunction
  have hcl : closure Ω ⊆ {x | ρ x ≤ 0} := by
    refine closure_minimal ?_ (isClosed_le hρ.continuous continuous_const)
    rw [hΩ]
    exact fun x hx => (show ρ x < 0 from hx).le
  have hex : ∀ b : E n, ∃ r > 0, ∃ a : E n, ∃ δ > 0, b ∈ closure Ω → ∀ x, ρ x ≤ 0 → x ∈ ball b r →
      ∀ w ∈ ball a δ, ∀ t ∈ Ioc (0 : ℝ) 1, ρ (x + t • w) < 0 := fun b => by
    by_cases hb : b ∈ closure Ω
    · obtain ⟨r, hr, a, δ, hδ, H⟩ := cone_at hρ h0 (hcl hb)
      exact ⟨r, hr, a, δ, hδ, fun _ => H⟩
    · exact ⟨1, one_pos, 0, 1, one_pos, fun h => absurd h hb⟩
  choose r hr a δ hδ H using hex
  have hcp : IsCompact (closure Ω) := h.isBounded.isCompact_closure
  obtain ⟨s, hs, hsc⟩ := hcp.elim_nhds_subcover (fun b => ball b (r b)) fun b _ => ball_mem_nhds b
      (hr b)
  refine ⟨s, r, a, δ, hsc, fun b hb => ⟨hr b, hδ b, fun x hx w hw t ht => ?_⟩⟩
  rw [hΩ]
  exact H b (hs b hb) x (hcl hx.1) hx.2 w hw t ht

end

/-! ### Compactness and the Nash-type inequality -/

section

open MeasureTheory Set Filter Metric
open scoped Topology NNReal RealInnerProductSpace ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.NeumannCylinder

variable {n : ℕ} {Ω : Set (E n)}

private theorem ker_memLp [IsFiniteMeasure (volume.restrict Ω)] (a : E n) (δ : ℝ) {t : ℝ}
    (ht : 0 < t)
    (x : E n) :
    MemLp (ker a δ t x) 2 (volume.restrict Ω) :=
  MemLp.of_bound ((ker_meas a δ t).comp measurable_prodMk_left).aestronglyMeasurable
    ((volume.real (ball a δ))⁻¹ * (t ^ n)⁻¹) (.of_forall fun y => by
      rw [Real.norm_of_nonneg (ker_nonneg a δ ht x y)]; exact ker_le a δ ht x y)

/-- Averages of an `L²` function against the kernel. -/
private noncomputable def av (a : E n) (δ t : ℝ) (v : HL Ω) (x : E n) : ℝ :=
    ∫ y in Ω, ker a δ t x y * v y

variable [IsFiniteMeasure (volume.restrict Ω)]

private theorem av_eq (a : E n) (δ : ℝ) {t : ℝ} (ht : 0 < t) (v : HL Ω) (x : E n) :
    av a δ t v x = ⟪(ker_memLp a δ ht x).toLp _, v⟫ :=
  (inner_HL (MemLp.coeFn_toLp _) (ae_eq_refl _)).symm

private theorem av_bound (a : E n) (δ : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ M, 0 ≤ M ∧ ∀ (v : HL Ω) (x : E n), |av a δ t v x| ≤ M * ‖v‖ := by
  set c := (volume.real (ball a δ))⁻¹ * (t ^ n)⁻¹
  have hc : 0 ≤ c := by positivity
  refine ⟨(measureUnivNNReal (volume.restrict Ω) : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹ * c, by
      positivity, fun v x => ?_⟩
  rw [av_eq a δ ht]
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine Lp.norm_le_of_ae_bound hc ?_
  filter_upwards [MemLp.coeFn_toLp (ker_memLp (Ω := Ω) a δ ht x)] with y hy
  rw [hy, Real.norm_of_nonneg (ker_nonneg a δ ht x y)]
  exact ker_le a δ ht x y

omit [IsFiniteMeasure (volume.restrict Ω)] in
private theorem av_meas (a : E n) (δ t : ℝ) (v : HL Ω) (P : Set (E n)) :
    AEStronglyMeasurable (av a δ t v) (volume.restrict P) := by
  have h1 : AEStronglyMeasurable (Function.uncurry (ker a δ t)) ((volume.restrict P).prod
      (volume.restrict Ω)) :=
    (ker_meas a δ t).aestronglyMeasurable
  exact (h1.mul (Lp.memLp v).aestronglyMeasurable.comp_snd).integral_prod_right'

private theorem av_tendsto (a : E n) (δ : ℝ) {t : ℝ} (ht : 0 < t) {P : Set (E n)}
    [IsFiniteMeasure (volume.restrict P)] {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
        {v : ι → HL Ω} {w : HL Ω}
    {C : ℝ} (hb : ∀ᶠ i in l, ‖v i‖ ≤ C)
    (hw : ∀ g, Tendsto (fun i => ⟪g, v i⟫) l (𝓝 ⟪g, w⟫)) :
    Tendsto (fun i => ∫ x in P, av a δ t (v i) x ^ 2) l (𝓝 (∫ x in P, av a δ t w x ^ 2)) := by
  obtain ⟨M, hM, h⟩ := av_bound (Ω := Ω) a δ ht
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (M * C) ^ 2)
    (.of_forall fun i => (av_meas a δ t (v i) P).pow 2) ?_ (integrable_const _) (.of_forall fun x =>
        ?_)
  · filter_upwards [hb] with i hi
    refine .of_forall fun x => ?_
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((h _ _).trans (mul_le_mul_of_nonneg_left hi hM)) 2
  · simp only [av_eq a δ ht]
    exact (hw _).pow 2

private theorem av_cont (a : E n) (δ : ℝ) {t : ℝ} (ht : 0 < t) {P : Set (E n)} [IsFiniteMeasure
    (volume.restrict P)] :
    Continuous fun v : HL Ω => ∫ x in P, av a δ t v x ^ 2 := by
  rw [continuous_iff_continuousAt]
  intro v
  refine av_tendsto a δ ht (C := ‖v‖ + 1) ?_ fun g => ?_
  · have := (continuous_norm (E := HL Ω)).tendsto v
    exact (this.eventually (gt_mem_nhds (lt_add_one ‖v‖))).mono fun _ h => h.le
  · exact (continuous_const.inner continuous_id).tendsto v

/-- The `L¹` norm on `L²(Ω)`. -/
private theorem L1_eq (v : HL Ω) : ∫ x in Ω, |v x| = ⟪(memLp_const (1 : ℝ)).toLp _,
    nem (fun r => |r|) v⟫ :=
    by
  have hL : LipschitzWith 1 fun r : ℝ => |r| := lipschitzWith_one_norm
  rw [inner_HL (MemLp.coeFn_toLp _) (nem_ae hL v)]
  simp

private theorem L1_cont : Continuous fun v : HL Ω => ∫ x in Ω, |v x| := by
  have hL : LipschitzWith 1 fun r : ℝ => |r| := lipschitzWith_one_norm
  simp only [L1_eq]
  exact continuous_const.inner (nem_lip hL).continuous

omit [IsFiniteMeasure (volume.restrict Ω)] in
private theorem sum_patch (hΩ : IsOpen Ω) {s : Finset (E n)} {r : E n → ℝ}
    (hc : closure Ω ⊆ ⋃ b ∈ s, ball b (r b)) {v : E n → ℝ} (hv : v ∈ Tst n) :
    ∫ x in Ω, v x ^ 2 ≤ ∑ b ∈ s, ∫ x in Ω ∩ ball b (r b), v x ^ 2 := by
  have hvc := hv.1.continuous
  have hi : Integrable (fun x => v x ^ 2) volume :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (hv.2.comp_left (g := fun a : ℝ => a ^ 2) (by simp))
  have hm : ∀ b, MeasurableSet (Ω ∩ ball b (r b)) :=
      fun b => hΩ.measurableSet.inter measurableSet_ball
  rw [← integral_indicator hΩ.measurableSet]
  simp only [← fun b => integral_indicator (μ := volume) (f := fun x => v x ^ 2) (hm b)]
  rw [← integral_finsetSum _ fun b _ => hi.indicator (hm b)]
  refine integral_mono (hi.indicator hΩ.measurableSet) (integrable_finsetSum _ fun b _ =>
      hi.indicator (hm b)) fun x => ?_
  have hn : ∀ b, 0 ≤ (Ω ∩ ball b (r b)).indicator (fun x => v x ^ 2) x := fun b =>
    indicator_nonneg (fun _ _ => sq_nonneg _) _
  by_cases hx : x ∈ Ω
  · obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 (hc (subset_closure hx))
    rw [indicator_of_mem hx]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun b _ => hn b) hb)
    exact (indicator_of_mem (show x ∈ Ω ∩ ball b (r b) from ⟨hx, hxb⟩) (fun x => v x ^ 2)).symm
  · rw [indicator_of_notMem hx]
    exact Finset.sum_nonneg fun b _ => hn b

omit [IsFiniteMeasure (volume.restrict Ω)] in
private theorem jet_norms (v : Tst n) : ‖(jet Ω v).1‖ ^ 2 = ∫ x in Ω, v.1 x ^ 2 ∧
    ‖(jet Ω v).2‖ ^ 2 = ∫ x in Ω, ‖gr v.1 x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_HL (jet_fst v) (jet_fst v),
    inner_VL (jet_snd v) (jet_snd v)]
  simp only [real_inner_self_eq_norm_sq, sq, and_self]

private theorem fin_patch (P : Set (E n)) : IsFiniteMeasure (volume.restrict (Ω ∩ P)) :=
  ⟨by
    rw [Measure.restrict_apply_univ]
    refine (measure_mono inter_subset_left).trans_lt ?_
    have := measure_lt_top (volume.restrict Ω) univ
    rwa [Measure.restrict_apply_univ] at this⟩

/-- **Nash-type inequality** on `H¹(Ω)`. -/
private theorem nash (hΩ : IsOpen Ω) (hC : ConeCover Ω) : ∃ C, 0 ≤ C ∧ ∀ x ∈ Vs Ω, ∀ t ∈
    Ioc (0 : ℝ) 1,
    ‖x.1‖ ^ 2 ≤ C * (t ^ 2 * ‖x.2‖ ^ 2 + (t ^ n)⁻¹ * (∫ y in Ω, |x.1 y|) ^ 2) := by
  obtain ⟨s, r, a, δ, hc, h⟩ := hC
  set C := ∑ b ∈ s, (2 * (‖a b‖ + δ b) ^ 2 + 2 * (volume.real (ball (a b) (δ b)))⁻¹)
  refine ⟨C, Finset.sum_nonneg fun b _ => by positivity, fun x hx t ht => ?_⟩
  refine Vs_induct (P := fun x => ‖x.1‖ ^ 2 ≤ C * (t ^ 2 * ‖x.2‖ ^ 2 + (t ^ n)⁻¹ *
      (∫ y in Ω, |x.1 y|) ^ 2))
    (isClosed_le (by fun_prop) ?_) (fun v => ?_) hx
  · have := (L1_cont (Ω := Ω)).comp (continuous_fst (Y := VL Ω))
    simp only [Function.comp_def] at this
    fun_prop
  · have e1 : ∫ y in Ω, |(jet Ω v).1 y| = ∫ y in Ω, |v.1 y| := integral_congr_ae (by
      filter_upwards [jet_fst (Ω := Ω) v] with y hy
      rw [hy])
    rw [(jet_norms v).1, (jet_norms v).2, e1]
    refine (sum_patch hΩ hc v.2).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun b hb => ?_
    obtain ⟨-, hδ, hcone⟩ := h b hb
    have := fin_patch (Ω := Ω) (ball b (r b))
    have hcone' : ∀ x ∈ Ω ∩ ball b (r b), ∀ w ∈ ball (a b) (δ b), ∀ t ∈ Ioc (0 : ℝ) 1, x + t • w ∈
        Ω :=
      fun x hx => hcone x ⟨subset_closure hx.1, hx.2⟩
    have hP := hΩ.measurableSet.inter (measurableSet_ball (x := b) (ε := r b))
    have h1 := patch_le v.2 hΩ.measurableSet hP hδ hcone' ht
    have h2 := patch_L1 v.2 hΩ.measurableSet hP hδ hcone' ht
    set A := ∫ x in Ω, ‖gr v.1 x‖ ^ 2
    set N := (∫ y in Ω, |v.1 y|) ^ 2
    have hA : 0 ≤ A := integral_nonneg fun x => by positivity
    have hN : 0 ≤ N := sq_nonneg _
    have ht0 := ht.1
    set c := (volume.real (ball (a b) (δ b)))⁻¹
    have hc0 : 0 ≤ c := by positivity
    have q1 : 0 ≤ (‖a b‖ + δ b) ^ 2 * ((t ^ n)⁻¹ * N) := by positivity
    have q2 : 0 ≤ c * (t ^ 2 * A) := by positivity
    calc _ ≤ 2 * (t * (‖a b‖ + δ b)) ^ 2 * A + 2 * (c * (t ^ n)⁻¹ * N) := by linarith
      _ ≤ _ := by linarith

/-- **Rellich compactness** for the Neumann operator. -/
private theorem Neu_Cpt (hΩ : IsOpen Ω) (hC : ConeCover Ω) : Cpt (Neu Ω) := by
  intro C v ζ w hG hv hζ hw
  obtain ⟨s, r, a, δ, hc, h⟩ := hC
  have hfin : ∀ b, IsFiniteMeasure (volume.restrict (Ω ∩ ball b (r b))) := fun b => fin_patch _
  set D := ∑ b ∈ s, 2 * (‖a b‖ + δ b) ^ 2
  have hD : 0 ≤ D := Finset.sum_nonneg fun b _ => by positivity
  let Ψ : ℝ → HL Ω → ℝ := fun t v => ∑ b ∈ s, 2 * ∫ x in Ω ∩ ball b (r b), av (a b) (δ b) t v x ^ 2
  have key : ∀ x ∈ Vs Ω, ∀ t ∈ Ioc (0 : ℝ) 1, ‖x.1‖ ^ 2 ≤ D * (t ^ 2 * ‖x.2‖ ^ 2) + Ψ t x.1 := by
    intro x hx t ht
    refine Vs_induct (P := fun x => ‖x.1‖ ^ 2 ≤ D * (t ^ 2 * ‖x.2‖ ^ 2) + Ψ t x.1)
      (isClosed_le (by fun_prop) ?_) (fun v => ?_) hx
    · have h1 : Continuous (Ψ t) := continuous_finsetSum _ fun b _ =>
        continuous_const.mul (av_cont (a b) (δ b) ht.1)
      fun_prop
    · have e1 : ∀ b, (fun x => av (a b) (δ b) t (jet Ω v).1 x) = fun x => ∫ y in Ω,
        ker (a b) (δ b) t x y * v.1 y :=
        fun b => funext fun x => integral_congr_ae (by
          filter_upwards [jet_fst (Ω := Ω) v] with y hy
          rw [hy])
      rw [(jet_norms v).1, (jet_norms v).2]
      refine (sum_patch hΩ hc v.2).trans ?_
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun b hb => ?_
      obtain ⟨-, hδ, hcone⟩ := h b hb
      have hcone' : ∀ x ∈ Ω ∩ ball b (r b), ∀ w ∈ ball (a b) (δ b), ∀ t ∈ Ioc (0 : ℝ) 1, x + t • w ∈
          Ω :=
        fun x hx => hcone x ⟨subset_closure hx.1, hx.2⟩
      have hP := hΩ.measurableSet.inter (measurableSet_ball (x := b) (ε := r b))
      have h1 := patch_le v.2 hΩ.measurableSet hP hδ hcone' ht
      have e2 := congrArg (fun g : E n → ℝ => ∫ x in Ω ∩ ball b (r b), g x ^ 2) (e1 b)
      rw [e2]
      linarith
  have hsub : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ u u' : HL Ω, Ψ t (u - u') ≤ 2 * Ψ t u + 2 * Ψ t u' := by
    intro t ht u u'
    simp only [Ψ, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ => ?_
    have hi : ∀ u : HL Ω, Integrable (fun x => av (a b) (δ b) t u x ^ 2)
        (volume.restrict (Ω ∩ ball b (r b))) := by
      intro u
      obtain ⟨M, -, hM⟩ := av_bound (Ω := Ω) (a b) (δ b) ht.1
      refine Integrable.of_bound ((av_meas _ _ _ u _).pow 2) ((M * ‖u‖) ^ 2) (.of_forall fun x =>
          ?_)
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hM _ _) 2
    have h1 : ∫ x in Ω ∩ ball b (r b), av (a b) (δ b) t (u - u') x ^ 2 ≤
        ∫ x in Ω ∩ ball b (r b), (2 * av (a b) (δ b) t u x ^ 2 + 2 * av (a b) (δ b) t u' x ^ 2) :=
            by
      refine integral_mono (hi _) (((hi u).const_mul 2).add ((hi u').const_mul 2)) fun x => ?_
      simp only [av_eq _ _ ht.1, inner_sub_right]
      nlinarith [sq_nonneg (⟪(ker_memLp (Ω := Ω) (a b) (δ b) ht.1 x).toLp _, u⟫ +
        ⟪(ker_memLp (Ω := Ω) (a b) (δ b) ht.1 x).toLp _, u'⟫)]
    rw [integral_add ((hi u).const_mul 2) ((hi u').const_mul 2), integral_const_mul,
        integral_const_mul] at h1
    linarith
  have hzero : ∀ t ∈ Ioc (0 : ℝ) 1, Tendsto (fun k => Ψ t (v k - w)) atTop (𝓝 0) := by
    intro t ht
    have : Tendsto (fun k => Ψ t (v k - w)) atTop (𝓝 (Ψ t 0)) := by
      refine tendsto_finsetSum _ fun b _ => (av_tendsto (a b) (δ b) ht.1 (C := C + ‖w‖) ?_ fun g =>
          ?_).const_mul 2
      · exact .of_forall fun k => (norm_sub_le _ _).trans (add_le_add (hv k) le_rfl)
      · have := (hw g).sub_const ⟪g, w⟫
        simpa [inner_sub_right] using this
    have h0 : Ψ t 0 = 0 := by simp [Ψ, av_eq _ _ ht.1]
    rwa [h0] at this
  choose p hp hpz using fun k => mem_Neu.1 (hG k)
  have hpn : ∀ k, ‖p k‖ ^ 2 ≤ C := fun k => by
    have := hpz k _ (hp k)
    simp only [real_inner_self_eq_norm_sq] at this
    rw [this]; exact hζ k
  have hC0 : 0 ≤ C := (sq_nonneg _).trans (hpn 0)
  have hcau : CauchySeq v := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    set T := min 1 (ε ^ 2 / (2 * (D * (4 * C) + 1))) with hT
    have hD4 : 0 ≤ D * (4 * C) := by positivity
    have hT0 : 0 < T := lt_min one_pos (by positivity)
    have hTm : T ∈ Ioc (0 : ℝ) 1 := ⟨hT0, min_le_left _ _⟩
    obtain ⟨N, hN⟩ :=
        ((hzero T hTm).eventually
        (gt_mem_nhds (by positivity : 0 < ε ^ 2 / 16))).exists_forall_of_atTop
    refine ⟨N, fun k hk => ?_⟩
    have h1 := key _ ((Vs Ω).sub_mem (hp k) (hp N)) T hTm
    simp only [Prod.mk_sub_mk] at h1
    have h2 : Ψ T (v k - v N) ≤ 2 * Ψ T (v k - w) + 2 * Ψ T (v N - w) := by
      have := hsub T hTm (v k - w) (v N - w)
      rwa [sub_sub_sub_cancel_right] at this
    have h3 := hN k hk
    have h4 := hN N le_rfl
    have h5 : ‖p k - p N‖ ^ 2 ≤ 4 * C := by
      have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (p k) (p N)) 2
      nlinarith [hpn k, hpn N, sq_nonneg (‖p k‖ - ‖p N‖)]
    have h6 : T ^ 2 * (D * (4 * C) + 1) ≤ ε ^ 2 / 2 := by
      have h7 : T ^ 2 ≤ T := by nlinarith [hTm.2]
      have h8 : T ≤ ε ^ 2 / (2 * (D * (4 * C) + 1)) := min_le_right _ _
      have h9 : (ε ^ 2 / (2 * (D * (4 * C) + 1))) * (D * (4 * C) + 1) = ε ^ 2 / 2 := by field_simp
      calc _ ≤ (ε ^ 2 / (2 * (D * (4 * C) + 1))) * (D * (4 * C) + 1) := by gcongr; exact h7.trans h8
        _ = _ := h9
    have h10 : D * (T ^ 2 * ‖p k - p N‖ ^ 2) ≤ D * (T ^ 2 * (4 * C)) := by gcongr
    have h11 : ‖v k - v N‖ ^ 2 < ε ^ 2 := by
      have := sq_nonneg T
      nlinarith [sq_pos_of_pos hε]
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h11
  obtain ⟨w', hw'⟩ := cauchySeq_tendsto_of_complete hcau
  have : w' = w := by
    refine ext_inner_left ℝ fun g => ?_
    exact tendsto_nhds_unique ((tendsto_const_nhds (x := g)).inner hw') (hw g)
  exact this ▸ hw'

end

/-! ### One-sided mollification -/

section

open MeasureTheory Set Filter Metric
open scoped Topology NNReal RealInnerProductSpace ContDiff ENNReal Convolution Manifold
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.NeumannCylinder
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.PDE.WeakMollification

variable {n : ℕ} {Ω : Set (E n)}

/-- Differentiating a mollification whose kernel is supported in `Ω`. -/
private theorem partial_moll (hΩ : IsOpen Ω) {u g K : E n → ℝ} {i : Fin n}
    (hu : MemLp u 2 (volume.restrict Ω)) (hw : IsWeakPartialDerivOn Ω i u g) (hK : ContDiff ℝ ∞ K)
    (hc : HasCompactSupport K) {x : E n} (hs : tsupport (fun y => K (x - y)) ⊆ Ω) :
    partialDeriv i (Ω.indicator u ⋆[ContinuousLinearMap.lsmul ℝ ℝ] K) x =
      (Ω.indicator g ⋆[ContinuousLinearMap.lsmul ℝ ℝ] K) x := by
  have hloc : LocallyIntegrable (Ω.indicator u) volume :=
    ((memLp_indicator_iff_restrict hΩ.measurableSet.nullMeasurableSet).mpr hu).locallyIntegrable
        one_le_two
  have h1 : partialDeriv i (Ω.indicator u ⋆[ContinuousLinearMap.lsmul ℝ ℝ] K) x =
      (Ω.indicator u ⋆[ContinuousLinearMap.lsmul ℝ ℝ] partialDeriv i K) x := by
    rw [partialDeriv, (hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hloc
      (hK.of_le (by simp)) x).fderiv, convolution_precompR_apply _ hloc (hc.fderiv ℝ)
        (hK.continuous_fderiv (by simp))]
    rfl
  have hconv (f B : E n → ℝ) : (Ω.indicator f ⋆[ContinuousLinearMap.lsmul ℝ ℝ] B) x =
      ∫ y in Ω, f y * B (x - y) := by
    rw [convolution_lsmul, ← integral_indicator hΩ.measurableSet]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ Ω <;> simp [hy, smul_eq_mul]
  have h2 := hw (fun y => K (x - y)) ⟨hK.comp (contDiff_const.sub contDiff_id),
    hc.comp_homeomorph (Homeomorph.subLeft x), hs⟩
  have h3 : ∀ y, partialDeriv i (fun y => K (x - y)) y = - partialDeriv i K (x - y) := fun y => by
    have h4 : HasFDerivAt (fun y => K (x - y)) ((fderiv ℝ K (x - y)).comp (-ContinuousLinearMap.id ℝ
        (E n))) y :=
      ((hK.differentiable (by simp) (x - y)).hasFDerivAt).comp y ((hasFDerivAt_id y).const_sub x)
    rw [partialDeriv, h4.fderiv]
    simp [partialDeriv]
  simp only [h3, mul_neg, integral_neg, neg_inj] at h2
  rw [h1, hconv, hconv, h2]

private theorem Vs_patch (hΩ : IsOpen Ω) {u : E n → ℝ} {D : Fin n → E n → ℝ}
    (hu : MemLp u 2 (volume.restrict Ω)) (hD : ∀ i, MemLp (D i) 2 (volume.restrict Ω))
    (hw : ∀ i, IsWeakPartialDerivOn Ω i u (D i)) {χ : E n → ℝ} (hχ : χ ∈ Tst n) {b a : E n}
        {r δ : ℝ} (hδ : 0 < δ)
    (hs : tsupport χ ⊆ ball b r)
    (hcone : ∀ x ∈ closure Ω ∩ ball b r, ∀ w ∈ ball a δ, ∀ t ∈ Ioc (0 : ℝ) 1, x + t • w ∈ Ω)
    {U : HL Ω} {G : VL Ω} (hU : ⇑U =ᵐ[volume.restrict Ω] fun x => χ x * u x)
    (hG : ∀ i, (fun x => G x i) =ᵐ[volume.restrict Ω] fun x => partialDeriv i χ x * u x + χ x *
        D i x) :
    (U, G) ∈ Vs Ω := by
  obtain ⟨ψ, hψ, hψc, hψn, hψ1, hψs⟩ := unit_mass_in_ball a hδ
  obtain ⟨-, hseq⟩ := scale_sequence
  have hseq1 := scale_sequence.1
  let t : ℕ → ℝ := fun k => ((k : ℝ) + 2)⁻¹
  have ht : ∀ k, t k ∈ Ioc (0 : ℝ) 1 := fun k => ⟨(hseq1 k).1, (hseq1 k).2.trans (by norm_num)⟩
  let K : ℕ → E n → ℝ := fun k => inward_kernel ψ (t k)
  have hK := fun k => inward_kernel_properties hψ hψc hψn hψ1 (ht k).1
  have ind : ∀ {f : E n → ℝ}, MemLp f 2 (volume.restrict Ω) → MemLp (Ω.indicator f) 2 volume :=
      fun hf =>
    (memLp_indicator_iff_restrict hΩ.measurableSet.nullMeasurableSet).mpr hf
  have hT : ∀ {f : E n → ℝ}, MemLp f 2 (volume.restrict Ω) →
      Tendsto (fun k => eLpNorm ((Ω.indicator f ⋆[ContinuousLinearMap.lsmul ℝ ℝ] K k) - Ω.indicator
          f) 2 volume) atTop (𝓝 0) :=
    fun hf => (smooth_tendsto one_le_two (by norm_num) (ind hf) hψ hψc hψn hψ1 hψs).comp hseq
  let m : ℕ → E n → ℝ := fun k => Ω.indicator u ⋆[ContinuousLinearMap.lsmul ℝ ℝ] K k
  have hm : ∀ k, ContDiff ℝ ∞ (m k) := fun k =>
    (hK k).2.1.contDiff_convolution_right _ ((ind hu).locallyIntegrable one_le_two) (hK k).1
  let w : ℕ → Tst n := fun k => ⟨fun x => χ x * m k x, hχ.1.mul (hm k), hχ.2.mul_right⟩
  obtain ⟨B, hB⟩ := tst_bdd hχ
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  choose B' hB' using fun i => tst_bdd (partial_tst hχ i)
  have hgr : ∀ k i, ∀ x ∈ Ω, gr (w k).1 x i = partialDeriv i χ x * m k x +
      χ x * (Ω.indicator (D i) ⋆[ContinuousLinearMap.lsmul ℝ ℝ] K k) x := by
    intro k i x hx
    have h1 : partialDeriv i (w k).1 x = χ x * partialDeriv i (m k) x + m k x *
        partialDeriv i χ x := by
      have := ((hχ.1.differentiable (by simp) x).hasFDerivAt.mul ((hm k).differentiable (by
          simp) x).hasFDerivAt)
      rw [partialDeriv, show (w k).1 = χ * m k from rfl, this.fderiv]
      rfl
    rw [gr_apply, h1]
    by_cases hxb : x ∈ ball b r
    · rw [partial_moll hΩ hu (hw i) (hK k).1 (hK k).2.1 (inward_kernel_supported (ht k).1
        (fun w hw => hcone x ⟨subset_closure hx, hxb⟩ w hw _ (ht k)) hψs)]
      ring
    · rw [image_eq_zero_of_notMem_tsupport fun h => hxb (hs h)]
      ring
  refine Vs_closed.mem_of_tendsto (f := fun k => jet Ω (w k)) (b := atTop) ?_ (.of_forall fun k =>
      jet_mem _)
  refine Tendsto.prodMk_nhds ?_ ?_
  · rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal B) (hT hu)
        (.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
        fun k => ?_
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable _ |>.sub
        (Lp.aestronglyMeasurable _)) ?_ 2).trans
        (mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _)
    filter_upwards [jet_fst (Ω := Ω) (w k), hU, self_mem_ae_restrict hΩ.measurableSet]
        with x h3 h4 hx
    change ‖(jet Ω (w k)).1 x - U x‖ ≤ B * ‖m k x - Ω.indicator u x‖
    rw [h3, h4, indicator_of_mem hx]
    change ‖χ x * m k x - χ x * u x‖ ≤ _
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
  · rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    let e₀ : ℕ → E n → ℝ :=
        fun k => (Ω.indicator u ⋆[ContinuousLinearMap.lsmul ℝ ℝ] K k) - Ω.indicator u
    let e : Fin n → ℕ → E n → ℝ :=
        fun i k => (Ω.indicator (D i) ⋆[ContinuousLinearMap.lsmul ℝ ℝ] K k) - Ω.indicator (D i)
    have h2 : Tendsto (fun k => ∑ i, (ENNReal.ofReal (B' i) * eLpNorm (e₀ k) 2 volume +
        ENNReal.ofReal B * eLpNorm (e i k) 2 volume)) atTop (𝓝 0) := by
      have : Tendsto (fun k => ∑ i, (ENNReal.ofReal (B' i) * eLpNorm (e₀ k) 2 volume +
          ENNReal.ofReal B * eLpNorm (e i k) 2 volume)) atTop
          (𝓝 (∑ _i : Fin n, (ENNReal.ofReal (B' _i) * 0 + ENNReal.ofReal B * 0))) :=
        tendsto_finsetSum _ fun i _ =>
          (ENNReal.Tendsto.const_mul (hT hu) (.inr ENNReal.ofReal_ne_top)).add
          (ENNReal.Tendsto.const_mul (hT (hD i)) (.inr ENNReal.ofReal_ne_top))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
        fun k => ?_
    have me0 : AEStronglyMeasurable (e₀ k) (volume.restrict Ω) :=
      ((hm k).continuous.aestronglyMeasurable.sub (ind hu).aestronglyMeasurable).restrict
    have me : ∀ i, AEStronglyMeasurable (e i k) (volume.restrict Ω) := fun i =>
      ((((hK k).2.1.contDiff_convolution_right (n :=
          0) _ ((ind (hD i)).locallyIntegrable one_le_two)
        ((hK k).1.of_le (by simp))).continuous.aestronglyMeasurable).sub
            (ind (hD i)).aestronglyMeasurable).restrict
    have mc : ∀ i, AEStronglyMeasurable (fun x => partialDeriv i χ x * e₀ k x + χ x * e i k x)
        (volume.restrict Ω) := fun i =>
      ((partial_tst hχ i).1.continuous.aestronglyMeasurable.mul me0).add
          (hχ.1.continuous.aestronglyMeasurable.mul (me i))
    have h5 : eLpNorm (⇑(jet Ω (w k)).2 - ⇑G) 2 (volume.restrict Ω) ≤
        eLpNorm (fun x => ∑ i, ‖partialDeriv i χ x * e₀ k x + χ x * e i k x‖) 2
            (volume.restrict Ω) := by
      refine eLpNorm_mono_ae_real (Lp.aestronglyMeasurable _ |>.sub (Lp.aestronglyMeasurable _)) ?_
      filter_upwards [jet_snd (Ω := Ω) (w k), ae_all_iff.2 hG, self_mem_ae_restrict
          hΩ.measurableSet] with x h3 h4 hx
      have h6 : ∀ i, ((⇑(jet Ω (w k)).2 - ⇑G) x) i = partialDeriv i χ x * e₀ k x + χ x * e i k x :=
          fun i => by
        rw [Pi.sub_apply, PiLp.sub_apply, h3, hgr k i x hx, h4 i]
        simp only [e₀, e, Pi.sub_apply, indicator_of_mem hx, m]
        ring
      rw [EuclideanSpace.norm_eq]
      simp only [h6]
      refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _, ?_⟩
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
    refine h5.trans ?_
    have h7 := eLpNorm_sum_le (μ := volume.restrict Ω) (p := 2) (s := Finset.univ)
      (f := fun i x => ‖partialDeriv i χ x * e₀ k x + χ x * e i k x‖) one_le_two
    have h8 : (fun x => ∑ i, ‖partialDeriv i χ x * e₀ k x + χ x * e i k x‖) =
        ∑ i, fun x => ‖partialDeriv i χ x * e₀ k x + χ x * e i k x‖ := by ext x; simp
    rw [h8]
    refine h7.trans (Finset.sum_le_sum fun i _ => ?_)
    rw [eLpNorm_norm _ (mc i)]
    refine (eLpNorm_add_le (f := fun x => partialDeriv i χ x * e₀ k x)
      (g := fun x => χ x * e i k x) one_le_two).trans (add_le_add ?_ ?_)
    · refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        ((partial_tst hχ i).1.continuous.aestronglyMeasurable.mul me0) (.of_forall fun x => ?_)
            2).trans
        (mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _)
      rw [Pi.mul_apply, norm_mul]
      exact mul_le_mul_of_nonneg_right (hB' i x) (norm_nonneg _)
    · refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        (hχ.1.continuous.aestronglyMeasurable.mul (me i)) (.of_forall fun x => ?_) 2).trans
        (mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _)
      rw [Pi.mul_apply, norm_mul]
      exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)

end

/-! ### Density of test functions in `H¹(Ω)` -/

section

open MeasureTheory Set Filter Metric
open scoped Topology NNReal RealInnerProductSpace ContDiff ENNReal Convolution Manifold
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.NeumannCylinder
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)

variable {n : ℕ} {Ω : Set (E n)}

private theorem vec_memLp {X : Type*} [MeasurableSpace X] {ν : Measure X} {D : Fin n → X → ℝ}
    {p : ℝ≥0∞}
    (hD : ∀ i, MemLp (D i) p ν) : MemLp (fun x => (WithLp.toLp 2 fun i => D i x : E n)) p ν := by
  have h1 : (fun x => (WithLp.toLp 2 fun i => D i x : E n)) =
      fun x => ∑ i, D i x • (EuclideanSpace.single i (1 : ℝ) : E n) := by
    ext x : 1
    exact sum_single _
  rw [h1]
  exact memLp_finsetSum _ fun i _ =>
    (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ) : E n)).comp_memLp'
        (hD i)

private theorem mul_memLp {χ u : E n → ℝ} (hχ : χ ∈ Tst n) {p : ℝ≥0∞}
    (hu : MemLp u p (volume.restrict Ω)) :
    MemLp (fun x => χ x * u x) p (volume.restrict Ω) := by
  obtain ⟨B, hB⟩ := tst_bdd hχ
  refine hu.of_le_mul (c := B) (hχ.1.continuous.aestronglyMeasurable.mul hu.aestronglyMeasurable)
    (.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)

/-- **Density**: functions with weak partial derivatives in `L²(Ω)` belong to the closure of the
restrictions of test functions. -/
private theorem Vs_of_weak (hΩ : IsOpen Ω) (hC : ConeCover Ω) {u : E n → ℝ}
    {D : Fin n → E n → ℝ} (hu : MemLp u 2 (volume.restrict Ω)) (hD : ∀ i, MemLp (D i) 2
        (volume.restrict Ω))
    (hw : ∀ i, IsWeakPartialDerivOn Ω i u (D i)) : (hu.toLp u, (vec_memLp hD).toLp _) ∈ Vs Ω := by
  classical
  obtain ⟨s, r, a, δ, hc, h⟩ := hC
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E n) (isClosed_closure (s :=
      Ω))
    (fun b : s => ball (b : E n) (r b)) (fun _ => isOpen_ball) (fun x hx => by
      obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 (hc hx)
      exact mem_iUnion.2 ⟨⟨b, hb⟩, hxb⟩)
  have hT : ∀ b, ⇑(χ b) ∈ Tst n := fun b => ⟨(χ b).contMDiff.contDiff,
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (b : E n) (r b))
      ((subset_tsupport _).trans ((hχ b).trans ball_subset_closedBall))⟩
  have hsum : ∀ x ∈ Ω, ∑ b, χ b x = 1 := fun x hx => by
    have := χ.sum_eq_one (subset_closure hx)
    rwa [finsum_eq_sum_of_fintype] at this
  have hdsum : ∀ i, ∀ x ∈ Ω, ∑ b, partialDeriv i (χ b) x = 0 := fun i x hx => by
    have h1 : (fun y => ∑ b, χ b y) =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [hΩ.mem_nhds hx] with y hy using hsum y hy
    have h2 := h1.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_fun_sum fun b _ => ((hT b).1.differentiable (by simp) x)] at h2
    have h3 := congrArg (fun L : E n →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) h2
    simpa [partialDeriv] using h3
  have m1 : ∀ b, MemLp (fun x => χ b x * u x) 2 (volume.restrict Ω) := fun b =>
    mul_memLp (hT b) hu
  have m2 : ∀ b i, MemLp (fun x => partialDeriv i (χ b) x * u x + χ b x * D i x) 2
      (volume.restrict Ω) := fun b i =>
    (mul_memLp (partial_tst (hT b) i) hu).add (mul_memLp (hT b) (hD i))
  have key : ∀ b, ((m1 b).toLp _, (vec_memLp (m2 b)).toLp _) ∈ Vs Ω := fun b => by
    obtain ⟨-, hδ, hcone⟩ := h b b.2
    refine Vs_patch hΩ hu hD hw (hT b) hδ (hχ b) hcone (MemLp.coeFn_toLp _) fun i => ?_
    filter_upwards [MemLp.coeFn_toLp (vec_memLp (m2 b))] with x hx
    rw [hx]
  have hs := (Vs Ω).sum_mem (t := Finset.univ) fun b _ => key b
  convert hs using 1
  ext1
  · rw [Prod.fst_sum]
    refine Lp.ext ?_
    have e : ⇑(∑ b, (m1 b).toLp _ : HL Ω) =ᵐ[volume.restrict Ω] fun x => ∑ b, χ b x * u x := by
      refine (Lp.coeFn_finsetSum _ _).trans ?_
      filter_upwards [ae_all_iff.2 fun b => MemLp.coeFn_toLp (m1 b)] with x hx
      simp only [Finset.sum_apply, hx]
    filter_upwards [MemLp.coeFn_toLp hu, e, self_mem_ae_restrict hΩ.measurableSet] with x h1 h2 hx
    rw [h1, h2, ← Finset.sum_mul, hsum x hx, one_mul]
  · rw [Prod.snd_sum]
    refine Lp.ext ?_
    have e : ⇑(∑ b, (vec_memLp (m2 b)).toLp _ : VL Ω) =ᵐ[volume.restrict Ω]
        fun x => ∑ b, (WithLp.toLp 2 fun i => partialDeriv i (χ b) x * u x + χ b x * D i x : E n) :=
            by
      refine (Lp.coeFn_finsetSum _ _).trans ?_
      filter_upwards [ae_all_iff.2 fun b => MemLp.coeFn_toLp (vec_memLp (m2 b))] with x hx
      simp only [Finset.sum_apply, hx]
    filter_upwards [MemLp.coeFn_toLp (vec_memLp hD), e, self_mem_ae_restrict hΩ.measurableSet]
        with x h1 h2 hx
    rw [h1, h2]
    ext i
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hdsum i x hx, hsum x hx]
    ring

end

/-! ### The Neumann heat flow -/

section

open MeasureTheory Set Filter
open scoped Topology NNReal RealInnerProductSpace ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

section Scale

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem qmp_scale {c : ℝ} (hc : c ≠ 0) : QuasiMeasurePreserving (fun s : ℝ => c * s) volume
    volume := by
  refine ⟨(measurable_const_mul c).aemeasurable, ?_⟩
  rw [Real.map_volume_mul_left hc]
  exact Measure.smul_absolutelyContinuous

private theorem qmp_scale' {κ T : ℝ} (hκ : 0 < κ) : QuasiMeasurePreserving (fun s : ℝ => κ⁻¹ * s)
    (volume.restrict (Ioc 0 (κ * T))) (volume.restrict (Ioc 0 T)) := by
  refine (qmp_scale (inv_ne_zero hκ.ne')).restrict fun s hs => ⟨by have := hs.1; positivity, ?_⟩
  rw [inv_mul_le_iff₀ hκ]
  exact hs.2

omit [InnerProductSpace ℝ H] in
private theorem memLp_scale {κ T : ℝ} (hκ : 0 < κ) (hT : 0 ≤ T) {f : ℝ → H}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 T))) :
    MemLp (fun s => f (κ⁻¹ * s)) 2 (volume.restrict (Ioc 0 (κ * T))) := by
  have h1 : AEStronglyMeasurable (fun s => f (κ⁻¹ * s)) (volume.restrict (Ioc 0 (κ * T))) :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving (qmp_scale' hκ)
  rw [memLp_two_iff_integrable_sq_norm h1]
  have h2 := (intSq hT hf).comp_mul_left (c := κ⁻¹)
  rw [zero_div, div_inv_eq_mul, mul_comm T κ] at h2
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).1 h2

private theorem Traj.rescale {𝒢 : Submodule ℝ (H × H)} {κ T : ℝ} (hκ : 0 < κ) (hT : 0 ≤ T)
    {v v' z : ℝ → H}
    (h : Traj 𝒢 0 T v v' z) : Traj 𝒢 0 (κ * T) (fun s => v (κ⁻¹ * s)) (fun s => κ⁻¹ • v' (κ⁻¹ * s))
      (fun s => z (κ⁻¹ * s)) := by
  refine ⟨⟨?_, fun t ht => ?_⟩, (memLp_scale hκ hT h.du).const_smul _, memLp_scale hκ hT h.dz,
    (qmp_scale' hκ).ae h.graph⟩
  · have h2 := h.prim.int.comp_mul_left (c := κ⁻¹)
    rw [zero_div, div_inv_eq_mul, mul_comm T κ] at h2
    exact h2.smul _
  · have h1 : κ⁻¹ * t ∈ Icc 0 T :=
      ⟨by have := ht.1; positivity, by rw [inv_mul_le_iff₀ hκ]; exact ht.2⟩
    simp only [mul_zero]
    rw [intervalIntegral.integral_smul, intervalIntegral.smul_integral_comp_mul_left, mul_zero,
        h.prim.eq _ h1]

end Scale

variable {n : ℕ} {Ω : Set (E n)} [IsFiniteMeasure (volume.restrict Ω)]

/-- Solutions of the Neumann heat equation. -/
private theorem heat_exists (hΩ : IsOpen Ω) (hC : ConeCover Ω) {v₀ w₀ : HL Ω} (h₀ : (v₀, w₀) ∈
    Neu Ω)
    {T : ℝ}
    (hT : 0 ≤ T) : ∃ v v' z, Traj (Neu Ω) 0 T v v' z ∧ v 0 = v₀ ∧
      ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), v' t + z t = 0 := by
  have h𝒢 := Neu_SA hΩ
  obtain ⟨p, hp, -⟩ := h₀
  obtain ⟨M, hM⟩ := InitB_of_Vs h𝒢 hp
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM.1
  have hz : InitB h𝒢 M (0 : HL Ω) := ⟨by simpa using hM0, fun δ hδ => by simpa using hM0⟩
  have hP : Pot (Neu Ω) (fun _ : HL Ω => (0 : HL Ω)) (fun _ => 0) 0 :=
    ⟨le_rfl, ⟨0, LipschitzWith.const 0⟩, fun a b => by simp, rfl, fun a _ => by simp⟩
  have hU : UL fun (_ : ℝ) (_ : HL Ω × HL Ω × HL Ω) => (0 : HL Ω) :=
      ⟨0, fun _ => LipschitzWith.const 0⟩
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨μ, μ', zμ, φ, φ', zφ, σ, σ', zσ, hS, -, -, h3⟩ := exists_sys h𝒢 (Neu_Cpt hΩ hC) (α :=
      1) (β := 1) (χ := 0) (C₀ := 0)
    hT one_pos one_pos le_rfl hP hU hU (fun _ => stronglyMeasurable_const)
        (fun _ => stronglyMeasurable_const)
    (fun _ _ => by simp) (fun _ _ => by simp) hz hz hM
  refine ⟨σ, σ', zσ, hS.hσ, h3, ?_⟩
  filter_upwards [hS.e3] with t ht
  rw [ht, zero_smul, zero_add]

/-- The regularized sign function. -/
private noncomputable def sg (η r : ℝ) : ℝ := r / √(r ^ 2 + η ^ 2)

private theorem sg_deriv {η : ℝ} (hη : 0 < η) (r : ℝ) :
    HasDerivAt (sg η) (η ^ 2 / (√(r ^ 2 + η ^ 2) * (r ^ 2 + η ^ 2))) r := by
  have hp : 0 < r ^ 2 + η ^ 2 := by positivity
  have hs : 0 < √(r ^ 2 + η ^ 2) := Real.sqrt_pos.2 hp
  have h1 : HasDerivAt (fun r : ℝ => r ^ 2 + η ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).add_const (η ^ 2)
  have h2 := (hasDerivAt_id r).div (h1.sqrt hp.ne') hs.ne'
  refine h2.congr_deriv ?_
  have h3 : √(r ^ 2 + η ^ 2) ^ 2 = r ^ 2 + η ^ 2 := Real.sq_sqrt hp.le
  simp only [id]
  rw [h3]
  field_simp
  rw [h3]; ring

private theorem sg_mono {η : ℝ} (hη : 0 < η) : Monotone (sg η) :=
  monotone_of_deriv_nonneg (fun r => (sg_deriv hη r).differentiableAt) fun r => by
    rw [(sg_deriv hη r).deriv]; positivity

private theorem sg_lip {η : ℝ} (hη : 0 < η) : LipschitzWith (Real.toNNReal η⁻¹) (sg η) := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun r => (sg_deriv hη r).differentiableAt) fun r => ?_
  rw [(sg_deriv hη r).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (inv_pos.2 hη).le,
    Real.norm_of_nonneg (by positivity)]
  have h1 : η ≤ √(r ^ 2 + η ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg r])
  have h2 : η ^ 2 ≤ r ^ 2 + η ^ 2 := by linarith [sq_nonneg r]
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hη]
  calc η ^ 2 * η = η * η ^ 2 := by ring
    _ ≤ _ := mul_le_mul h1 h2 (by positivity) (by positivity)

private theorem prm_sg {η : ℝ} (hη : 0 < η) (r : ℝ) : prm (sg η) r = √(r ^ 2 + η ^ 2) - η := by
  have h1 : ∀ s ∈ uIcc 0 r, HasDerivAt (fun s : ℝ => √(s ^ 2 + η ^ 2)) (sg η s) s := fun s _ => by
    have hp : 0 < s ^ 2 + η ^ 2 := by positivity
    have h1 : HasDerivAt (fun r : ℝ => r ^ 2 + η ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s).add_const (η ^ 2)
    refine (h1.sqrt hp.ne').congr_deriv ?_
    rw [sg]; field_simp
  rw [prm, intervalIntegral.integral_eq_sub_of_hasDerivAt h1
      ((sg_lip hη).continuous.intervalIntegrable _ _)]
  simp [Real.sqrt_sq hη.le]

private theorem L1_int (u : HL Ω) : Integrable (fun x => |u x|) (volume.restrict Ω) :=
  ((Lp.memLp u).integrable one_le_two).abs

/-- **`L¹` contraction** of the Neumann heat flow. -/
private theorem heat_L1 (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {T : ℝ} (hT : 0 ≤ T)
    {v v' z : ℝ →
    HL Ω}
    (h : Traj (Neu Ω) 0 T v v' z) (e : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), v' t + z t = 0) {t : ℝ}
    (ht : t ∈ Icc 0 T) : ∫ x in Ω, |v t x| ≤ ∫ x in Ω, |v 0 x| := by
  set V := (volume.restrict Ω).real univ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set η := ε / (V + 1) with hη'
  have hV : 0 ≤ V := measureReal_nonneg
  have hη : 0 < η := by positivity
  have hP : Pot (Neu Ω) (nem (sg η)) (pot (sg η)) 0 := pot_Pot hΩ hb (sg_lip hη) le_rfl
    (by simpa using sg_mono hη)
  have h1 := (hP.prim hT h.prim).le_of_deriv_le (Prim.const T (0 : ℝ)) (by
    filter_upwards [e, h.graph] with s hs hG
    have h2 := hP.yG_graph le_rfl hG
    rw [eq_neg_of_add_eq_zero_left hs, inner_neg_right, real_inner_comm]
    linarith) ht
  have i1 : ∀ u : HL Ω, Integrable (fun x => √(u x ^ 2 + η ^ 2) - η) (volume.restrict Ω) :=
      fun u => by
    have := prm_int (Ω := Ω) (sg_lip hη) u
    simpa only [prm_sg hη] using this
  have h3 : ∀ u : HL Ω, (∫ x in Ω, |u x|) - η * V ≤ pot (sg η) u ∧ pot (sg η) u ≤ ∫ x in Ω, |u x| :=
      by
    intro u
    simp only [pot, prm_sg hη]
    constructor
    · have : (∫ x in Ω, |u x|) - η * V = ∫ x in Ω, (|u x| - η) := by
        rw [integral_sub (L1_int u) (integrable_const _)]
        simp [V, mul_comm]
      rw [this]
      refine integral_mono ((L1_int u).sub (integrable_const _)) (i1 u) fun x => ?_
      have : |u x| ≤ √(u x ^ 2 + η ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg η])
      simp only; linarith
    · refine integral_mono (i1 u) (L1_int u) fun x => ?_
      have : √(u x ^ 2 + η ^ 2) ≤ |u x| + η := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        rw [add_sq, sq_abs]
        linarith [mul_nonneg (mul_nonneg zero_le_two (abs_nonneg (u x))) hη.le]
      simp only; linarith
  have h4 := (h3 (v t)).1
  have h5 := (h3 (v 0)).2
  have h6 : η * V ≤ ε := by
    rw [hη', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  simp only [sub_self, sub_nonpos] at h1
  linarith

end

/-! ### Smoothing and duality for the Neumann heat flow -/

section

open MeasureTheory Set Filter
open scoped Topology NNReal RealInnerProductSpace ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

private theorem pow_aux {K s : ℝ} (hK : 0 < K) (hs : 0 < s) :
    s * (√(s / K) ^ 3)⁻¹ = K ^ (3 / 2 : ℝ) * s ^ (-(1 / 2) : ℝ) := by
  have h1 : √(s / K) ^ 3 = (s / K) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have h2 : s ^ (3 / 2 : ℝ) = s * s ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hs, Real.rpow_one]
  have h3 : 0 < s ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hs _
  have h4 : 0 < K ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hK _
  rw [h1, Real.div_rpow hs.le hK.le, h2, Real.rpow_neg hs.le]
  field_simp

private theorem int_rpow {r : ℝ} (hr : -1 < r) (t : ℝ) : ∫ s in (0 : ℝ)..t, s ^ r = t ^ (r + 1) /
    (r + 1) :=
    by
  rw [integral_rpow (.inl hr), Real.zero_rpow (by linarith), sub_zero]

variable {Ω : Set (E 3)} [IsFiniteMeasure (volume.restrict Ω)]

/-- **`L¹`–`L²` smoothing** of the Neumann heat flow. -/
private theorem heat_decay (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hC : ConeCover Ω) {T : ℝ}
    (hT : 0 ≤ T) :
    ∃ D, 0 ≤ D ∧ ∀ v v' z, Traj (Neu Ω) 0 T v v' z →
      (∀ᵐ t ∂(volume.restrict (Ioc 0 T)), v' t + z t = 0) → ∀ t ∈ Ioc 0 T,
        ‖v t‖ ≤ D * t ^ (-(3 / 4) : ℝ) * ∫ x in Ω, |v 0 x| := by
  obtain ⟨C, hC0, hN⟩ := nash hΩ hC
  set K := C + T + 1 with hK
  have hK0 : 0 < K := by positivity
  set A := 4 * (C * K ^ (3 / 2 : ℝ)) with hA
  have hKp : 0 < K ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hK0 _
  have hA0 : 0 ≤ A := by positivity
  refine ⟨√A, Real.sqrt_nonneg _, fun v v' z h e t ht => ?_⟩
  set m := ∫ x in Ω, |v 0 x| with hm
  have hm0 : 0 ≤ m := integral_nonneg fun _ => abs_nonneg _
  have hP := ((Prim.id T).smul h.prim hT).normSq hT
  have hi : IntervalIntegrable (fun s : ℝ => 2 * (C * K ^ (3 / 2 : ℝ)) * m ^ 2 * s ^ (-(1 / 2) : ℝ))
      volume 0 T :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
  have h1 := hP.le_of_deriv_le (Prim.ofIntegral hi 0) (by
    filter_upwards [e, h.graph, ae_restrict_mem measurableSet_Ioc] with s hs hG hsT
    have hs0 : 0 < s := hsT.1
    simp only [yG, zero_smul, sub_zero] at hG
    obtain ⟨p, hp, hpz⟩ := hG
    have hq := hpz _ hp
    simp only [real_inner_self_eq_norm_sq] at hq
    have hτ : √(s / K) ∈ Ioc (0 : ℝ) 1 := by
      refine ⟨Real.sqrt_pos.2 (by positivity), ?_⟩
      rw [Real.sqrt_le_one, div_le_one hK0]
      linarith [hsT.2]
    have h2 := hN _ hp _ hτ
    simp only at h2
    rw [Real.sq_sqrt (by positivity)] at h2
    have h3 : (∫ x in Ω, |v s x|) ^ 2 ≤ m ^ 2 :=
      pow_le_pow_left₀ (integral_nonneg fun _ => abs_nonneg _)
          (heat_L1 hΩ hb hT h e ⟨hs0.le, hsT.2⟩) 2
    have h4 : v' s = - z s := eq_neg_of_add_eq_zero_left hs
    simp only [one_smul]
    rw [h4, smul_neg, inner_add_right, inner_neg_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm (z s) (v s), ← hq]
    have h5 : 0 ≤ (√(s / K) ^ 3)⁻¹ := by have := hτ.1; positivity
    have h6 : s * ‖v s‖ ^ 2 ≤ s ^ 2 * ‖p‖ ^ 2 + C * K ^ (3 / 2 : ℝ) * m ^ 2 * s ^ (-(1 / 2) : ℝ) :=
        by
      calc s * ‖v s‖ ^ 2 ≤ s * (C * (s / K * ‖p‖ ^ 2 + (√(s / K) ^ 3)⁻¹ * m ^ 2)) := by
            refine mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left ?_ hC0)) hs0.le
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 h5)
        _ = (C / K) * (s ^ 2 * ‖p‖ ^ 2) + C * m ^ 2 * (s * (√(s / K) ^ 3)⁻¹) := by ring
        _ ≤ 1 * (s ^ 2 * ‖p‖ ^ 2) + C * m ^ 2 * (s * (√(s / K) ^ 3)⁻¹) := by
            refine add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity)) le_rfl
            rw [div_le_one hK0]; linarith
        _ = _ := by rw [pow_aux hK0 hs0]; ring
    linarith) ht'
  simp only [zero_smul, norm_zero, zero_add, intervalIntegral.integral_same, sub_zero] at h1
  rw [intervalIntegral.integral_const_mul, int_rpow (by norm_num), norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, zero_pow two_ne_zero,
    sub_zero] at h1
  have ht0 := ht.1
  have h7 : t ^ (-(1 / 2) + 1 : ℝ) = t ^ 2 * (t ^ (-(3 / 4) : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast (t ^ (-(3 / 4) : ℝ)), ← Real.rpow_mul ht0.le, ← Real.rpow_two,
        ← Real.rpow_add ht0]
    norm_num
  rw [h7] at h1
  have h8 : ‖v t‖ ^ 2 ≤ (√A * t ^ (-(3 / 4) : ℝ) * m) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hA0]
    have h9 : t ^ 2 * ‖v t‖ ^ 2 ≤ t ^ 2 * (A * (t ^ (-(3 / 4) : ℝ)) ^ 2 * m ^ 2) := by
      refine h1.trans (le_of_eq ?_)
      rw [hA]; norm_num; ring
    exact le_of_mul_le_mul_left h9 (by positivity)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by
      have := Real.rpow_pos_of_pos ht0 (-(3 / 4) : ℝ); positivity) two_ne_zero).1 h8

private theorem ae_reflect {T t : ℝ} (ht : t ≤ T) {P : ℝ → Prop}
    (h : ∀ᵐ s ∂(volume.restrict (Ioc 0 T)),
    P s) :
    ∀ᵐ s ∂(volume.restrict (Ioc 0 t)), P (t - s) := by
  rw [ae_restrict_iff' measurableSet_Ioc] at h ⊢
  have h1 := (Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving.ae h
  have h2 : ∀ᵐ s : ℝ, s ≠ t := by
    have := (measure_singleton t : (volume : Measure ℝ) {t} = 0)
    filter_upwards [compl_mem_ae_iff.2 this] with s hs using hs
  filter_upwards [h1, h2] with s hs hst hsT
  exact hs ⟨by linarith [lt_of_le_of_ne hsT.2 hst], by linarith [hsT.1]⟩

/-- Duality with the heat flow. -/
private theorem heat_dual (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hC : ConeCover Ω) {κ T : ℝ}
    (hκ : 0 < κ)
    (hT : 0 ≤ T) : ∃ D, 0 ≤ D ∧ ∀ (R : ℝ) (_ : 0 ≤ R) (u u' z r : ℝ → HL Ω)
        (_ : Traj (Neu Ω) 0 T u u' z)
      (_ : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), κ • u' t + z t = r t)
      (_ : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖r t‖ ≤ R) (t : ℝ) (_ : t ∈ Ioc 0 T) (v₀ w₀ : HL Ω)
      (_ : (v₀, w₀) ∈ Neu Ω), ∃ w : HL Ω, ∫ x in Ω, |w x| ≤ ∫ x in Ω, |v₀ x| ∧
        ‖w‖ ≤ D * (κ⁻¹ * t) ^ (-(3 / 4) : ℝ) * ∫ x in Ω, |v₀ x| ∧
        |⟪u t, v₀⟫ - ⟪u 0, w⟫| ≤ R * D * (4 * (κ⁻¹ * t) ^ (1 / 4 : ℝ)) * ∫ x in Ω, |v₀ x| := by
  have hκi : 0 < κ⁻¹ := inv_pos.2 hκ
  have hS : 0 ≤ κ⁻¹ * T := by positivity
  obtain ⟨D, hD, hdec⟩ := heat_decay hΩ hb hC hS
  refine ⟨D, hD, fun R hR u u' z r hu e hr t ht v₀ w₀ h₀ => ?_⟩
  obtain ⟨v, v', ζ, hv, hv0, hve⟩ := heat_exists hΩ hC h₀ hS
  have h𝒢 := Neu_SA hΩ
  have hκT : κ * (κ⁻¹ * T) = T := by rw [← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul]
  have hw := hv.rescale hκ hS
  have hwe := (qmp_scale' (T := κ⁻¹ * T) hκ).ae hve
  rw [hκT] at hw hwe
  have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
  have hsub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  set m := ∫ x in Ω, |v₀ x| with hm
  have hm0 : 0 ≤ m := integral_nonneg fun _ => abs_nonneg _
  have hin : ∀ s ∈ Ioc 0 T, κ⁻¹ * s ∈ Ioc 0 (κ⁻¹ * T) := fun s hs =>
    ⟨mul_pos hκi hs.1, mul_le_mul_of_nonneg_left hs.2 hκi.le⟩
  refine ⟨v (κ⁻¹ * t), ?_, ?_, ?_⟩
  · rw [hm, ← hv0]
    exact heat_L1 hΩ hb hS hv hve (Ioc_subset_Icc_self (hin t ht))
  · have := hdec v v' ζ hv hve _ (hin t ht)
    rwa [hv0] at this
  · have hh := (hu.prim.mono ht').innerP (hw.prim.reverse ht') ht.1.le
    have h0t : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht.1.le⟩
    have htt : t ∈ Icc 0 t := ⟨ht.1.le, le_rfl⟩
    have h1 := hh.sub_eq h0t htt
    simp only [sub_self, sub_zero, mul_zero, hv0] at h1
    rw [h1]
    have hbi : IntervalIntegrable (fun s => κ⁻¹ * R * D * m * (κ⁻¹ * (t - s)) ^ (-(3 / 4) : ℝ))
        volume 0 t := by
      have i1 : IntervalIntegrable (fun s : ℝ => s ^ (-(3 / 4) : ℝ)) volume 0 (κ⁻¹ * t) :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have i2 := i1.comp_mul_left (c := κ⁻¹)
      rw [zero_div, mul_div_cancel_left₀ _ hκi.ne'] at i2
      have i3 := (i2.comp_sub_left t).symm
      simp only [sub_self, sub_zero] at i3
      exact i3.const_mul _
    have h2 := intervalIntegral.norm_integral_le_of_norm_le ht.1.le (f := fun s =>
      ⟪u s, -(κ⁻¹ • v' (κ⁻¹ * (t - s)))⟫ + ⟪u' s, v (κ⁻¹ * (t - s))⟫) (by
      rw [← ae_restrict_iff' measurableSet_Ioc]
      have a1 := ae_restrict_of_ae_restrict_of_subset hsub e
      have a2 := ae_restrict_of_ae_restrict_of_subset hsub hu.graph
      have a3 := ae_restrict_of_ae_restrict_of_subset hsub hr
      have a4 := ae_reflect ht.2 hwe
      have a5 := ae_reflect ht.2 hw.graph
      have a6 : ∀ᵐ s ∂(volume.restrict (Ioc 0 t)), t - s ∈ Ioc 0 T :=
        ae_reflect ht.2 (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [a1, a2, a3, a4, a5, a6] with s b1 b2 b3 b4 b5 b6
      have c1 : v' (κ⁻¹ * (t - s)) = - ζ (κ⁻¹ * (t - s)) := eq_neg_of_add_eq_zero_left b4
      have c2 : u' s = κ⁻¹ • (r s - z s) := by
        rw [← b1, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hκ.ne', one_smul]
      have c3 := h𝒢.yG_symm b2 b5
      have c4 : ⟪u s, -(κ⁻¹ • v' (κ⁻¹ * (t - s)))⟫ + ⟪u' s, v (κ⁻¹ * (t - s))⟫ =
          κ⁻¹ * ⟪r s, v (κ⁻¹ * (t - s))⟫ := by
        rw [c1, c2, smul_neg, neg_neg, inner_smul_right, real_inner_smul_left, inner_sub_left, ← c3]
        ring
      rw [c4, norm_mul, Real.norm_of_nonneg hκi.le]
      have c5 := hdec v v' ζ hv hve _ (hin _ b6)
      rw [hv0] at c5
      calc κ⁻¹ * ‖⟪r s, v (κ⁻¹ * (t - s))⟫‖ ≤ κ⁻¹ *
              (R * (D * (κ⁻¹ * (t - s)) ^ (-(3 / 4) : ℝ) * m)) := by
            refine mul_le_mul_of_nonneg_left ?_ hκi.le
            exact (norm_inner_le_norm _ _).trans (mul_le_mul b3 c5 (norm_nonneg _) hR)
        _ = _ := by ring) hbi
    rw [Real.norm_eq_abs] at h2
    refine h2.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun s => (κ⁻¹ * s) ^ (-(3 / 4) : ℝ)) t, sub_self,
          sub_zero,
      intervalIntegral.integral_comp_mul_left (fun s => s ^ (-(3 / 4) : ℝ)) hκi.ne', mul_zero,
      int_rpow (by norm_num), inv_inv, smul_eq_mul]
    norm_num
    field_simp

end

/-! ### Sup bounds by duality -/

section

open MeasureTheory Set Filter
open scoped Topology NNReal RealInnerProductSpace ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

variable {n : ℕ} {Ω : Set (E n)} [IsFiniteMeasure (volume.restrict Ω)]

private theorem le_of_dual {u : HL Ω} {K : ℝ} (h : ∀ ψ : HL Ω, ⟪u, ψ⟫ ≤ K * ∫ x in Ω, |ψ x|) :
    ∀ᵐ x ∂(volume.restrict Ω), u x ≤ K := by
  let S : Set (E n) := {x | K < u x}
  have hS : MeasurableSet S :=
      measurableSet_lt measurable_const (Lp.stronglyMeasurable u).measurable
  have hSf : (volume.restrict Ω) S ≠ ⊤ := measure_ne_top _ _
  let ψ : HL Ω := indicatorConstLp 2 hS hSf (1 : ℝ)
  have hψ : ⇑ψ =ᵐ[volume.restrict Ω] S.indicator fun _ => 1 := indicatorConstLp_coeFn
  have h1 := h ψ
  have e1 : ⟪u, ψ⟫ = ∫ x in Ω, S.indicator (fun x => u x) x := by
    rw [inner_HL (ae_eq_refl _) hψ]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ S <;> simp [hx]
  have e2 : ∫ x in Ω, |ψ x| = ∫ x in Ω, S.indicator (fun _ => (1 : ℝ)) x := by
    refine integral_congr_ae ?_
    filter_upwards [hψ] with x hx
    rw [hx]
    by_cases hxS : x ∈ S <;> simp [hxS]
  have i1 : Integrable (S.indicator fun x => u x) (volume.restrict Ω) :=
    ((Lp.memLp u).integrable one_le_two).indicator hS
  have i2 : Integrable (S.indicator fun _ => (1 : ℝ)) (volume.restrict Ω) :=
      (integrable_const _).indicator hS
  rw [e1, e2, ← integral_const_mul] at h1
  have e3 : ∀ x, S.indicator (fun x => u x) x - K * S.indicator (fun _ => (1 : ℝ)) x =
      S.indicator (fun x => u x - K) x := fun x => by by_cases hx : x ∈ S <;> simp [hx]
  have h2 : ∫ x in Ω, S.indicator (fun x => u x - K) x ≤ 0 := by
    simp only [← e3]
    rw [integral_sub i1 (i2.const_mul K)]
    linarith
  have hn : ∀ x, 0 ≤ S.indicator (fun x => u x - K) x := fun x =>
    indicator_nonneg (fun y (hy : K < u y) => by linarith) x
  have h3 := (integral_eq_zero_iff_of_nonneg hn ((i1.sub (i2.const_mul K)).congr (.of_forall e3))).1
    (le_antisymm h2 (integral_nonneg hn))
  filter_upwards [h3] with x hx
  by_contra hcon
  have hxS : x ∈ S := not_le.1 hcon
  rw [indicator_of_mem hxS] at hx
  simp only [Pi.zero_apply] at hx
  linarith [show K < u x from hxS]

/-- An `L^∞` bound by testing against test functions supported in `Ω`. -/
private theorem abs_le_of_dual (hΩ : IsOpen Ω) {u : HL Ω} {K : ℝ}
    (h : ∀ v₀ w₀ : HL Ω, (v₀, w₀) ∈ Neu Ω → |⟪u, v₀⟫| ≤ K * ∫ x in Ω, |v₀ x|) :
    ∀ᵐ x ∂(volume.restrict Ω), |u x| ≤ K := by
  have h1 : ∀ ψ : HL Ω, |⟪u, ψ⟫| ≤ K * ∫ x in Ω, |ψ x| := fun ψ => by
    refine (Neu_SA hΩ).dense.induction (P := fun ψ => |⟪u, ψ⟫| ≤ K * ∫ x in Ω, |ψ x|) ?_ ?_ ψ
    · rintro v ⟨w, hw⟩
      exact h v w hw
    · exact isClosed_le (by fun_prop) (continuous_const.mul L1_cont)
  have h2 := le_of_dual fun ψ => (le_abs_self _).trans (h1 ψ)
  have h3 : ∀ᵐ x ∂(volume.restrict Ω), (-u : HL Ω) x ≤ K := le_of_dual fun ψ => by
    rw [inner_neg_left]
    exact (neg_le_abs _).trans (h1 ψ)
  filter_upwards [h2, h3, Lp.coeFn_neg u] with x a b c
  rw [c, Pi.neg_apply] at b
  exact abs_le.2 ⟨by linarith, a⟩

private theorem inner_le_L1 {u w : HL Ω} {M : ℝ} (h : ∀ᵐ x ∂(volume.restrict Ω), |u x| ≤ M) :
    |⟪u, w⟫| ≤ M * ∫ x in Ω, |w x| := by
  rw [inner_HL (ae_eq_refl _) (ae_eq_refl _), ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans ?_
  refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    ((((Lp.memLp w).integrable one_le_two).abs).const_mul M) ?_
  filter_upwards [h] with x hx
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

end

/-! ### Time slices of functions on a product -/

section

open MeasureTheory Set Filter
open scoped Topology NNReal RealInnerProductSpace ENNReal

variable {X : Type*} [MeasurableSpace X] {m : Measure X} {ν : Measure ℝ}

open Classical in
/-- The time slice of a function on `X × ℝ`. -/
private noncomputable def slc (m : Measure X) (f : X × ℝ → ℝ) (t : ℝ) : Lp ℝ 2 m :=
  if h : MemLp (fun x => f (x, t)) 2 m then h.toLp _ else 0

private theorem slc_ae [SFinite m] [SFinite ν] {f : X × ℝ → ℝ} (hf : MemLp f 2 (m.prod ν)) :
    ∀ᵐ t ∂ν, ⇑(slc m f t) =ᵐ[m] fun x => f (x, t) := by
  have h1 : Integrable (fun z => ‖f z‖ ^ 2) (m.prod ν) := hf.integrable_norm_pow two_ne_zero
  have h2 : ∀ᵐ t ∂ν, AEStronglyMeasurable (fun x => f (x, t)) m := by
    have := hf.aestronglyMeasurable.prod_swap.prodMk_left
    filter_upwards [this] with t ht using ht
  filter_upwards [h1.prod_left_ae, h2] with t h3 h4
  have h5 : MemLp (fun x => f (x, t)) 2 m := (memLp_two_iff_integrable_sq_norm h4).2 h3
  rw [slc, dite_eq_left_of_eq_true (eq_true h5)]
  exact MemLp.coeFn_toLp _

private theorem slc_norm [SFinite m] [SFinite ν] {f : X × ℝ → ℝ} (hf : MemLp f 2 (m.prod ν)) :
    ∀ᵐ t ∂ν, ‖slc m f t‖ ^ 2 = ∫ x, ‖f (x, t)‖ ^ 2 ∂m := by
  filter_upwards [slc_ae hf] with t ht
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ht] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

private theorem slc_memLp [SFinite m] [SFinite ν] [SecondCountableTopology (Lp ℝ 2 m)] {f : X × ℝ →
    ℝ}
    (hf : MemLp f 2 (m.prod ν)) : MemLp (slc m f) 2 ν := by
  have hm : AEStronglyMeasurable (slc m f) ν := by
    obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℝ (Lp ℝ 2 m)
    have hc : Countable w := by
      have h1 : (w : Set (Lp ℝ 2 m)).PairwiseDisjoint fun x => Metric.ball x (1 / 2) := by
        intro x hx y hy hxy
        refine Metric.ball_disjoint_ball ?_
        have h2 := b.orthonormal
        rw [hb] at h2
        have h3 : ⟪x, y⟫ = 0 := h2.2 (i := ⟨x, hx⟩) (j := ⟨y, hy⟩) (by simpa using hxy)
        have h4 : ‖x‖ = 1 := h2.1 ⟨x, hx⟩
        have h5 : ‖y‖ = 1 := h2.1 ⟨y, hy⟩
        have h6 : ‖x - y‖ ^ 2 = 2 := by rw [norm_sub_sq_real, h3, h4, h5]; norm_num
        rw [dist_eq_norm]
        nlinarith [norm_nonneg (x - y)]
      exact (h1.countable_of_isOpen (fun _ _ => Metric.isOpen_ball)
        fun x _ => ⟨x, Metric.mem_ball_self (by norm_num)⟩).to_subtype
    refine aestronglyMeasurable_of_tendsto_ae (u := (atTop : Filter (Finset w)))
      (f := fun s t => ∑ i ∈ s, ⟪(b i : Lp ℝ 2 m), slc m f t⟫ • b i) (fun s => ?_)
          (.of_forall fun t => ?_)
    · refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
      refine AEStronglyMeasurable.smul_const ?_ _
      have h2 : AEStronglyMeasurable (fun z : X × ℝ => (b i : Lp ℝ 2 m) z.1 * f z) (m.prod ν) :=
        ((Lp.memLp (b i)).aestronglyMeasurable.comp_fst).mul hf.aestronglyMeasurable
      have h3 : AEStronglyMeasurable (fun t => ∫ x, (b i : Lp ℝ 2 m) x * f (x, t) ∂m) ν :=
        h2.prod_swap.integral_prod_right'
      refine h3.congr ?_
      filter_upwards [slc_ae hf] with t ht
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [ht] with x hx
      rw [hx]; simp [mul_comm]
    · have := b.hasSum_repr (slc m f t)
      simp only [b.repr_apply_apply] at this
      exact this
  rw [memLp_two_iff_integrable_sq_norm hm]
  have h1 : Integrable (fun z => ‖f z‖ ^ 2) (m.prod ν) := hf.integrable_norm_pow two_ne_zero
  refine h1.integral_prod_right.congr ?_
  filter_upwards [slc_norm hf] with t ht using ht.symm

private theorem slc_int [SFinite m] [SFinite ν] {f : X × ℝ → ℝ} (hf : MemLp f 2 (m.prod ν)) :
    ∫ t, ‖slc m f t‖ ^ 2 ∂ν = ∫ z, ‖f z‖ ^ 2 ∂(m.prod ν) := by
  rw [integral_prod_symm _ (hf.integrable_norm_pow two_ne_zero)]
  exact integral_congr_ae (slc_norm hf)

private theorem slc_sub [SFinite m] [SFinite ν] {f g : X × ℝ → ℝ} (hf : MemLp f 2 (m.prod ν))
    (hg : MemLp g 2 (m.prod ν)) : ∀ᵐ t ∂ν, slc m (f - g) t = slc m f t - slc m g t := by
  filter_upwards [slc_ae hf, slc_ae hg, slc_ae (hf.sub hg)] with t h1 h2 h3
  refine Lp.ext ?_
  filter_upwards [h1, h2, h3, Lp.coeFn_sub (slc m f t) (slc m g t)] with x a b c d
  rw [c, d, Pi.sub_apply, Pi.sub_apply, a, b]

private theorem slc_add [SFinite m] [SFinite ν] {f g : X × ℝ → ℝ} (hf : MemLp f 2 (m.prod ν))
    (hg : MemLp g 2 (m.prod ν)) : ∀ᵐ t ∂ν, slc m (f + g) t = slc m f t + slc m g t := by
  filter_upwards [slc_ae hf, slc_ae hg, slc_ae (hf.add hg)] with t h1 h2 h3
  refine Lp.ext ?_
  filter_upwards [h1, h2, h3, Lp.coeFn_add (slc m f t) (slc m g t)] with x a b c d
  rw [c, d, Pi.add_apply, Pi.add_apply, a, b]

/-- Every square-integrable curve in `L²(X)` is the family of slices of a function on `X × ℝ`. -/
private theorem exists_glue [SFinite m] [SFinite ν] [SecondCountableTopology (Lp ℝ 2 m)] {F : ℝ →
    Lp ℝ 2 m}
    (hF : MemLp F 2 ν) : ∃ f : X × ℝ → ℝ, MemLp f 2 (m.prod ν) ∧ ∀ᵐ t ∂ν, slc m f t = F t := by
  have htwo : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  let P : (ℝ → Lp ℝ 2 m) → Prop := fun F => ∃ f : X × ℝ → ℝ, MemLp f 2 (m.prod ν) ∧ ∀ᵐ t ∂ν,
      slc m f t = F t
  refine MemLp.induction htwo P ?_ ?_ ?_ ?_ hF
  · intro c s hs hμs
    let f : X × ℝ → ℝ := fun z => (Prod.snd ⁻¹' s).indicator (fun z => c z.1) z
    have h1 : f = fun z => c z.1 * s.indicator (fun _ => (1 : ℝ)) z.2 := by
      ext z
      by_cases hz : z.2 ∈ s <;> simp [f, hz]
    have hf : MemLp f 2 (m.prod ν) := by
      have ha : AEStronglyMeasurable f (m.prod ν) := by
        rw [h1]
        exact (Lp.memLp c).aestronglyMeasurable.comp_fst.mul
          ((measurable_const.indicator hs).comp measurable_snd).aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq ha]
      have h2 : Integrable (fun z : X × ℝ => (c z.1) ^ 2 * s.indicator (fun _ => (1 : ℝ)) z.2)
          (m.prod ν) :=
        (Lp.memLp c).integrable_sq.mul_prod ((integrable_indicator_iff hs).2 (by simp [hμs]))
      refine h2.congr (.of_forall fun z => ?_)
      simp only [h1]
      by_cases hz : z.2 ∈ s <;> simp [hz]
    refine ⟨f, hf, ?_⟩
    filter_upwards [slc_ae hf] with t ht
    refine Lp.ext (ht.trans ?_)
    by_cases hts : t ∈ s
    · simp [f, hts]
    · rw [indicator_of_notMem hts]
      filter_upwards [Lp.coeFn_zero ℝ 2 m] with x hx
      rw [hx]
      exact indicator_of_notMem (show (x, t) ∉ Prod.snd ⁻¹' s from hts) _
  · rintro F G - hF hG ⟨f, hf, hfF⟩ ⟨g, hg, hgG⟩
    refine ⟨f + g, hf.add hg, ?_⟩
    filter_upwards [hfF, hgG, slc_add hf hg] with t h1 h2 h3
    rw [h3, h1, h2]; rfl
  · refine IsSeqClosed.isClosed fun G G₀ hG hl => ?_
    choose g hg hgG using hG
    -- the glued functions form a Cauchy sequence
    have hd : ∀ i j, ‖(hg i).toLp (g i) - (hg j).toLp (g j)‖ = ‖G i - G j‖ := by
      intro i j
      have e1 : ‖(hg i).toLp (g i) - (hg j).toLp (g j)‖ ^ 2 = ∫ z,
          ‖(g i - g j) z‖ ^ 2 ∂(m.prod ν) := by
        rw [← MemLp.toLp_sub, ← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp ((hg i).sub (hg j))] with z hz
        rw [hz, real_inner_self_eq_norm_sq]
      have e2 : ‖G i - G j‖ ^ 2 = ∫ t, ‖slc m (g i - g j) t‖ ^ 2 ∂ν := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (G i) (G j), hgG i, hgG j, slc_sub (hg i) (hg j)]
            with t h1 h2 h3 h4
        rw [h1, Pi.sub_apply, real_inner_self_eq_norm_sq, h4, h2, h3]
      rw [slc_int ((hg i).sub (hg j)), ← e1] at e2
      exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 e2).symm
    have hcau : CauchySeq fun i => (hg i).toLp (g i) := by
      have h1 := hl.cauchySeq
      rw [Metric.cauchySeq_iff] at h1 ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := h1 ε hε
      refine ⟨N, fun i hi j hj => ?_⟩
      have := hN i hi j hj
      rw [dist_eq_norm] at this ⊢
      rwa [hd]
    obtain ⟨g₀, hg₀⟩ := cauchySeq_tendsto_of_complete hcau
    refine ⟨g₀, Lp.memLp g₀, ?_⟩
    have h2 : ∀ i, ∫ t, ‖slc m g₀ t - G₀ t‖ ^ 2 ∂ν ≤ 2 * ‖g₀ - (hg i).toLp (g i)‖ ^ 2 + 2 *
        ‖G i - G₀‖ ^ 2 := by
      intro i
      have e1 : ‖g₀ - (hg i).toLp (g i)‖ ^ 2 = ∫ t, ‖slc m (g₀ - g i) t‖ ^ 2 ∂ν := by
        rw [slc_int ((Lp.memLp g₀).sub (hg i)), ← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub g₀ ((hg i).toLp (g i)), MemLp.coeFn_toLp (hg i)] with z h1 h2
        rw [h1, real_inner_self_eq_norm_sq, Pi.sub_apply, Pi.sub_apply, h2]
      have e2 : ‖G i - G₀‖ ^ 2 = ∫ t, ‖G i t - G₀ t‖ ^ 2 ∂ν := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (G i) G₀] with t h1
        rw [h1, Pi.sub_apply, real_inner_self_eq_norm_sq]
      have i1 : Integrable (fun t => ‖slc m (g₀ - g i) t‖ ^ 2) ν :=
        (slc_memLp ((Lp.memLp g₀).sub (hg i))).integrable_norm_pow two_ne_zero
      have i2 : Integrable (fun t => ‖G i t - G₀ t‖ ^ 2) ν :=
        ((Lp.memLp (G i)).sub (Lp.memLp G₀)).integrable_norm_pow two_ne_zero
      rw [e1, e2, ← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul 2)
          (i2.const_mul 2)]
      refine integral_mono_ae (((slc_memLp (Lp.memLp g₀)).sub (Lp.memLp G₀)).integrable_norm_pow
          two_ne_zero)
        ((i1.const_mul 2).add (i2.const_mul 2)) ?_
      filter_upwards [slc_sub (Lp.memLp g₀) (hg i), hgG i] with t h1 h3
      have h4 : slc m g₀ t - G₀ t = slc m (g₀ - g i) t + (G i t - G₀ t) := by
        rw [h1, h3]; abel
      rw [h4]
      have h5 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (slc m (g₀ - g i) t) (G i t - G₀ t))
          2
      nlinarith [sq_nonneg (‖slc m (g₀ - g i) t‖ - ‖G i t - G₀ t‖)]
    have h3 : Tendsto (fun i => 2 * ‖g₀ - (hg i).toLp (g i)‖ ^ 2 + 2 * ‖G i - G₀‖ ^ 2) atTop
        (𝓝 0) := by
      have a1 := (tendsto_const_nhds (x := g₀)).sub hg₀ |>.norm.pow 2 |>.const_mul 2
      have a2 := (hl.sub_const G₀).norm.pow 2 |>.const_mul 2
      simpa using a1.add a2
    have h4 : ∫ t, ‖slc m g₀ t - G₀ t‖ ^ 2 ∂ν = 0 :=
      le_antisymm (ge_of_tendsto' h3 h2) (integral_nonneg fun t => by positivity)
    have i3 : Integrable (fun t => ‖slc m g₀ t - G₀ t‖ ^ 2) ν :=
      ((slc_memLp (Lp.memLp g₀)).sub (Lp.memLp G₀)).integrable_norm_pow two_ne_zero
    rw [integral_eq_zero_iff_of_nonneg (fun t => by positivity) i3] at h4
    filter_upwards [h4] with t ht
    have : ‖slc m g₀ t - G₀ t‖ = 0 := by simpa using ht
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  · rintro F G hFG - ⟨f, hf, h⟩
    refine ⟨f, hf, ?_⟩
    filter_upwards [h, hFG] with t h1 h2
    rw [h1, h2]

end

/-! ### Charts of smooth bounded domains -/

section

open MeasureTheory Set Filter Metric
open scoped Topology NNReal RealInnerProductSpace ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.NeumannCylinder

/-- The half-space `{y | yᵢ < 0}`. -/
private def Hs (i : Fin 3) : Set (E 3) := {y | y i < 0}

private theorem Hs_open (i : Fin 3) : IsOpen (Hs i) := isOpen_lt (by fun_prop) continuous_const

/-- A smooth chart that maps `Ω` to a half-space. -/
private structure Cht (Ω : Set (E 3)) (x₀ : E 3) (i : Fin 3) (e : OpenPartialHomeomorph (E 3)
    (E 3)) : Prop
    where
  mem : x₀ ∈ e.source
  smooth : ContDiffOn ℝ ∞ e e.source
  smooth_symm : ContDiffOn ℝ ∞ e.symm e.target
  half : ∀ x ∈ e.source, x ∈ Ω ↔ e x ∈ Hs i

private theorem exists_chart {Ω : Set (E 3)} (h : IsSmoothBoundedDomain Ω) {x₀ : E 3} (hx₀ : x₀ ∈
    closure Ω) :
    ∃ i e, Cht Ω x₀ i e := by
  obtain ⟨ρ, hρ, hΩ, h0⟩ := h.exists_definingFunction
  have hcl : ρ x₀ ≤ 0 := by
    have : closure Ω ⊆ {x | ρ x ≤ 0} := by
      refine closure_minimal ?_ (isClosed_le hρ.continuous continuous_const)
      rw [hΩ]
      exact fun x hx => (show ρ x < 0 from hx).le
    exact this hx₀
  rcases hcl.lt_or_eq with hlt | heq
  · -- interior point: a translated ball
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (isOpen_lt hρ.continuous continuous_const) x₀ hlt
    let c : E 3 := -(x₀ + r • EuclideanSpace.single 0 (1 : ℝ))
    let e : OpenPartialHomeomorph (E 3) (E 3) :=
      (Homeomorph.addRight c).toOpenPartialHomeomorph.restrOpen (ball x₀ r) isOpen_ball
    have hsrc : e.source = ball x₀ r := by simp [e]
    have he : ∀ x, e x = x + c := fun x => rfl
    have hes : ∀ x, e.symm x = x + -c := fun x => rfl
    refine ⟨0, e, ⟨by rw [hsrc]; exact mem_ball_self hr, ?_, ?_, fun x hx => ?_⟩⟩
    · exact (contDiff_id.add contDiff_const).contDiffOn.congr fun x _ => he x
    · exact (contDiff_id.add contDiff_const).contDiffOn.congr fun x _ => hes x
    · rw [hsrc] at hx
      have h1 : x ∈ Ω := by rw [hΩ]; exact hb hx
      refine iff_of_true h1 ?_
      have h2 : |(x - x₀) 0| < r := by
        refine lt_of_le_of_lt ?_ (mem_ball_iff_norm.1 hx)
        exact PiLp.norm_apply_le (x - x₀) 0
      simp only [Hs, mem_ofPred_eq, he, c]
      simp only [neg_add_rev, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.single_apply,
        smul_eq_mul, ite_true, mul_one]
      rw [PiLp.sub_apply] at h2
      linarith [(abs_lt.1 h2).2]
  · -- boundary point: replace a coordinate by the defining function
    have hN := h0 x₀ heq
    obtain ⟨i, hi⟩ : ∃ i, partialDeriv i ρ x₀ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      refine hN ?_
      ext w
      rw [← inner_gr]
      have : gr ρ x₀ = 0 := by ext i; exact hcon i
      rw [this, inner_zero_left]; rfl
    set b : E 3 := EuclideanSpace.single i (1 : ℝ) with hb
    have hbi : b i = 1 := by simp [b]
    let Ψ : E 3 → E 3 := fun x => x + (ρ x - x i) • b
    have hΨ : ContDiff ℝ ∞ Ψ := by
      refine contDiff_id.add (ContDiff.smul (hρ.sub ?_) contDiff_const)
      exact (contDiff_euclidean.1 contDiff_id) i
    have hΨi : ∀ x, Ψ x i = ρ x := fun x => by simp [Ψ, b]
    let π : E 3 →L[ℝ] ℝ := EuclideanSpace.proj i
    let L : E 3 → E 3 →L[ℝ] E 3 := fun x =>
      ContinuousLinearMap.id ℝ (E 3) + (fderiv ℝ ρ x - π).smulRight b
    have hL : ∀ x, HasFDerivAt Ψ (L x) x := fun x => by
      have h1 : HasFDerivAt (fun x : E 3 => ρ x - x i) (fderiv ℝ ρ x - π) x :=
        (hρ.differentiable (by simp) x).hasFDerivAt.sub π.hasFDerivAt
      exact (hasFDerivAt_id x).add (h1.smul_const b)
    have hinv : ∀ x, partialDeriv i ρ x ≠ 0 → ∃ M : E 3 ≃L[ℝ] E 3, (M : E 3 →L[ℝ] E 3) = L x := by
      intro x hx
      let d := partialDeriv i ρ x
      have hd : fderiv ℝ ρ x b = d := rfl
      have hπ : π b = 1 := hbi
      let N : E 3 →L[ℝ] E 3 := ContinuousLinearMap.id ℝ (E 3) + (d⁻¹ • (π - fderiv ℝ ρ x)).smulRight
          b
      refine ⟨ContinuousLinearEquiv.equivOfInverse (L x) N (fun v => ?_) (fun v => ?_), ?_⟩
      · simp only [L, N, add_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.smulRight_apply, sub_apply, smul_apply,
          map_add, map_smul, hd, hπ, smul_eq_mul]
        have h1 : d ≠ 0 := hx
        have h2 : d⁻¹ * (π v - fderiv ℝ ρ x v) + (fderiv ℝ ρ x v - π v) * (1 + d⁻¹ * (1 - d)) = 0 :=
            by
          field_simp; ring
        calc _ = v + (d⁻¹ * (π v - fderiv ℝ ρ x v) + (fderiv ℝ ρ x v - π v) * (1 + d⁻¹ * (1 - d))) •
                b := by
              module
          _ = v := by rw [h2, zero_smul, add_zero]
      · simp only [L, N, add_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.smulRight_apply, sub_apply, smul_apply,
          map_add, map_smul, hd, hπ, smul_eq_mul]
        have h1 : d ≠ 0 := hx
        have h2 : (fderiv ℝ ρ x v - π v) + d⁻¹ * (π v - fderiv ℝ ρ x v) * (1 + (d - 1)) = 0 := by
          field_simp; ring
        calc _ = v + ((fderiv ℝ ρ x v - π v) + d⁻¹ * (π v - fderiv ℝ ρ x v) * (1 + (d - 1))) • b :=
                by
              module
          _ = v := by rw [h2, zero_smul, add_zero]
      · rfl
    obtain ⟨M₀, hM₀⟩ := hinv x₀ hi
    have hd0 : HasFDerivAt Ψ (M₀ : E 3 →L[ℝ] E 3) x₀ := hM₀ ▸ hL x₀
    let e₀ := hΨ.contDiffAt.toOpenPartialHomeomorph Ψ hd0 (by simp)
    have he₀ : (e₀ : E 3 → E 3) = Ψ := ContDiffAt.toOpenPartialHomeomorph_coe hΨ.contDiffAt hd0 (by
        simp)
    have hopen : IsOpen {x | partialDeriv i ρ x ≠ 0} := by
      have : Continuous (partialDeriv i ρ) :=
          (hρ.continuous_fderiv (by simp)).clm_apply continuous_const
      exact isOpen_ne_fun this continuous_const
    let e := e₀.restrOpen {x | partialDeriv i ρ x ≠ 0} hopen
    have hsrc : e.source = e₀.source ∩ {x | partialDeriv i ρ x ≠ 0} := rfl
    have he : (e : E 3 → E 3) = Ψ := he₀
    refine ⟨i, e, ⟨⟨ContDiffAt.mem_toOpenPartialHomeomorph_source hΨ.contDiffAt hd0 (by simp), hi⟩,
        ?_, ?_, fun x _ => ?_⟩⟩
    · rw [he]; exact hΨ.contDiffOn
    · intro y hy
      have hx := e.map_target hy
      obtain ⟨M, hM⟩ := hinv (e.symm y) hx.2
      refine (e.contDiffAt_symm hy (f₀' := M) ?_ ?_).contDiffWithinAt
      · rw [he, hM]; exact hL _
      · rw [he]; exact hΨ.contDiffAt
    · rw [he, hΩ]
      change ρ x < 0 ↔ Ψ x i < 0
      rw [hΨi]

end

/-! ### Transport by a chart -/

section

open MeasureTheory Set Filter Metric
open scoped Topology NNReal RealInnerProductSpace ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

variable {Ω : Set (E 3)} {x₀ : E 3} {i : Fin 3} {e : OpenPartialHomeomorph (E 3) (E 3)}

namespace Cht

variable (h : Cht Ω x₀ i e)
include h

private theorem d_symm {y : E 3} (hy : y ∈ e.target) : HasFDerivAt e.symm (fderiv ℝ e.symm y) y :=
  ((h.smooth_symm.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt

private theorem d_e {x : E 3} (hx : x ∈ e.source) : HasFDerivAt e (fderiv ℝ e x) x :=
  ((h.smooth.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt

/-- The derivative of the chart along the inverse chart inverts the derivative of the inverse. -/
private theorem inv₁ {y : E 3} (hy : y ∈ e.target) :
    (fderiv ℝ e (e.symm y)).comp (fderiv ℝ e.symm y) = ContinuousLinearMap.id ℝ (E 3) := by
  have h1 := (h.d_e (e.map_target hy)).comp y (h.d_symm hy)
  have h2 : (e ∘ e.symm) =ᶠ[𝓝 y] fun y => y := by
    filter_upwards [e.open_target.mem_nhds hy] with w hw using e.right_inv hw
  exact h1.unique ((hasFDerivAt_id y).congr_of_eventuallyEq h2)

private theorem inv₂ {y : E 3} (hy : y ∈ e.target) :
    (fderiv ℝ e.symm y).comp (fderiv ℝ e (e.symm y)) = ContinuousLinearMap.id ℝ (E 3) := by
  have hx := e.map_target hy
  have h0 := h.d_symm (e.map_source hx)
  have h1 := h0.comp (e.symm y) (h.d_e hx)
  rw [e.right_inv hy] at h1
  have h2 : (e.symm ∘ e) =ᶠ[𝓝 (e.symm y)] fun y => y := by
    filter_upwards [e.open_source.mem_nhds hx] with w hw using e.left_inv hw
  exact h1.unique ((hasFDerivAt_id _).congr_of_eventuallyEq h2)

private theorem symm_mem {y : E 3} (hy : y ∈ e.target) : e.symm y ∈ Ω ↔ y ∈ Hs i := by
  rw [h.half _ (e.map_target hy), e.right_inv hy]

/-- The inverse chart does not increase measure by more than a constant on compact sets. -/
private theorem push {K : Set (E 3)} (hK : IsCompact K) (hKT : K ⊆ e.target)
    (hΩ : MeasurableSet Ω) :
    ∃ C : ℝ≥0, (volume.restrict (Hs i ∩ K)).map e.symm ≤ C • volume.restrict Ω := by
  have hK' : IsCompact (e.symm '' K) := hK.image_of_continuousOn (e.continuousOn_symm.mono hKT)
  have hKS : e.symm '' K ⊆ e.source := by
    rintro _ ⟨y, hy, rfl⟩; exact e.map_target (hKT hy)
  have hdc : ContinuousOn (fun x => |(fderiv ℝ e x).det|) (e.symm '' K) :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn
      ((h.smooth.continuousOn_fderiv_of_isOpen e.open_source (by simp)).mono hKS)).abs
  obtain ⟨C, hC⟩ := hK'.exists_bound_of_continuousOn hdc
  refine ⟨C.toNNReal, Measure.le_iff.2 fun A hA => ?_⟩
  have hm : MeasurableSet (Hs i ∩ K) := (Hs_open i).measurableSet.inter hK.measurableSet
  have hae : AEMeasurable e.symm (volume.restrict (Hs i ∩ K)) :=
    ((e.continuousOn_symm.mono (inter_subset_right.trans hKT)).aestronglyMeasurable hm).aemeasurable
  rw [Measure.map_apply_of_aemeasurable hae hA, Measure.restrict_apply' hm]
  have hsub : e.symm ⁻¹' A ∩ (Hs i ∩ K) ⊆ e '' (A ∩ Ω ∩ e.symm '' K) := by
    rintro y ⟨h1, h2, h3⟩
    exact ⟨e.symm y, ⟨⟨h1, (h.symm_mem (hKT h3)).2 h2⟩, ⟨y, h3, rfl⟩⟩, e.right_inv (hKT h3)⟩
  have hmS : MeasurableSet (A ∩ Ω ∩ e.symm '' K) := (hA.inter hΩ).inter hK'.measurableSet
  refine (measure_mono hsub).trans ?_
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hmS
    (fun x hx => (h.d_e (hKS hx.2)).hasFDerivWithinAt) (e.injOn.mono fun x hx => hKS hx.2)]
  calc _ ≤ ∫⁻ _x in A ∩ Ω ∩ e.symm '' K, (C.toNNReal : ℝ≥0∞) := by
        refine setLIntegral_mono' hmS fun x hx => ?_
        exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC x hx.2))
    _ ≤ _ := by
        rw [setLIntegral_const, smul_apply, Measure.restrict_apply hA]
        exact mul_le_mul_right (measure_mono inter_subset_left) _

variable {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
    [NormedSpace ℝ F']

/-- Almost everywhere statements are transported by the chart. -/
private theorem ae_symm {K : Set (E 3)} (hK : IsCompact K) (hKT : K ⊆ e.target)
    (hΩ : MeasurableSet Ω)
    {P : E 3 → Prop} (hP : ∀ᵐ x ∂(volume.restrict Ω), P x) : ∀ᵐ y ∂(volume.restrict (Hs i ∩ K)),
        P (e.symm y) := by
  obtain ⟨C, hC⟩ := h.push hK hKT hΩ
  have hm : MeasurableSet (Hs i ∩ K) := (Hs_open i).measurableSet.inter hK.measurableSet
  have hae : AEMeasurable e.symm (volume.restrict (Hs i ∩ K)) :=
    ((e.continuousOn_symm.mono (inter_subset_right.trans hKT)).aestronglyMeasurable hm).aemeasurable
  have h1 : ∀ᵐ x ∂((volume.restrict (Hs i ∩ K)).map e.symm), P x :=
    (hC.absolutelyContinuous.trans Measure.smul_absolutelyContinuous) hP
  exact ae_of_ae_map hae h1

private theorem tr_bound {β : E 3 → F →L[ℝ] F'} (hβ : Continuous β) (hβc : HasCompactSupport β)
    (hβT : tsupport β ⊆ e.target) (hΩ : MeasurableSet Ω) : ∃ C : ℝ≥0, ∀ g : E 3 →
        F, MemLp g 2 (volume.restrict Ω) →
      eLpNorm (fun y => β y (g (e.symm y))) 2 (volume.restrict (Hs i)) ≤ C *
          eLpNorm g 2 (volume.restrict Ω) := by
  obtain ⟨C, hC⟩ := h.push hβc hβT hΩ
  obtain ⟨B, hB⟩ := hβc.exists_bound_of_continuous hβ
  have hm : MeasurableSet (Hs i ∩ tsupport β) := (Hs_open i).measurableSet.inter hβc.measurableSet
  have hae : AEMeasurable e.symm (volume.restrict (Hs i ∩ tsupport β)) :=
    ((e.continuousOn_symm.mono (inter_subset_right.trans hβT)).aestronglyMeasurable hm).aemeasurable
  refine ⟨B.toNNReal * C ^ (1 / (2 : ℝ≥0∞)).toReal, fun g hg => ?_⟩
  have hgm : AEStronglyMeasurable g ((volume.restrict (Hs i ∩ tsupport β)).map e.symm) :=
    (hg.aestronglyMeasurable.mono_ac Measure.smul_absolutelyContinuous).mono_measure hC
  have hgc : AEStronglyMeasurable (g ∘ e.symm) (volume.restrict (Hs i ∩ tsupport β)) :=
      hgm.comp_aemeasurable hae
  have h1 : (fun y => β y (g (e.symm y))) = (tsupport β).indicator fun y => β y (g (e.symm y)) := by
    ext y
    by_cases hy : y ∈ tsupport β
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport hy, zero_apply]
  have hfm : AEStronglyMeasurable (fun y => β y (g (e.symm y)))
      (volume.restrict (Hs i ∩ tsupport β)) :=
    (ContinuousLinearMap.apply ℝ F').flip.aestronglyMeasurable_comp₂ hβ.aestronglyMeasurable hgc
  rw [h1, eLpNorm_indicator_eq_eLpNorm_restrict hβc.measurableSet.nullMeasurableSet,
    Measure.restrict_restrict hβc.measurableSet, inter_comm]
  calc _ ≤ ENNReal.ofReal B * eLpNorm (g ∘ e.symm) 2 (volume.restrict (Hs i ∩ tsupport β)) := by
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hfm (.of_forall fun y => ?_) 2
        exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hB y)
            (norm_nonneg _))
    _ = ENNReal.ofReal B * eLpNorm g 2 ((volume.restrict (Hs i ∩ tsupport β)).map e.symm) := by
        rw [eLpNorm_map_measure hgm hae]
    _ ≤ ENNReal.ofReal B * eLpNorm g 2 (C • volume.restrict Ω) :=
        mul_le_mul_right (eLpNorm_mono_measure _ hC) _
    _ ≤ _ := by
        rw [show (C • volume.restrict Ω : Measure (E 3)) = (C : ℝ≥0∞) • volume.restrict Ω from rfl,
          eLpNorm_smul_measure_of_ne_top (by norm_num) g _ hg.aestronglyMeasurable, smul_eq_mul,
              ← mul_assoc]
        refine le_of_eq ?_
        rw [ENNReal.coe_mul, ENNReal.ofReal, ENNReal.coe_rpow_of_nonneg _ ENNReal.toReal_nonneg]

/-- Transport of `L²` functions by the chart, multiplied by a compactly supported field. -/
private theorem tr_memLp {β : E 3 → F →L[ℝ] F'} (hβ : Continuous β) (hβc : HasCompactSupport β)
    (hβT : tsupport β ⊆ e.target) (hΩ : MeasurableSet Ω) {g : E 3 → F}
        (hg : MemLp g 2 (volume.restrict Ω)) :
    MemLp (fun y => β y (g (e.symm y))) 2 (volume.restrict (Hs i)) := by
  obtain ⟨C, hC⟩ := h.tr_bound (F := F) hβ hβc hβT hΩ
  exact (hC g hg).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hg)

private theorem tr_congr {β : E 3 → F →L[ℝ] F'} (hβc : HasCompactSupport β)
    (hβT : tsupport β ⊆ e.target) (hΩ : MeasurableSet Ω) {g g' : E 3 → F}
        (hg : g =ᵐ[volume.restrict Ω] g') :
    (fun y => β y (g (e.symm y))) =ᵐ[volume.restrict (Hs i)] fun y => β y (g' (e.symm y)) := by
  have h1 := h.ae_symm hβc hβT hΩ hg
  rw [ae_restrict_iff' ((Hs_open i).measurableSet.inter hβc.measurableSet)] at h1
  rw [EventuallyEq, ae_restrict_iff' (Hs_open i).measurableSet]
  filter_upwards [h1] with y hy hyi
  by_cases hyβ : y ∈ tsupport β
  · rw [hy ⟨hyi, hyβ⟩]
  · rw [image_eq_zero_of_notMem_tsupport hyβ, zero_apply, zero_apply]

/-- The transport as a continuous linear map. -/
private noncomputable def tr {β : E 3 → F →L[ℝ] F'} (hβ : Continuous β) (hβc : HasCompactSupport β)
    (hβT : tsupport β ⊆ e.target) (hΩ : MeasurableSet Ω) :
    Lp F 2 (volume.restrict Ω) →L[ℝ] Lp F' 2 (volume.restrict (Hs i)) :=
  LinearMap.mkContinuous
    { toFun := fun g => (h.tr_memLp hβ hβc hβT hΩ (Lp.memLp g)).toLp _
      map_add' := fun f g => by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (h.tr_memLp hβ hβc hβT hΩ (Lp.memLp (f + g))),
          MemLp.coeFn_toLp (h.tr_memLp hβ hβc hβT hΩ (Lp.memLp f)), MemLp.coeFn_toLp
              (h.tr_memLp hβ hβc hβT hΩ (Lp.memLp g)),
          Lp.coeFn_add ((h.tr_memLp hβ hβc hβT hΩ (Lp.memLp f)).toLp _)
              ((h.tr_memLp hβ hβc hβT hΩ (Lp.memLp g)).toLp _),
          h.tr_congr hβc hβT hΩ (Lp.coeFn_add f g)] with y a b c d e'
        rw [a, d, Pi.add_apply, b, c, e', Pi.add_apply, map_add]
      map_smul' := fun r f => by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (h.tr_memLp hβ hβc hβT hΩ (Lp.memLp (r • f))),
          MemLp.coeFn_toLp (h.tr_memLp hβ hβc hβT hΩ (Lp.memLp f)),
          Lp.coeFn_smul r ((h.tr_memLp hβ hβc hβT hΩ (Lp.memLp f)).toLp _),
          h.tr_congr hβc hβT hΩ (Lp.coeFn_smul r f)] with y a b d e'
        simp only [RingHom.id_apply]
        rw [a, d, Pi.smul_apply, b, e', Pi.smul_apply, map_smul] }
    (h.tr_bound (F := F) hβ hβc hβT hΩ).choose fun g => by
      have h1 := (h.tr_bound (F := F) hβ hβc hβT hΩ).choose_spec g (Lp.memLp g)
      have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.memLp g).ne) h1
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at h2
      change ‖(h.tr_memLp hβ hβc hβT hΩ (Lp.memLp g)).toLp _‖ ≤ _
      rw [Lp.norm_toLp]
      exact h2

private theorem tr_ae {β : E 3 → F →L[ℝ] F'} (hβ : Continuous β) (hβc : HasCompactSupport β)
    (hβT : tsupport β ⊆ e.target) (hΩ : MeasurableSet Ω) {g : Lp F 2 (volume.restrict Ω)} {f : E 3 →
        F}
    (hg : ⇑g =ᵐ[volume.restrict Ω] f) :
    ⇑(h.tr hβ hβc hβT hΩ g) =ᵐ[volume.restrict (Hs i)] fun y => β y (f (e.symm y)) :=
  (MemLp.coeFn_toLp (h.tr_memLp hβ hβc hβT hΩ (Lp.memLp g))).trans (h.tr_congr hβc hβT hΩ hg)

/-- Change of variables from `Ω` to the half-space, for functions supported in the chart. -/
private theorem cov (hΩ : MeasurableSet Ω) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E 3 →
    G}
    (hf : ∀ x ∉ e.source, f x = 0) :
    ∫ x in Ω, f x = ∫ y in Hs i, e.target.indicator (fun y => |(fderiv ℝ e.symm y).det| •
        f (e.symm y)) y := by
  have h1 : ∫ x in Ω, f x = ∫ x in Ω ∩ e.source, f x := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ inter_subset_left fun x hx => ?_
    exact hf x fun hxs => hx.2 ⟨hx.1, hxs⟩
  have h2 : e.symm '' (Hs i ∩ e.target) = Ω ∩ e.source := by
    ext x
    constructor
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      exact ⟨(h.symm_mem hy2).2 hy1, e.map_target hy2⟩
    · rintro ⟨hx1, hx2⟩
      exact ⟨e x, ⟨(h.half x hx2).1 hx1, e.map_source hx2⟩, e.left_inv hx2⟩
  rw [h1, ← h2, integral_image_eq_integral_abs_det_fderiv_smul volume
    ((Hs_open i).measurableSet.inter e.open_target.measurableSet)
    (fun y hy => (h.d_symm hy.2).hasFDerivWithinAt) (e.symm.injOn.mono inter_subset_right),
    setIntegral_indicator e.open_target.measurableSet]

end Cht

end

/-! ### Transport of `H¹` functions by a chart -/

section

open MeasureTheory Set Filter Metric
open scoped Topology NNReal RealInnerProductSpace ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

/-- The adjoint as a continuous linear map on endomorphisms of `ℝ³`. -/
private noncomputable def adjL : (E 3 →L[ℝ] E 3) →L[ℝ] (E 3 →L[ℝ] E 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => ContinuousLinearMap.adjoint A
      map_add' := fun A B => map_add _ A B
      map_smul' := fun c A => by simp }

private theorem adjL_inner (A : E 3 →L[ℝ] E 3) (x y : E 3) : ⟪adjL A x, y⟫ = ⟪x, A y⟫ :=
  ContinuousLinearMap.adjoint_inner_left A y x

private theorem adjL_norm (A : E 3 →L[ℝ] E 3) : ‖adjL A‖ = ‖A‖ := LinearIsometryEquiv.norm_map _ A

private theorem adjL_comp (A B : E 3 →L[ℝ] E 3) (h : A.comp B = ContinuousLinearMap.id ℝ (E 3))
    (x : E 3) :
    adjL B (adjL A x) = x := by
  refine ext_inner_right ℝ fun y => ?_
  rw [adjL_inner, adjL_inner]
  have := DFunLike.congr_fun h y
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
  rw [this]

private theorem contDiff_det : ContDiff ℝ ∞ fun A : E 3 →L[ℝ] E 3 => A.det := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have h1 : (fun A : E 3 →L[ℝ] E 3 => A.det) = fun A => ∑ σ : Equiv.Perm (Fin 3),
      Equiv.Perm.sign σ • ∏ j, (A (b j)) (σ j) := by
    ext A
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [LinearMap.toMatrix_apply, b]
  rw [h1]
  refine ContDiff.sum fun σ _ => ContDiff.const_smul _ (contDiff_prod fun j _ => ?_)
  have h2 : ContDiff ℝ ∞ fun A : E 3 →L[ℝ] E 3 => A (b j) := contDiff_id.clm_apply contDiff_const
  exact (contDiff_euclidean.1 h2) (σ j)

/-- Extension by zero of a smooth function multiplied by a cutoff. -/
private theorem ext_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : Set (E 3)}
    (hT : IsOpen T)
    {χ : E 3 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ T) {f : E 3 → F}
        (hf : ContDiffOn ℝ ∞ f T) :
    ContDiff ℝ ∞ fun y => χ y • f y := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ T
  · exact hχ.contDiffAt.smul (hf.contDiffAt (hT.mem_nhds hy))
  · have h1 : (fun y => χ y • f y) =ᶠ[𝓝 y] fun _ => 0 := by
      have h2 : (tsupport χ)ᶜ ∈ 𝓝 y := (isClosed_tsupport χ).isOpen_compl.mem_nhds fun h =>
          hy (hs h)
      filter_upwards [h2] with x hx
      rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq h1

variable {Ω : Set (E 3)} {x₀ : E 3} {i : Fin 3} {e : OpenPartialHomeomorph (E 3) (E 3)}

namespace Cht

variable (h : Cht Ω x₀ i e)
include h

/-- The Jacobian of the inverse chart. -/
private theorem jac_ne {y : E 3} (hy : y ∈ e.target) : (fderiv ℝ e.symm y).det ≠ 0 ∧
    |(fderiv ℝ e (e.symm y)).det| * |(fderiv ℝ e.symm y).det| = 1 := by
  have h1 := congrArg ContinuousLinearMap.det (h.inv₁ hy)
  have h2 : ((fderiv ℝ e (e.symm y)).comp (fderiv ℝ e.symm y)).det =
      (fderiv ℝ e (e.symm y)).det * (fderiv ℝ e.symm y).det := LinearMap.det_comp _ _
  have h3 : (ContinuousLinearMap.id ℝ (E 3)).det = 1 := LinearMap.det_id
  rw [h2, h3] at h1
  refine ⟨fun h0 => ?_, by rw [← abs_mul, h1, abs_one]⟩
  rw [h0, mul_zero] at h1
  exact zero_ne_one h1

private theorem sm_Dκ : ContDiffOn ℝ ∞ (fderiv ℝ e.symm) e.target :=
  h.smooth_symm.fderiv_of_isOpen e.open_target (by simp)

private theorem sm_M : ContDiffOn ℝ ∞ (fun y => fderiv ℝ e (e.symm y)) e.target :=
  (h.smooth.fderiv_of_isOpen e.open_source (by simp)).comp h.smooth_symm fun _ hy => e.map_target hy

private theorem sm_J : ContDiffOn ℝ ∞ (fun y => |(fderiv ℝ e.symm y).det|) e.target :=
  (contDiff_det.comp_contDiffOn h.sm_Dκ).abs fun _ hy => (h.jac_ne hy).1

omit h in
/-- The scalar field `b • id`. -/
private theorem fld₁ {b : E 3 → ℝ} (hb : b ∈ Tst 3) : Continuous (fun y => b y •
    ContinuousLinearMap.id ℝ
    ℝ) ∧
    HasCompactSupport (fun y => b y • ContinuousLinearMap.id ℝ ℝ) ∧
    tsupport (fun y => b y • ContinuousLinearMap.id ℝ ℝ) ⊆ tsupport b := by
  have := hb.1.continuous
  exact ⟨by fun_prop, hb.2.smul_right, tsupport_smul_subset_left _ _⟩

private theorem fld₂ {b : E 3 → ℝ} (hb : b ∈ Tst 3) (hbT : tsupport b ⊆ e.target) :
    Continuous (fun y => b y • adjL (fderiv ℝ e.symm y)) ∧
    HasCompactSupport (fun y => b y • adjL (fderiv ℝ e.symm y)) ∧
    tsupport (fun y => b y • adjL (fderiv ℝ e.symm y)) ⊆ tsupport b :=
  ⟨(ext_smooth e.open_target hb.1 hbT (adjL.contDiff.comp_contDiffOn h.sm_Dκ)).continuous,
    hb.2.smul_right (f' := fun y => adjL (fderiv ℝ e.symm y)),
    tsupport_smul_subset_left b fun y => adjL (fderiv ℝ e.symm y)⟩

omit h in
private theorem fld₃ {B : E 3 → E 3} (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B) :
    Continuous (fun y => ContinuousLinearMap.toSpanSingleton ℝ (B y)) ∧
    HasCompactSupport (fun y => ContinuousLinearMap.toSpanSingleton ℝ (B y)) ∧
    tsupport (fun y => ContinuousLinearMap.toSpanSingleton ℝ (B y)) ⊆ tsupport B := by
  have h1 : Function.support (fun y => ContinuousLinearMap.toSpanSingleton ℝ (B y)) ⊆
      Function.support B := by
    intro y hy h0
    refine hy ?_
    ext
    simp [h0]
  have := hB.continuous
  refine ⟨?_, hBc.mono h1, closure_mono h1⟩
  exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := E 3)).continuous.comp this

omit h in
private theorem gr_tsupport (b : E 3 → ℝ) : tsupport (gr b) ⊆ tsupport b := by
  refine closure_minimal (fun y hy => ?_) (isClosed_tsupport b)
  by_contra hcon
  refine hy ?_
  ext j
  change partialDeriv j b y = 0
  exact image_eq_zero_of_notMem_tsupport fun hj => hcon (partial_tsupport b j hj)

/-- The transported gradient. -/
private noncomputable def trG (hΩ : MeasurableSet Ω) {b : E 3 → ℝ} (hb : b ∈ Tst 3)
    (hbT : tsupport b ⊆
    e.target)
    (x : HL Ω × VL Ω) : VL (Hs i) :=
  h.tr (h.fld₂ hb hbT).1 (h.fld₂ hb hbT).2.1 ((h.fld₂ hb hbT).2.2.trans hbT) hΩ x.2 +
  h.tr (fld₃ (gr_smooth hb.1) (gr_compact hb.2)).1 (fld₃ (gr_smooth hb.1) (gr_compact hb.2)).2.1
    (((fld₃ (gr_smooth hb.1) (gr_compact hb.2)).2.2.trans (gr_tsupport b)).trans hbT) hΩ x.1

/-- The transported function. -/
private noncomputable def trU (hΩ : MeasurableSet Ω) {b : E 3 → ℝ} (hb : b ∈ Tst 3)
    (hbT : tsupport b ⊆
    e.target)
    (u : HL Ω) : HL (Hs i) :=
  h.tr (fld₁ hb).1 (fld₁ hb).2.1 ((fld₁ hb).2.2.trans hbT) hΩ u

private theorem trU_ae (hΩ : MeasurableSet Ω) {b : E 3 → ℝ} (hb : b ∈ Tst 3) (hbT : tsupport b ⊆
    e.target)
    {u : HL Ω} {f : E 3 → ℝ} (hu : ⇑u =ᵐ[volume.restrict Ω] f) :
    ⇑(h.trU hΩ hb hbT u) =ᵐ[volume.restrict (Hs i)] fun y => b y * f (e.symm y) :=
  (h.tr_ae _ _ _ hΩ hu).trans (.of_forall fun y => by simp)

private theorem trG_ae (hΩ : MeasurableSet Ω) {b : E 3 → ℝ} (hb : b ∈ Tst 3) (hbT : tsupport b ⊆
    e.target)
    {x : HL Ω × VL Ω} {f : E 3 → ℝ} {g : E 3 → E 3} (hu : ⇑x.1 =ᵐ[volume.restrict Ω] f)
    (hp : ⇑x.2 =ᵐ[volume.restrict Ω] g) :
    ⇑(h.trG hΩ hb hbT x) =ᵐ[volume.restrict (Hs i)] fun y =>
      b y • adjL (fderiv ℝ e.symm y) (g (e.symm y)) + f (e.symm y) • gr b y := by
  filter_upwards [Lp.coeFn_add (h.tr (h.fld₂ hb hbT).1 (h.fld₂ hb hbT).2.1
      ((h.fld₂ hb hbT).2.2.trans hbT) hΩ x.2)
    (h.tr (fld₃ (gr_smooth hb.1) (gr_compact hb.2)).1 (fld₃ (gr_smooth hb.1) (gr_compact hb.2)).2.1
    (((fld₃ (gr_smooth hb.1) (gr_compact hb.2)).2.2.trans (gr_tsupport b)).trans hbT) hΩ x.1),
    h.tr_ae (h.fld₂ hb hbT).1 (h.fld₂ hb hbT).2.1 ((h.fld₂ hb hbT).2.2.trans hbT) hΩ hp,
    h.tr_ae (fld₃ (gr_smooth hb.1) (gr_compact hb.2)).1
        (fld₃ (gr_smooth hb.1) (gr_compact hb.2)).2.1
    (((fld₃ (gr_smooth hb.1) (gr_compact hb.2)).2.2.trans (gr_tsupport b)).trans hbT) hΩ hu]
        with y a b' c
  rw [trG, a, Pi.add_apply, b', c, smul_apply, ContinuousLinearMap.toSpanSingleton_apply]

/-- **Transport of `H¹`**: the localized function in the chart belongs to `H¹` of the half-space. -/
private theorem tr_Vs (hΩ : MeasurableSet Ω) {b : E 3 → ℝ} (hb : b ∈ Tst 3) (hbT : tsupport b ⊆
    e.target)
    {x : HL Ω × VL Ω} (hx : x ∈ Vs Ω) : (h.trU hΩ hb hbT x.1, h.trG hΩ hb hbT x) ∈ Vs (Hs i) := by
  refine Vs_induct (P := fun x => (h.trU hΩ hb hbT x.1, h.trG hΩ hb hbT x) ∈ Vs (Hs i)) ?_
      (fun v => ?_) hx
  · refine Vs_closed.preimage (Continuous.prodMk ?_ ?_)
    · exact (h.tr _ _ _ hΩ).continuous.comp continuous_fst
    · exact ((h.tr _ _ _ hΩ).continuous.comp continuous_snd).add
        ((h.tr _ _ _ hΩ).continuous.comp continuous_fst)
  · have hsm : ContDiff ℝ ∞ fun y => b y • v.1 (e.symm y) :=
      ext_smooth e.open_target hb.1 hbT (v.2.1.comp_contDiffOn h.smooth_symm)
    let w : Tst 3 := ⟨fun y => b y * v.1 (e.symm y), hsm, hb.2.mul_right⟩
    have hgw : ∀ y, gr w.1 y = b y • adjL (fderiv ℝ e.symm y) (gr v.1 (e.symm y)) + v.1 (e.symm y) •
        gr b y := by
      intro y
      by_cases hy : y ∈ e.target
      · refine ext_inner_right ℝ fun ξ => ?_
        have h1 : HasFDerivAt (fun y => v.1 (e.symm y)) ((fderiv ℝ v.1 (e.symm y)).comp
            (fderiv ℝ e.symm y)) y :=
          (v.2.1.differentiable (by simp) _).hasFDerivAt.comp y (h.d_symm hy)
        have h2 := (hb.1.differentiable (by simp) y).hasFDerivAt.mul h1
        rw [inner_gr, show w.1 = b * fun y => v.1 (e.symm y) from rfl, h2.fderiv, inner_add_left,
          real_inner_smul_left, real_inner_smul_left, adjL_inner, inner_gr, inner_gr]
        rfl
      · have h1 : y ∉ tsupport b := fun hy' => hy (hbT hy')
        have h2 : gr b y = 0 := image_eq_zero_of_notMem_tsupport fun hy' => h1 (gr_tsupport b hy')
        have h3 : gr w.1 y = 0 := image_eq_zero_of_notMem_tsupport fun hy' => h1 (by
          have h4 := gr_tsupport w.1 hy'
          exact closure_mono (Function.support_mul_subset_left b fun y => v.1 (e.symm y)) h4)
        rw [h3, h2, image_eq_zero_of_notMem_tsupport h1]; simp
    have : (h.trU hΩ hb hbT (jet Ω v).1, h.trG hΩ hb hbT (jet Ω v)) = jet (Hs i) w := by
      ext1
      · exact Lp.ext ((h.trU_ae hΩ hb hbT (jet_fst v)).trans (jet_fst w).symm)
      · refine Lp.ext ((h.trG_ae hΩ hb hbT (jet_fst v) (jet_snd v)).trans
          ((jet_snd w).trans (.of_forall fun y => ?_)).symm)
        exact hgw y
    rw [this]
    exact jet_mem w

end Cht

end

/-! ### Tangential difference quotients on a half-space -/

section

open MeasureTheory Set Filter Metric
open scoped Topology NNReal RealInnerProductSpace ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

variable {i k : Fin 3}

/-- Tangential translations preserve the half-space. -/
private theorem mp_shift (hk : k ≠ i) (h : ℝ) : MeasurePreserving (fun y : E 3 => y + h •
    EuclideanSpace.single k (1 : ℝ))
    (volume.restrict (Hs i)) (volume.restrict (Hs i)) := by
  have h1 :=
      (measurePreserving_add_right (volume : Measure (E 3)) (h • EuclideanSpace.single k
      (1 : ℝ))).restrict_preimage
    (Hs_open i).measurableSet
  have h2 : (fun y : E 3 => y + h • EuclideanSpace.single k (1 : ℝ)) ⁻¹' Hs i = Hs i := by
    ext y
    simp [Hs, hk.symm]
  rwa [h2] at h1

/-- Tangential translation on `L²` of the half-space. -/
private noncomputable def sh (hk : k ≠ i) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : ℝ) :
    Lp F 2 (volume.restrict (Hs i)) →ₗᵢ[ℝ] Lp F 2 (volume.restrict (Hs i)) :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (mp_shift hk h)

private theorem sh_ae (hk : k ≠ i) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (h : ℝ)
    (u : Lp F 2 (volume.restrict (Hs i))) :
    ⇑(sh hk F h u) =ᵐ[volume.restrict (Hs i)] fun y =>
        u (y + h • EuclideanSpace.single k (1 : ℝ)) :=
  Lp.coeFn_compMeasurePreserving u (mp_shift hk h)

private theorem sh_congr (hk : k ≠ i) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (h : ℝ)
    {u : Lp F 2 (volume.restrict (Hs i))} {f : E 3 → F} (hu : ⇑u =ᵐ[volume.restrict (Hs i)] f) :
    ⇑(sh hk F h u) =ᵐ[volume.restrict (Hs i)] fun y =>
        f (y + h • EuclideanSpace.single k (1 : ℝ)) :=
  (sh_ae hk h u).trans ((mp_shift hk h).quasiMeasurePreserving.ae_eq_comp hu)

private theorem sh_inner (hk : k ≠ i) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (h : ℝ)
    (u v : Lp F 2 (volume.restrict (Hs i))) : ⟪u, sh hk F (-h) v⟫ = ⟪sh hk F h u, v⟫ := by
  have h1 : sh hk F h (sh hk F (-h) v) = v := by
    refine Lp.ext ((sh_congr hk h (sh_ae hk (-h) v)).trans (.of_forall fun y => ?_))
    simp
  conv_rhs => rw [← h1]
  exact ((sh hk F h).inner_map_map _ _).symm

private theorem tst_shift {v : E 3 → ℝ} (hv : v ∈ Tst 3) (c : E 3) : (fun y => v (y + c)) ∈ Tst 3 :=
  ⟨hv.1.comp (contDiff_id.add contDiff_const), hv.2.comp_homeomorph (Homeomorph.addRight c)⟩

private theorem gr_shift (v : E 3 → ℝ) (c y : E 3) : gr (fun y => v (y + c)) y = gr v (y + c) := by
  ext j
  simp only [gr_apply, partialDeriv]
  rw [fderiv_comp_add_right]

private theorem sh_Vs (hk : k ≠ i) (h : ℝ) {x : HL (Hs i) × VL (Hs i)} (hx : x ∈ Vs (Hs i)) :
    (sh hk ℝ h x.1, sh hk (E 3) h x.2) ∈ Vs (Hs i) := by
  refine Vs_induct (P := fun x => (sh hk ℝ h x.1, sh hk (E 3) h x.2) ∈ Vs (Hs i)) ?_ (fun v => ?_)
      hx
  · exact Vs_closed.preimage (((sh hk ℝ h).continuous.comp continuous_fst).prodMk
      ((sh hk (E 3) h).continuous.comp continuous_snd))
  · let w : Tst 3 := ⟨_, tst_shift v.2 (h • EuclideanSpace.single k (1 : ℝ))⟩
    have : (sh hk ℝ h (jet (Hs i) v).1, sh hk (E 3) h (jet (Hs i) v).2) = jet (Hs i) w := by
      ext1
      · exact Lp.ext ((sh_congr hk h (jet_fst v)).trans (jet_fst w).symm)
      · refine Lp.ext ((sh_congr hk h (jet_snd v)).trans ((jet_snd w).trans (.of_forall fun y =>
          ?_)).symm)
        exact gr_shift _ _ _
    rw [this]
    exact jet_mem w

/-- Translation estimate on the half-space for test functions. -/
private theorem sh_tst (hk : k ≠ i) (h : ℝ) {v : E 3 → ℝ} (hv : v ∈ Tst 3) :
    ∫ y in Hs i, (v y - v (y + h • EuclideanSpace.single k (1 : ℝ))) ^ 2 ≤ h ^ 2 * ∫ y in Hs i,
        ‖gr v y‖ ^ 2 := by
  set c : E 3 := h • EuclideanSpace.single k (1 : ℝ) with hc
  have hcn : ‖c‖ ^ 2 = h ^ 2 := by rw [hc, norm_smul]; simp
  have hs2 : HasCompactSupport fun y => (v y - v (y + c)) ^ 2 :=
    (hv.2.sub (tst_shift hv c).2).comp_left (g := fun a : ℝ => a ^ 2) (by simp)
  obtain ⟨R, hR⟩ := hs2.isBounded.subset_ball (0 : E 3)
  let P : Set (E 3) := Hs i ∩ ball 0 R
  have hPm : MeasurableSet P := (Hs_open i).measurableSet.inter measurableSet_ball
  have hPf : IsFiniteMeasure (volume.restrict P) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono inter_subset_right).trans_lt measure_ball_lt_top⟩
  have h1 := trans_le hv hPm (Hs_open i).measurableSet (y := c) (fun x hx s _ => by
    have : x i < 0 := hx.1
    simpa [Hs, hc, hk.symm] using this)
  rw [hcn] at h1
  refine le_trans (le_of_eq ?_) h1
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (Hs_open i).measurableSet
      inter_subset_left fun y hy => ?_
  exact image_eq_zero_of_notMem_tsupport (f := fun y => (v y - v (y + c)) ^ 2) fun hy' =>
      hy.2 ⟨hy.1, hR hy'⟩

private theorem sh_sub_le (hk : k ≠ i) (h : ℝ) {x : HL (Hs i) × VL (Hs i)} (hx : x ∈ Vs (Hs i)) :
    ‖sh hk ℝ h x.1 - x.1‖ ≤ |h| * ‖x.2‖ := by
  refine Vs_induct (P := fun x => ‖sh hk ℝ h x.1 - x.1‖ ≤ |h| * ‖x.2‖) ?_ (fun v => ?_) hx
  · exact isClosed_le (((sh hk ℝ h).continuous.comp continuous_fst).sub continuous_fst).norm
      (continuous_const.mul continuous_snd.norm)
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    have e1 : ⇑(sh hk ℝ h (jet (Hs i) v).1 - (jet (Hs i) v).1) =ᵐ[volume.restrict (Hs i)]
        fun y => v.1 (y + h • EuclideanSpace.single k (1 : ℝ)) - v.1 y := by
      filter_upwards [Lp.coeFn_sub (sh hk ℝ h (jet (Hs i) v).1) (jet (Hs i) v).1, sh_congr hk h
          (jet_fst v),
        jet_fst v] with y h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    have e2 : ‖(jet (Hs i) v).2‖ ^ 2 = ∫ y in Hs i, ‖gr v.1 y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_VL (jet_snd v) (jet_snd v)]
      simp only [real_inner_self_eq_norm_sq]
    rw [mul_pow, sq_abs, e2, ← real_inner_self_eq_norm_sq, inner_HL e1 e1]
    refine le_trans (le_of_eq ?_) (sh_tst hk h v.2)
    congr 1; ext y; ring

/-- **Difference quotients**: tangential regularity of the gradient. -/
private theorem dq_grad (hk : k ≠ i) {w : HL (Hs i)} {G : VL (Hs i)} (hwG : (w, G) ∈ Vs (Hs i))
    {a : E 3 → E 3 →L[ℝ] E 3} {L : ℝ≥0} (hL : LipschitzWith L a) {c : ℝ} (hc : 0 < c)
    (hco : ∀ y ξ, c * ‖ξ‖ ^ 2 ≤ ⟪a y ξ, ξ⟫) {f₀ : HL (Hs i)} {F AG : VL (Hs i)}
    (hAG : ⇑AG =ᵐ[volume.restrict (Hs i)] fun y => a y (G y)) {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ h, ‖sh hk (E 3) h F - F‖ ≤ C * |h|)
    (eq : ∀ ψ : Tst 3, ⟪AG, (jet (Hs i) ψ).2⟫ = ⟪f₀, (jet (Hs i) ψ).1⟫ + ⟪F, (jet (Hs i) ψ).2⟫)
        (h : ℝ) :
    ‖sh hk (E 3) h G - G‖ ≤ c⁻¹ * (‖f₀‖ + C + L * ‖G‖) * |h| := by
  have eq' : ∀ x ∈ Vs (Hs i), ⟪AG, x.2⟫ = ⟪f₀, x.1⟫ + ⟪F, x.2⟫ := fun x hx =>
    Vs_induct (P := fun x => ⟪AG, x.2⟫ = ⟪f₀, x.1⟫ + ⟪F, x.2⟫) (isClosed_eq (by fun_prop) (by
        fun_prop)) eq hx
  set D := sh hk (E 3) h G - G with hD
  set d := sh hk ℝ h w - w with hd
  have hdV : (d, D) ∈ Vs (Hs i) := (Vs (Hs i)).sub_mem (sh_Vs hk h hwG) hwG
  have h1 := eq' _ (sh_Vs hk (-h) hdV)
  have h2 := eq' _ hdV
  simp only at h1 h2
  rw [sh_inner, sh_inner hk h F D] at h1
  have h3 : ⟪sh hk (E 3) h AG - AG, D⟫ = ⟪f₀, sh hk ℝ (-h) d - d⟫ + ⟪sh hk (E 3) h F - F, D⟫ := by
    rw [inner_sub_left (sh hk (E 3) h AG) AG D, inner_sub_left (sh hk (E 3) h F) F D,
      inner_sub_right f₀ (sh hk ℝ (-h) d) d]
    linarith
  have h4 : c * ‖D‖ ^ 2 - L * |h| * ‖G‖ * ‖D‖ ≤ ⟪sh hk (E 3) h AG - AG, D⟫ := by
    have hDf := Lp.memLp D
    have hGf := Lp.memLp G
    have i1 : Integrable (fun y => ‖D y‖ ^ 2) (volume.restrict (Hs i)) :=
        hDf.integrable_norm_pow two_ne_zero
    have i2 : Integrable (fun y => ‖G y‖ * ‖D y‖) (volume.restrict (Hs i)) :=
        hGf.norm.integrable_mul hDf.norm
    have e1 : ‖D‖ ^ 2 = ∫ y in Hs i, ‖D y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_VL (ae_eq_refl _) (ae_eq_refl _)]
      simp only [real_inner_self_eq_norm_sq]
    have e2 : ∫ y in Hs i, ‖G y‖ * ‖D y‖ ≤ ‖G‖ * ‖D‖ := by
      have i3 := hGf.norm
      have i4 := hDf.norm
      have := real_inner_le_norm (i3.toLp _) (i4.toLp _)
      rw [inner_HL (MemLp.coeFn_toLp i3) (MemLp.coeFn_toLp i4)] at this
      rwa [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm _ hGf.aestronglyMeasurable,
        eLpNorm_norm _ hDf.aestronglyMeasurable, ← Lp.norm_def, ← Lp.norm_def] at this
    have e3 : ∫ y in Hs i, (c * ‖D y‖ ^ 2 - L * |h| * (‖G y‖ * ‖D y‖)) ≤
        ⟪sh hk (E 3) h AG - AG, D⟫ := by
      rw [inner_VL (ae_eq_refl _) (ae_eq_refl _)]
      refine integral_mono_ae ((i1.const_mul c).sub (i2.const_mul _))
          (integrable_inner_L2 (Lp.memLp _) hDf) ?_
      filter_upwards [Lp.coeFn_sub (sh hk (E 3) h AG) AG, sh_congr hk h hAG, hAG, Lp.coeFn_sub
          (sh hk (E 3) h G) G,
        sh_ae hk h G] with y a1 a2 a3 a4 a5
      set y' := y + h • EuclideanSpace.single k (1 : ℝ)
      have b1 : D y = G y' - G y := by rw [hD, a4, Pi.sub_apply, a5]
      have b2 : (sh hk (E 3) h AG - AG : VL (Hs i)) y = a y' (D y) + (a y' - a y) (G y) := by
        rw [a1, Pi.sub_apply, a2, a3, b1, map_sub, sub_apply]; abel
      rw [b2, inner_add_left]
      have b3 : -(L * |h| * (‖G y‖ * ‖D y‖)) ≤ ⟪(a y' - a y) (G y), D y⟫ := by
        refine neg_le.1 ((neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_))
        have b4 : ‖a y' - a y‖ ≤ L * |h| := by
          have := hL.dist_le_mul y' y
          rw [dist_eq_norm, dist_eq_norm] at this
          refine this.trans (le_of_eq ?_)
          simp [y', norm_smul]
        calc _ ≤ ‖a y' - a y‖ * ‖G y‖ * ‖D y‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ L * |h| * ‖G y‖ * ‖D y‖ := by gcongr
          _ = _ := by ring
      linarith [hco y' (D y)]
    rw [integral_sub (i1.const_mul c) (i2.const_mul _), integral_const_mul, integral_const_mul,
        ← e1] at e3
    have e4 : L * |h| * ∫ y in Hs i, ‖G y‖ * ‖D y‖ ≤ L * |h| * (‖G‖ * ‖D‖) :=
      mul_le_mul_of_nonneg_left e2 (by positivity)
    linarith
  have h5 : ⟪f₀, sh hk ℝ (-h) d - d⟫ ≤ ‖f₀‖ * (|h| * ‖D‖) := by
    refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have := sh_sub_le hk (-h) hdV
    rwa [abs_neg] at this
  have h6 : ⟪sh hk (E 3) h F - F, D⟫ ≤ C * |h| * ‖D‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hF h) (norm_nonneg _))
  have h7 : c * ‖D‖ * ‖D‖ ≤ (‖f₀‖ + C + L * ‖G‖) * |h| * ‖D‖ := by
    rw [h3] at h4
    linarith [sq ‖D‖]
  have h8 : 0 ≤ (‖f₀‖ + C + L * ‖G‖) * |h| := by positivity
  rcases (norm_nonneg D).eq_or_lt with h0 | h0
  · rw [← h0, mul_assoc]; positivity
  · have h9 := le_of_mul_le_mul_right h7 h0
    rw [mul_assoc, inv_mul_eq_div, le_div_iff₀ hc]
    linarith

end

/-! ### Weak tangential derivatives -/

section

open MeasureTheory Set Filter Metric
open scoped Topology NNReal RealInnerProductSpace ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

variable {i k : Fin 3}

/-- Bounded tangential difference quotients give a weak tangential derivative. -/
private theorem weak_of_dq (hk : k ≠ i) {g : HL (Hs i)} {K : ℝ} (hg : ∀ h, ‖sh hk ℝ h g - g‖ ≤ K *
    |h|) :
    ∃ g' : HL (Hs i), ∀ η ∈ Tst 3, ∫ y in Hs i, g y * partialDeriv k η y = -∫ y in Hs i, g' y *
        η y := by
  let b : E 3 := EuclideanSpace.single k (1 : ℝ)
  have hbn : ‖b‖ = 1 := by simp [b]
  let h : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hh : ∀ n, 0 < h n := fun n => by positivity
  have hh1 : ∀ n, h n ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hh0 : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hx : ∀ n, ‖(h n)⁻¹ • (sh hk ℝ (h n) g - g)‖ ≤ K := fun n => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hh n)), inv_mul_le_iff₀ (hh n)]
    refine (hg (h n)).trans (le_of_eq ?_)
    rw [abs_of_pos (hh n), mul_comm]
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨g', ψ, hψ, hw⟩ := weak_subseq hx
  refine ⟨g', fun η hη => ?_⟩
  have hηm := tst_memLp (Hs i) hη 2
  have h1 := hw (hηm.toLp η)
  obtain ⟨C, hC⟩ := gr_bdd hη
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  -- difference quotients of the test function
  let q : ℕ → E 3 → ℝ := fun n y => (h n)⁻¹ * (η (y + (-h n) • b) - η y)
  have e1 : ∀ n, ⟪hηm.toLp η, (h n)⁻¹ • (sh hk ℝ (h n) g - g)⟫ = ∫ y in Hs i, q n y * g y := by
    intro n
    have a1 : ⟪hηm.toLp η, sh hk ℝ (h n) g⟫ = ⟪sh hk ℝ (-h n) (hηm.toLp η), g⟫ := by
      have := sh_inner hk (-h n) (hηm.toLp η) g
      rwa [neg_neg] at this
    have a2 : ⟪hηm.toLp η, (h n)⁻¹ • (sh hk ℝ (h n) g - g)⟫ =
        ⟪(h n)⁻¹ • (sh hk ℝ (-h n) (hηm.toLp η) - hηm.toLp η), g⟫ := by
      rw [inner_smul_right, real_inner_smul_left, inner_sub_right, inner_sub_left, a1]
    rw [a2]
    refine inner_HL ?_ (ae_eq_refl _)
    filter_upwards [Lp.coeFn_smul (h n)⁻¹ (sh hk ℝ (-h n) (hηm.toLp η) - hηm.toLp η),
      Lp.coeFn_sub (sh hk ℝ (-h n) (hηm.toLp η)) (hηm.toLp η), sh_congr hk (-h n)
          (MemLp.coeFn_toLp hηm),
      MemLp.coeFn_toLp hηm] with y b1 b2 b3 b4
    rw [b1, Pi.smul_apply, b2, Pi.sub_apply, b3, b4, smul_eq_mul]
  let S : Set (E 3) := cthickening 1 (tsupport η)
  have hSc : IsCompact S := hη.2.cthickening
  have hSm : MeasurableSet S := hSc.measurableSet
  have hqb : ∀ n y, |q n y| ≤ S.indicator (fun _ => C) y := by
    intro n y
    have hstep : ‖(-h n) • b‖ ≤ h n :=
        by rw [norm_smul, hbn, mul_one, norm_neg, Real.norm_of_nonneg (hh n).le]
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy, abs_mul, abs_of_pos (inv_pos.2 (hh n)), inv_mul_le_iff₀ (hh n)]
      have hl : LipschitzWith (Real.toNNReal C) η := by
        refine lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ) (hη.1.differentiable (by simp)) fun x =>
            ?_
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hC0]
        refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun w => ?_
        rw [← inner_gr]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
      have := hl.dist_le_mul (y + (-h n) • b) y
      rw [Real.dist_eq, Real.coe_toNNReal _ hC0, dist_eq_norm, add_sub_cancel_left] at this
      calc _ ≤ C * ‖(-h n) • b‖ := this
        _ ≤ C * h n := mul_le_mul_of_nonneg_left hstep hC0
        _ = _ := mul_comm _ _
    · rw [indicator_of_notMem hy]
      have z1 : η y = 0 := image_eq_zero_of_notMem_tsupport fun hy' =>
          hy (self_subset_cthickening _ hy')
      have z2 : η (y + (-h n) • b) = 0 := image_eq_zero_of_notMem_tsupport fun hy' => hy (by
        refine mem_cthickening_of_dist_le y _ 1 _ hy' ?_
        rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
        exact hstep.trans (hh1 n))
      have z3 : q n y = 0 := by
        simp only [q]
        rw [z2, z1, sub_zero, mul_zero]
      rw [z3, abs_zero]
  have hql : ∀ y, Tendsto (fun n => q n y) atTop (𝓝 (- partialDeriv k η y)) := by
    intro y
    have hd : HasDerivAt (fun s : ℝ => η (y + s • b)) (partialDeriv k η y) 0 := by
      have h2 : HasDerivAt (fun s : ℝ => y + s • b) b 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add y
      have h3 := (hη.1.differentiable (by simp) (y + (0 : ℝ) • b)).hasFDerivAt.comp_hasDerivAt
          (0 : ℝ) h2
      rw [zero_smul, add_zero] at h3
      exact h3
    have h4 := hd.tendsto_slope_zero
    have h5 : Tendsto (fun n => -h n) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨by simpa using hh0.neg, .of_forall fun n => ?_⟩
      simp [(hh n).ne']
    refine (h4.comp h5).neg.congr fun n => ?_
    simp only [Function.comp, zero_add, zero_smul, add_zero, smul_eq_mul, q]
    rw [inv_neg]; ring
  have hlim : Tendsto (fun n => ∫ y in Hs i, q n y * g y) atTop
      (𝓝 (∫ y in Hs i, - partialDeriv k η y * g y)) := by
    have hgm := Lp.memLp g
    refine tendsto_integral_of_dominated_convergence (fun y => S.indicator (fun _ => C) y * |g y|)
        (fun n => ?_) ?_
      (fun n => .of_forall fun y => ?_) (.of_forall fun y => (hql y).mul_const _)
    · have : Continuous (q n) := by have := hη.1.continuous; fun_prop
      exact this.aestronglyMeasurable.mul hgm.aestronglyMeasurable
    · have h6 : MemLp (S.indicator fun _ => C) 2 (volume.restrict (Hs i)) := by
        refine (memLp_indicator_const 2 hSm.nullMeasurableSet C (.inr ?_))
        exact ((Measure.restrict_apply_le _ _).trans_lt hSc.measure_lt_top).ne
      exact h6.integrable_mul hgm.abs
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hqb n y) (norm_nonneg _)
  have h2 : Tendsto (fun n => ⟪hηm.toLp η, (h (ψ n))⁻¹ • (sh hk ℝ (h (ψ n)) g - g)⟫) atTop
      (𝓝 (∫ y in Hs i, - partialDeriv k η y * g y)) := by
    simp only [e1]
    exact hlim.comp hψ.tendsto_atTop
  have h3 := tendsto_nhds_unique h1 h2
  rw [inner_HL (MemLp.coeFn_toLp hηm) (ae_eq_refl _)] at h3
  have h4 : ∫ y in Hs i, g' y * η y = ∫ y in Hs i, η y * g' y := by congr 1; ext y; ring
  rw [h4, h3, ← integral_neg]
  congr 1; ext y; ring

end

/-! ### Integration by parts on a half-space -/

section

open MeasureTheory Set Filter Metric
open scoped Topology NNReal RealInnerProductSpace ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

variable {i : Fin 3}

/-- Smooth cutoffs that increase to the indicator of the half-space. -/
private noncomputable def hc (i : Fin 3) (n : ℕ) (y : E 3) : ℝ :=
    Real.smoothTransition (-((n + 1 : ℝ) * y i))

private theorem hc_smooth (n : ℕ) : ContDiff ℝ ∞ (hc i n) := by
  have : ContDiff ℝ ∞ fun y : E 3 => y i := (contDiff_euclidean.1 contDiff_id) i
  exact Real.smoothTransition.contDiff.comp (contDiff_const.mul this).neg

private theorem hc_le (n : ℕ) (y : E 3) : ‖hc i n y‖ ≤ 1 := by
  rw [hc, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

private theorem hc_tendsto (y : E 3) : Tendsto (fun n => hc i n y) atTop
    (𝓝 ((Hs i).indicator (fun _ => 1) y)) := by
  by_cases hy : y ∈ Hs i
  · rw [indicator_of_mem hy]
    have hy' : y i < 0 := hy
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (-(y i))⁻¹
    filter_upwards [eventually_ge_atTop N] with n hn
    symm
    refine Real.smoothTransition.one_of_one_le ?_
    have h1 : (-(y i))⁻¹ < n + 1 := hN.trans_le (by have : (N : ℝ) ≤ n := by exact_mod_cast hn
                                                    linarith)
    have h2 : 0 < -(y i) := by linarith
    rw [inv_lt_iff_one_lt_mul₀ h2] at h1
    linarith
  · rw [indicator_of_notMem hy]
    refine tendsto_const_nhds.congr fun n => ?_
    symm
    refine Real.smoothTransition.zero_of_nonpos ?_
    have : 0 ≤ y i := not_lt.1 hy
    have : 0 ≤ (n + 1 : ℝ) * y i := by positivity
    linarith

private theorem hc_partial (n : ℕ) (j : Fin 3) (y : E 3) :
    partialDeriv j (hc i n) y = if j = i then -(n + 1 : ℝ) * deriv Real.smoothTransition
        (-((n + 1 : ℝ) * y i)) else 0 := by
  have h1 : HasFDerivAt (fun y : E 3 => -((n + 1 : ℝ) * y i))
      (-((n + 1 : ℝ) • (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ))) y :=
    (((EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).hasFDerivAt).const_mul _).neg
  have h2 := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
      (-((n + 1 : ℝ) * y i))).hasDerivAt.comp_hasFDerivAt y h1
  rw [partialDeriv, show hc i n = Real.smoothTransition ∘ fun y : E 3 =>
      -((n + 1 : ℝ) * y i) from rfl, h2.fderiv]
  by_cases hj : j = i
  · subst hj; simp; ring
  · simp [hj, Ne.symm hj]

private theorem deriv_st_bdd : ∃ B, 0 ≤ B ∧ ∀ s, |deriv Real.smoothTransition s| ≤ B := by
  have hc : Continuous (deriv Real.smoothTransition) :=
      Real.smoothTransition.contDiff.continuous_deriv (n := 1) le_rfl
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hc.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun s => ?_⟩
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · exact (hB s hs).trans (le_max_left _ _)
  · have : deriv Real.smoothTransition s = 0 := by
      rcases not_and_or.1 hs with h | h
      · have : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds (not_le.1 h)] with x hx
              using Real.smoothTransition.zero_of_nonpos (le_of_lt hx)
        rw [this.deriv_eq]; simp
      · have : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds (not_le.1 h)] with x hx
              using Real.smoothTransition.one_of_one_le (le_of_lt hx)
        rw [this.deriv_eq]; simp
    rw [this, abs_zero]; exact le_max_right _ _

private theorem deriv_st_zero {s : ℝ} (hs : s ∉ Icc (0 : ℝ) 1) : deriv Real.smoothTransition s =
    0 := by
  rcases not_and_or.1 hs with h | h
  · have : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds (not_le.1 h)] with x hx
          using Real.smoothTransition.zero_of_nonpos (le_of_lt hx)
    rw [this.deriv_eq]; simp
  · have : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds (not_le.1 h)] with x hx using Real.smoothTransition.one_of_one_le
          (le_of_lt hx)
    rw [this.deriv_eq]; simp

/-- The integral of a partial derivative over the half-space vanishes. -/
private theorem half_zero {f : E 3 → ℝ} (hf : f ∈ Tst 3) {j : Fin 3} (h : j ≠ i ∨ ∀ y : E 3, y i =
    0 → f y =
    0) :
    ∫ y in Hs i, partialDeriv j f y = 0 := by
  have hpf := partial_tst hf j
  have hint : Integrable (partialDeriv j f) :=
      hpf.1.continuous.integrable_of_hasCompactSupport hpf.2
  have h1 : Tendsto (fun n => ∫ y, hc i n y * partialDeriv j f y) atTop
      (𝓝 (∫ y in Hs i, partialDeriv j f y)) := by
    have e : ∫ y in Hs i, partialDeriv j f y = ∫ y, (Hs i).indicator (fun _ => (1 : ℝ)) y *
        partialDeriv j f y := by
      rw [← integral_indicator (Hs_open i).measurableSet]
      refine integral_congr_ae (.of_forall fun y => ?_)
      by_cases hy : y ∈ Hs i <;> simp [hy]
    rw [e]
    refine tendsto_integral_of_dominated_convergence (fun y => ‖partialDeriv j f y‖)
      (fun n => ((hc_smooth n).continuous.mul hpf.1.continuous).aestronglyMeasurable) hint.norm
      (fun n => .of_forall fun y => ?_) (.of_forall fun y => (hc_tendsto y).mul_const _)
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hc_le n y) (norm_nonneg _)).trans_eq (one_mul _)
  have h2 : ∀ n, ∫ y, hc i n y * partialDeriv j f y = -∫ y, partialDeriv j (hc i n) y * f y := by
    intro n
    have hs : (fun y => hc i n y * f y) ∈ Tst 3 := ⟨(hc_smooth n).mul hf.1, hf.2.mul_left⟩
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
      (fun x _ => (hc_smooth n).differentiable (by simp) x) (fun x _ => hf.1.differentiable (by
          simp) x)
    · refine Continuous.integrable_of_hasCompactSupport ?_ hf.2.mul_left
      exact (((hc_smooth n).continuous_fderiv (by simp)).clm_apply continuous_const).mul
          hf.1.continuous
    · exact ((hc_smooth n).continuous.mul hpf.1.continuous).integrable_of_hasCompactSupport
        hpf.2.mul_left
    · exact hs.1.continuous.integrable_of_hasCompactSupport hs.2
  refine tendsto_nhds_unique h1 ?_
  simp only [h2]
  rcases h with h | h
  · have : ∀ n, ∫ y, partialDeriv j (hc i n) y * f y = 0 := fun n => by
      simp [hc_partial, h]
    simp only [this, neg_zero]
    exact tendsto_const_nhds
  · by_cases hj : j = i
    swap
    · have : ∀ n, ∫ y, partialDeriv j (hc i n) y * f y = 0 := fun n => by
        simp [hc_partial, hj]
      simp only [this, neg_zero]
      exact tendsto_const_nhds
    subst hj
    obtain ⟨B, hB0, hB⟩ := deriv_st_bdd
    obtain ⟨L, hL⟩ := gr_bdd hf
    have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
    have hfl : ∀ y, |f y| ≤ L * |y j| := by
      intro y
      let y₀ : E 3 := y - (y j) • EuclideanSpace.single j (1 : ℝ)
      have hy₀ : f y₀ = 0 := h y₀ (by simp [y₀])
      have hl : LipschitzWith (Real.toNNReal L) f := by
        refine lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ) (hf.1.differentiable (by simp)) fun x =>
            ?_
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hL0]
        refine ContinuousLinearMap.opNorm_le_bound _ hL0 fun w => ?_
        rw [← inner_gr]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hL x) (norm_nonneg _))
      have h3 := hl.dist_le_mul y y₀
      rw [Real.dist_eq, hy₀, sub_zero, Real.coe_toNNReal _ hL0, dist_eq_norm] at h3
      refine h3.trans (le_of_eq ?_)
      simp [y₀, norm_smul]
    have h4 : Tendsto (fun n => ∫ y, partialDeriv j (hc j n) y * f y) atTop
        (𝓝 (∫ _y : E 3, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence ((tsupport f).indicator fun _ => B * L)
          (fun n => ?_) ?_
        (fun n => .of_forall fun y => ?_) (.of_forall fun y => ?_)
      · exact ((((hc_smooth n).continuous_fderiv (by simp)).clm_apply continuous_const).mul
          hf.1.continuous).aestronglyMeasurable
      · exact (integrable_indicator_iff hf.2.measurableSet).2
          (integrableOn_const hf.2.measure_lt_top.ne)
      · by_cases hy : y ∈ tsupport f
        · rw [indicator_of_mem hy, hc_partial, ite_eq_left rfl]
          by_cases hs : -((n + 1 : ℝ) * y j) ∈ Icc (0 : ℝ) 1
          · have h5 : (n + 1 : ℝ) * |y j| ≤ 1 := by
              rw [← abs_of_nonneg (show (0 : ℝ) ≤ n + 1 by positivity), ← abs_mul, ← abs_neg,
                  abs_of_nonneg hs.1]
              exact hs.2
            rw [norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg (show (0 : ℝ) ≤ n + 1 by
                positivity)]
            calc _ ≤ (n + 1 : ℝ) * B * (L * |y j|) := by
                  refine mul_le_mul (mul_le_mul_of_nonneg_left (hB _) (by positivity)) (hfl y)
                      (norm_nonneg _) (by positivity)
              _ = B * L * ((n + 1 : ℝ) * |y j|) := by ring
              _ ≤ B * L * 1 := mul_le_mul_of_nonneg_left h5 (by positivity)
              _ = _ := mul_one _
          · rw [deriv_st_zero hs, mul_zero, zero_mul, norm_zero]; positivity
        · rw [indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport hy]; simp
      · by_cases hy : y j = 0
        · simp [h y hy]
        · refine tendsto_const_nhds.congr' ?_
          obtain ⟨N, hN⟩ := exists_nat_gt |y j|⁻¹
          filter_upwards [eventually_ge_atTop N] with n hn
          symm
          rw [hc_partial, ite_eq_left rfl, deriv_st_zero ?_, mul_zero, zero_mul]
          rintro ⟨h6, h7⟩
          have h8 : 0 < |y j| := abs_pos.2 hy
          have h9 : |y j|⁻¹ < n + 1 := hN.trans_le (by have : (N : ℝ) ≤ n := by exact_mod_cast hn
                                                       linarith)
          rw [inv_lt_iff_one_lt_mul₀ h8] at h9
          have h10 : -((n + 1 : ℝ) * y j) = (n + 1 : ℝ) * |y j| := by
            rw [← abs_of_nonneg h6, abs_neg, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ n + 1 by
                positivity)]
          linarith
    simpa using h4.neg

/-- Integration by parts on the half-space. -/
private theorem half_ibp {x : HL (Hs i) × VL (Hs i)} (hx : x ∈ Vs (Hs i)) {η : E 3 → ℝ}
    (hη : η ∈ Tst 3)
    {j : Fin 3}
    (h : j ≠ i ∨ ∀ y : E 3, y i = 0 → η y = 0) :
    ∫ y in Hs i, x.1 y * partialDeriv j η y = -∫ y in Hs i, x.2 y j * η y := by
  let b : E 3 := EuclideanSpace.single j (1 : ℝ)
  have m1 := tst_memLp (Hs i) (partial_tst hη j) 2
  have m2 := tst_memLp (Hs i) hη 2
  have m3 : MemLp (fun y => η y • b) 2 (volume.restrict (Hs i)) :=
    (ContinuousLinearMap.toSpanSingleton ℝ b).comp_memLp' m2
  have e1 : ∀ u : HL (Hs i), ∫ y in Hs i, u y * partialDeriv j η y = ⟪u, m1.toLp _⟫ := fun u =>
    (inner_HL (ae_eq_refl _) (MemLp.coeFn_toLp m1)).symm
  have e2 : ∀ p : VL (Hs i), ∫ y in Hs i, p y j * η y = ⟪p, m3.toLp _⟫ := fun p => by
    rw [inner_VL (ae_eq_refl _) (MemLp.coeFn_toLp m3)]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [b, inner_smul_right]
    rw [real_inner_comm, EuclideanSpace.inner_single_left]
    simp [mul_comm]
  rw [e1, e2]
  refine Vs_induct (P := fun x => ⟪x.1, m1.toLp _⟫ = -⟪x.2, m3.toLp _⟫) (isClosed_eq (by fun_prop)
      (by fun_prop))
    (fun v => ?_) hx
  rw [← e1, ← e2]
  have hvη : (fun y => v.1 y * η y) ∈ Tst 3 := ⟨v.2.1.mul hη.1, hη.2.mul_left⟩
  have h0 := half_zero (i := i) hvη (j := j) (h.imp id fun h y hy => by simp [h y hy])
  have i1 : Integrable (fun y => v.1 y * partialDeriv j η y) (volume.restrict (Hs i)) :=
    ((v.2.1.continuous.mul (partial_tst hη j).1.continuous).integrable_of_hasCompactSupport
        (partial_tst hη j).2.mul_left).restrict
  have i2 : Integrable (fun y => partialDeriv j v.1 y * η y) (volume.restrict (Hs i)) :=
    (((partial_tst v.2 j).1.continuous.mul hη.1.continuous).integrable_of_hasCompactSupport
        hη.2.mul_left).restrict
  have h3 : ∀ y, partialDeriv j (fun y => v.1 y * η y) y = v.1 y * partialDeriv j η y +
      partialDeriv j v.1 y * η y := fun y => by
    have := (v.2.1.differentiable (by simp) y).hasFDerivAt.mul
        (hη.1.differentiable (by simp) y).hasFDerivAt
    rw [partialDeriv, show (fun y => v.1 y * η y) = v.1 * η from rfl, this.fderiv]
    simp [partialDeriv, mul_comm]
  simp only [h3] at h0
  rw [integral_add i1 i2] at h0
  have h4 : ∫ y in Hs i, (jet (Hs i) v).1 y * partialDeriv j η y = ∫ y in Hs i, v.1 y *
      partialDeriv j η y :=
    integral_congr_ae (by filter_upwards [jet_fst (Ω := Hs i) v] with y hy; rw [hy])
  have h5 : ∫ y in Hs i, (jet (Hs i) v).2 y j * η y = ∫ y in Hs i, partialDeriv j v.1 y * η y :=
    integral_congr_ae (by filter_upwards [jet_snd (Ω := Hs i) v] with y hy; rw [hy]; rfl)
  rw [h4, h5]
  linarith

end

/-! ### An anisotropic Sobolev inequality on `ℝ³` -/

section

open MeasureTheory Set Filter Metric
open scoped Topology NNReal RealInnerProductSpace ContDiff ENNReal FourierTransform SchwartzMap
    LineDeriv
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

/-- A test function as a complex Schwartz function. -/
private noncomputable def sw {v : E 3 → ℝ} (hv : v ∈ Tst 3) : 𝓢(E 3, ℂ) :=
  (show HasCompactSupport fun x => (v x : ℂ) from hv.2.comp_left (g := fun r : ℝ => (r : ℂ)) (by
      simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hv.1)

private theorem sw_apply {v : E 3 → ℝ} (hv : v ∈ Tst 3) (x : E 3) : sw hv x = (v x : ℂ) := rfl

private theorem sw_deriv {v : E 3 → ℝ} (hv : v ∈ Tst 3) (j : Fin 3) :
    ∂_{(EuclideanSpace.single j (1 : ℝ) : E 3)} (sw hv) = sw (partial_tst hv j) := by
  ext x
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, sw_apply]
  have h1 : HasFDerivAt (fun x => (v x : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ v x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (hv.1.differentiable (by simp) x).hasFDerivAt
  have h2 : (sw hv : E 3 → ℂ) = fun x => (v x : ℂ) := rfl
  rw [h2, h1.fderiv]
  rfl

private theorem sw_plancherel {v : E 3 → ℝ} (hv : v ∈ Tst 3) : ∫ ξ, ‖𝓕 (sw hv) ξ‖ ^ 2 = ∫ x,
    v x ^ 2 := by
  rw [SchwartzMap.integral_norm_sq_fourier]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp [sw_apply]

private theorem sw_fourier_deriv {v : E 3 → ℝ} (hv : v ∈ Tst 3) (j : Fin 3) (ξ : E 3) :
    ‖𝓕 (sw (partial_tst hv j)) ξ‖ ^ 2 = (2 * Real.pi) ^ 2 * ξ j ^ 2 * ‖𝓕 (sw hv) ξ‖ ^ 2 := by
  have hg : (fun x : E 3 => inner ℝ x (EuclideanSpace.single j (1 : ℝ))).HasTemperateGrowth :=
      by fun_prop
  rw [← sw_deriv hv j, SchwartzMap.fourier_lineDerivOp_eq, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply hg, norm_smul, norm_smul, mul_pow, mul_pow]
  have h1 : ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
    simp [abs_of_pos Real.pi_pos]
  have h2 : inner ℝ ξ (EuclideanSpace.single j (1 : ℝ)) = ξ j := by
    rw [real_inner_comm, EuclideanSpace.inner_single_left]; simp
  rw [h1, h2, Real.norm_eq_abs, sq_abs]
  ring

private theorem weight_le (x : Fin 3 → ℝ) (hx : ∀ j, 0 ≤ x j) (i : Fin 3) :
    (∏ j, (1 + x j)) ^ 2 ≤ ((1 + ∑ j, x j) * (1 + ∑ k ∈ Finset.univ.erase i, x k)) ^ 3 := by
  set A := 1 + ∑ j, x j
  set B := 1 + ∑ k ∈ Finset.univ.erase i, x k with hB
  have hB1 : 1 ≤ B :=
      by rw [hB]; linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ.erase i) => hx k]
  have hAB : A = B + x i := by
    rw [hB, add_assoc, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have h1 : ∏ j, (1 + x j) ≤ (1 + x i) * B ^ 2 := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith [hx i])
    calc ∏ k ∈ Finset.univ.erase i, (1 + x k) ≤ ∏ _k ∈ Finset.univ.erase i, B := by
          refine Finset.prod_le_prod₀ (fun k _ => by linarith [hx k]) fun k hk => ?_
          rw [hB]
          exact add_le_add le_rfl (Finset.single_le_sum (fun k _ => hx k) hk)
      _ = B ^ 2 := by simp
  have h0 : 0 ≤ ∏ j, (1 + x j) := Finset.prod_nonneg fun j _ => by linarith [hx j]
  have hA : 1 + x i ≤ A := by linarith
  have hA0 : 0 ≤ 1 + x i := by linarith [hx i]
  have hBA : B ≤ A := by linarith [hx i]
  have hB0 : 0 ≤ B := by linarith
  calc _ ≤ ((1 + x i) * B ^ 2) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = (1 + x i) ^ 2 * B * B ^ 3 := by ring
    _ ≤ A ^ 2 * A * B ^ 3 := by gcongr
    _ = _ := by ring

private theorem weight_int : Integrable fun ξ : E 3 => ∏ j, (1 + (ξ j) ^ 2) ^ (-(4 / 3) / 2 : ℝ) :=
    by
  have h1 : Integrable fun t : ℝ => (1 + t ^ 2) ^ (-(4 / 3) / 2 : ℝ) := by
    have := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 4 / 3) (by norm_num)
    simpa using this
  have h2 : Integrable fun x : Fin 3 → ℝ => ∏ j, (1 + (x j) ^ 2) ^ (-(4 / 3) / 2 : ℝ) :=
    Integrable.fintype_prod (f := fun _ t => (1 + t ^ 2) ^ (-(4 / 3) / 2 : ℝ)) fun _ => h1
  exact ((PiLp.volume_preserving_ofLp (Fin 3)).integrable_comp h2.aestronglyMeasurable).2 h2

private theorem sup_le_fourier {v : E 3 → ℝ} (hv : v ∈ Tst 3) (x : E 3) : |v x| ≤ ∫ ξ,
    ‖𝓕 (sw hv) ξ‖ := by
  have h1 : sw hv x = 𝓕⁻ (𝓕 (sw hv)) x := by rw [FourierTransform.fourierInv_fourier_eq]
  have h2 : |v x| = ‖sw hv x‖ := by simp [sw_apply]
  rw [h2, h1, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  exact integral_congr_ae (.of_forall fun ξ => Circle.norm_smul _ _)

/-- The anisotropic Sobolev norm. -/
private noncomputable def aN (i : Fin 3) (v : E 3 → ℝ) : ℝ :=
  (∫ x, v x ^ 2) + (∑ j, ∫ x, partialDeriv j v x ^ 2) +
    ∑ k ∈ Finset.univ.erase i, ((∫ x, partialDeriv k v x ^ 2) + ∑ j, ∫ x, partialDeriv k
        (partialDeriv j v) x ^ 2)

/-- **Anisotropic Sobolev embedding** for test functions on `ℝ³`. -/
private theorem sup_bound (i : Fin 3) : ∃ C, 0 ≤ C ∧ ∀ v ∈ Tst 3, ∀ x, |v x| ^ 2 ≤ C * aN i v := by
  set W : E 3 → ℝ := fun ξ => ∏ j, (1 + (ξ j) ^ 2) ^ (-(4 / 3) / 2 : ℝ) with hW
  have hWn : ∀ ξ, 0 ≤ W ξ := fun ξ => Finset.prod_nonneg fun j _ => Real.rpow_nonneg (by positivity)
      _
  set C₀ := ∫ ξ, W ξ
  have hC₀ : 0 ≤ C₀ := integral_nonneg hWn
  refine ⟨C₀ + 1, by positivity, fun v hv x => ?_⟩
  let S : E 3 → ℝ := fun ξ => (1 + ∑ j, (ξ j) ^ 2) * (1 + ∑ k ∈ Finset.univ.erase i, (ξ k) ^ 2)
  have hS1 : ∀ ξ, 1 ≤ S ξ := fun ξ => by
    have h1 : 0 ≤ ∑ j, (ξ j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have h2 : 0 ≤ ∑ k ∈ Finset.univ.erase i, (ξ k) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hWS : ∀ ξ, 1 ≤ W ξ * S ξ := fun ξ => by
    have h1 := weight_le (fun j => (ξ j) ^ 2) (fun j => sq_nonneg _) i
    set Q := ∏ j, (1 + (ξ j) ^ 2) with hQ
    have hQ0 : 0 < Q := Finset.prod_pos fun j _ => by positivity
    have h2 : W ξ = Q ^ (-(2 / 3) : ℝ) := by
      rw [hW, hQ, ← Real.finsetProd_rpow _ _ fun j _ => by positivity]
      norm_num
    have hS0 : 0 < S ξ := lt_of_lt_of_le one_pos (hS1 ξ)
    have h3 : Q ^ (2 / 3 : ℝ) ≤ S ξ := by
      have := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hQ0.le, ← Real.rpow_mul hS0.le]
          at this
      norm_num at this
      exact this
    rw [h2, Real.rpow_neg hQ0.le, inv_mul_eq_div, one_le_div (Real.rpow_pos_of_pos hQ0 _)]
    exact h3
  have hF := fun {u : E 3 → ℝ} (hu : u ∈ Tst 3) => (𝓕 (sw hu)).memLp 2 (volume : Measure (E 3))
      |>.integrable_norm_pow two_ne_zero
  have hpi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
  have hd : ∀ {u : E 3 → ℝ} (hu : u ∈ Tst 3) (j : Fin 3) (ξ : E 3),
      ξ j ^ 2 * ‖𝓕 (sw hu) ξ‖ ^ 2 ≤ ‖𝓕 (sw (partial_tst hu j)) ξ‖ ^ 2 := fun hu j ξ => by
    rw [sw_fourier_deriv hu j]
    have : 0 ≤ ξ j ^ 2 * ‖𝓕 (sw hu) ξ‖ ^ 2 := by positivity
    calc _ = 1 * (ξ j ^ 2 * ‖𝓕 (sw hu) ξ‖ ^ 2) := (one_mul _).symm
      _ ≤ (2 * Real.pi) ^ 2 * (ξ j ^ 2 * ‖𝓕 (sw hu) ξ‖ ^ 2) := mul_le_mul_of_nonneg_right hpi this
      _ = _ := by ring
  let M : E 3 → ℝ := fun ξ => ‖𝓕 (sw hv) ξ‖ ^ 2 + (∑ j, ‖𝓕 (sw (partial_tst hv j)) ξ‖ ^ 2) +
    ∑ k ∈ Finset.univ.erase i, (‖𝓕 (sw (partial_tst hv k)) ξ‖ ^ 2 +
      ∑ j, ‖𝓕 (sw (partial_tst (partial_tst hv j) k)) ξ‖ ^ 2)
  have iB : Integrable fun ξ => ∑ j, ‖𝓕 (sw (partial_tst hv j)) ξ‖ ^ 2 :=
      integrable_finsetSum _ fun j _ => hF _
  have iC : ∀ k, Integrable fun ξ => ∑ j, ‖𝓕 (sw (partial_tst (partial_tst hv j) k)) ξ‖ ^ 2 :=
      fun k =>
    integrable_finsetSum _ fun j _ => hF _
  have iD : ∀ k, Integrable fun ξ => ‖𝓕 (sw (partial_tst hv k)) ξ‖ ^ 2 +
      ∑ j, ‖𝓕 (sw (partial_tst (partial_tst hv j) k)) ξ‖ ^ 2 := fun k => (hF _).add (iC k)
  have iE : Integrable fun ξ => ∑ k ∈ Finset.univ.erase i, (‖𝓕 (sw (partial_tst hv k)) ξ‖ ^ 2 +
      ∑ j, ‖𝓕 (sw (partial_tst (partial_tst hv j) k)) ξ‖ ^ 2) := integrable_finsetSum _ fun k _ =>
          iD k
  have iA : Integrable fun ξ => ‖𝓕 (sw hv) ξ‖ ^ 2 + ∑ j, ‖𝓕 (sw (partial_tst hv j)) ξ‖ ^ 2 :=
      (hF hv).add iB
  have hMi : Integrable M := iA.add iE
  have hMN : ∫ ξ, M ξ = aN i v := by
    simp only [M]
    rw [integral_add iA iE, integral_add (hF hv) iB, integral_finsetSum _ fun j _ => hF _,
      integral_finsetSum _ fun k _ => iD k, aN]
    congr 1
    · congr 1
      · exact sw_plancherel hv
      · exact Finset.sum_congr rfl fun j _ => sw_plancherel _
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_add (hF _) (iC k), integral_finsetSum _ fun j _ => hF _]
      congr 1
      · exact sw_plancherel _
      · exact Finset.sum_congr rfl fun j _ => sw_plancherel _
  have hSM : ∀ ξ, S ξ * ‖𝓕 (sw hv) ξ‖ ^ 2 ≤ M ξ := fun ξ => by
    have e : S ξ * ‖𝓕 (sw hv) ξ‖ ^ 2 = ‖𝓕 (sw hv) ξ‖ ^ 2 + (∑ j, ξ j ^ 2 * ‖𝓕 (sw hv) ξ‖ ^ 2) +
        ∑ k ∈ Finset.univ.erase i, (ξ k ^ 2 * ‖𝓕 (sw hv) ξ‖ ^ 2 +
          ∑ j, ξ k ^ 2 * (ξ j ^ 2 * ‖𝓕 (sw hv) ξ‖ ^ 2)) := by
      simp only [S, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [e]
    refine add_le_add (add_le_add le_rfl (Finset.sum_le_sum fun j _ => hd hv j ξ))
        (Finset.sum_le_sum fun k _ => ?_)
    refine add_le_add (hd hv k ξ) (Finset.sum_le_sum fun j _ => ?_)
    exact (mul_le_mul_of_nonneg_left (hd hv j ξ) (sq_nonneg _)).trans (hd (partial_tst hv j) k ξ)
  set I := ∫ ξ, ‖𝓕 (sw hv) ξ‖ with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  have hN0 : 0 ≤ aN i v := by rw [← hMN]; exact integral_nonneg fun ξ => by positivity
  have hyoung : ∀ l : ℝ, 0 < l → 2 * I ≤ l * C₀ + l⁻¹ * aN i v := by
    intro l hl
    have h1 : ∫ ξ, 2 * ‖𝓕 (sw hv) ξ‖ ≤ ∫ ξ, (l * W ξ + l⁻¹ * M ξ) := by
      refine integral_mono (((𝓕 (sw hv)).integrable.norm).const_mul 2)
        ((weight_int.const_mul l).add (hMi.const_mul l⁻¹)) fun ξ => ?_
      have a1 := hWS ξ
      have a2 := hSM ξ
      have a3 := hWn ξ
      have a4 : 0 < S ξ := lt_of_lt_of_le one_pos (hS1 ξ)
      set f := ‖𝓕 (sw hv) ξ‖
      have hli : 0 < l⁻¹ := inv_pos.2 hl
      have a5 : l * W ξ + l⁻¹ * (S ξ * f ^ 2) ≥ 2 * f := by
        have b1 : (S ξ)⁻¹ ≤ W ξ := by rw [inv_le_iff_one_le_mul₀ a4]; exact a1
        have b2 : 0 ≤ (l * (S ξ)⁻¹) * (1 - l⁻¹ * S ξ * f) ^ 2 := by positivity
        have b3 : (l * (S ξ)⁻¹) * (1 - l⁻¹ * S ξ * f) ^ 2 = l * (S ξ)⁻¹ - 2 * f + l⁻¹ *
            (S ξ * f ^ 2) := by
          field_simp; ring
        have b4 := mul_le_mul_of_nonneg_left b1 hl.le
        linarith
      have a6 := mul_le_mul_of_nonneg_left a2 hli.le
      simp only
      linarith
    rw [integral_const_mul, integral_add (weight_int.const_mul l) (hMi.const_mul l⁻¹),
        integral_const_mul,
      integral_const_mul, hMN] at h1
    exact h1
  have hIN : I ^ 2 ≤ (C₀ + 1) * aN i v := by
    rcases hI0.eq_or_lt with h0 | h0
    · rw [← h0, zero_pow two_ne_zero]; positivity
    · have h1 := hyoung (I / (C₀ + 1)) (by positivity)
      have h2 : I / (C₀ + 1) * C₀ ≤ I := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        linarith
      rw [inv_div] at h1
      have h3 : I ≤ (C₀ + 1) / I * aN i v := by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ h0] at h3
      rw [sq]; exact h3
  exact (pow_le_pow_left₀ (abs_nonneg _) (sup_le_fourier hv x) 2).trans hIN

end

/-! ### Continuous representatives -/

section

open MeasureTheory Set Filter Metric
open scoped Topology NNReal RealInnerProductSpace ContDiff ENNReal Convolution
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.PDE.WeakMollification

private theorem partial_sub {f g : E 3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (j : Fin 3) :
    partialDeriv j (f - g) = partialDeriv j f - partialDeriv j g := by
  ext x
  rw [partialDeriv, fderiv_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

private theorem sq_diff_le {a b u : E 3 → ℝ} (ha : MemLp (a - u) 2 volume)
    (hb : MemLp (b - u) 2 volume) :
    ∫ x, (a - b) x ^ 2 ≤ 2 * (∫ x, (a x - u x) ^ 2) + 2 * ∫ x, (b x - u x) ^ 2 := by
  have i1 := ha.integrable_sq
  have i2 := hb.integrable_sq
  have e : ∀ x, (a - b) x ^ 2 ≤ 2 * (a - u) x ^ 2 + 2 * (b - u) x ^ 2 := fun x => by
    simp only [Pi.sub_apply]
    linarith [sq_nonneg ((a x - u x) + (b x - u x))]
  have := integral_mono_of_nonneg (.of_forall fun x => sq_nonneg _)
      ((i1.const_mul 2).add (i2.const_mul 2))
    (.of_forall e)
  rw [integral_add' (i1.const_mul 2) (i2.const_mul 2), integral_const_mul, integral_const_mul]
      at this
  exact this

/-- `L²` convergence in terms of the integral of the square. -/
private theorem sq_tendsto {f : ℕ → E 3 → ℝ} {u : E 3 → ℝ}
    (h : Tendsto (fun n => eLpNorm (f n - u) 2 volume) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, MemLp (f n - u) 2 volume) ∧ Tendsto (fun n => ∫ x, (f n x - u x) ^ 2) atTop
        (𝓝 0) := by
  have h0 : ∀ᶠ n in atTop, MemLp (f n - u) 2 volume :=
    (h.eventually (gt_mem_nhds ENNReal.zero_lt_top)).mono fun n hn => hn
  refine ⟨h0, ?_⟩
  have h1 : Tendsto (fun n => (eLpNorm (f n - u) 2 volume).toReal ^ 2) atTop (𝓝 0) := by
    have := ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h).pow 2
    simpa using this
  refine h1.congr' ?_
  filter_upwards [h0] with n hn
  rw [← Lp.norm_toLp _ hn, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp hn] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]; rfl

/-- Uniform limits of test functions that are Cauchy in the anisotropic norm. -/
private theorem cont_of_cauchy (i : Fin 3) {f : ℕ → E 3 → ℝ} (hf : ∀ n, f n ∈ Tst 3) {W : E 3 → ℝ}
    (hW : Tendsto (fun n => eLpNorm (f n - W) 2 volume) atTop (𝓝 0)) {Q : ℕ → ℝ}
        (hQ : Tendsto Q atTop (𝓝 0))
    (hN : ∀ᶠ N in atTop, ∀ n ≥ N, ∀ m ≥ N, aN i (f n - f m) ≤ 2 * Q n + 2 * Q m) :
    ∃ g : E 3 → ℝ, Continuous g ∧ W =ᵐ[volume] g := by
  obtain ⟨C, hC, hsup⟩ := sup_bound i
  have hunif : UniformCauchySeqOn f atTop univ := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    have hε' : 0 < ε ^ 2 / (4 * (C + 1)) := by positivity
    obtain ⟨N, hN1, hN2⟩ :=
        (hN.and (eventually_forall_ge_atTop.2 (hQ.eventually (gt_mem_nhds hε')))).exists
    refine ⟨N, fun m hm n hn x _ => ?_⟩
    have h1 := hsup _ ((Tst 3).sub_mem (hf m) (hf n)) x
    have h2 := hN1 m hm n hn
    have h3 := hN2 m hm
    have h4 := hN2 n hn
    rw [Real.dist_eq]
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    have h5 : aN i (f m - f n) < ε ^ 2 / (C + 1) := by
      have : ε ^ 2 / (C + 1) = 4 * (ε ^ 2 / (4 * (C + 1))) := by field_simp
      linarith
    have h6 : C * aN i (f m - f n) ≤ C * (ε ^ 2 / (C + 1)) := mul_le_mul_of_nonneg_left h5.le hC
    have h7 : C * (ε ^ 2 / (C + 1)) < ε ^ 2 := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      linarith [sq_pos_of_pos hε]
    exact (h1.trans h6).trans_lt h7
  have hpt : ∀ x, ∃ y, Tendsto (fun n => f n x) atTop (𝓝 y) := fun x =>
    cauchySeq_tendsto_of_complete (hunif.cauchySeq (mem_univ x))
  choose g hg using hpt
  have hgu : TendstoUniformlyOn f g atTop univ := hunif.tendstoUniformlyOn_of_tendsto fun x _ =>
      hg x
  have hgc : Continuous g :=
    (tendstoUniformlyOn_univ.1 hgu).continuous (.of_forall fun n => (hf n).1.continuous)
  refine ⟨g, hgc, ?_⟩
  have h1 : TendstoInMeasure volume f atTop W :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) hW
  obtain ⟨ns, hns, hae⟩ := h1.exists_seq_tendsto_ae
  filter_upwards [hae] with x hx
  exact tendsto_nhds_unique hx ((hg x).comp hns.tendsto_atTop)

/-- Mollification at scale `1 / (n + 2)`. -/
private noncomputable def mo (ψ : E 3 → ℝ) (f : E 3 → ℝ) (n : ℕ) : E 3 → ℝ :=
  f ⋆[ContinuousLinearMap.lsmul ℝ ℝ] inward_kernel ψ ((n : ℝ) + 2)⁻¹

/-- The mean-square error of the mollification. -/
private noncomputable def er (ψ f : E 3 → ℝ) (n : ℕ) : ℝ := ∫ x, (mo ψ f n x - f x) ^ 2

/-- The mollification kernels are smooth and compactly supported. -/
private theorem ik_props {ψ : E 3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψn : ∀ y, 0 ≤
    ψ y)
    (hψ1 : ∫ y, ψ y = 1) (n : ℕ) : ContDiff ℝ ∞ (inward_kernel ψ ((n : ℝ) + 2)⁻¹) ∧
      HasCompactSupport (inward_kernel ψ ((n : ℝ) + 2)⁻¹) := by
  have h := inward_kernel_properties hψ hψc hψn hψ1 (scale_sequence.1 n).1
  exact ⟨h.1, h.2.1⟩

private theorem mo_tendsto {ψ : E 3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψn : ∀ y, 0 ≤
    ψ y)
    (hψ1 : ∫ y, ψ y = 1) (hψs : tsupport ψ ⊆ ball 0 1) {f : E 3 → ℝ} (hf : MemLp f 2 volume) :
    Tendsto (fun n => eLpNorm (mo ψ f n - f) 2 volume) atTop (𝓝 0) := by
  have h := smooth_tendsto one_le_two (by norm_num) hf hψ hψc hψn hψ1 hψs
  have h2 := h.comp scale_sequence.2
  exact h2

private theorem mo_partial {ψ : E 3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψn : ∀ y, 0 ≤
    ψ y)
    (hψ1 : ∫ y, ψ y = 1) {u g : E 3 → ℝ} {j : Fin 3} (hu : MemLp u 2 volume)
    (hw : IsWeakPartialDerivOn univ j u g) (n : ℕ) : partialDeriv j (mo ψ u n) = mo ψ g n := by
  obtain ⟨h1, h2⟩ := ik_props hψ hψc hψn hψ1 n
  have hu' : MemLp u 2 (volume.restrict univ) := by rw [Measure.restrict_univ]; exact hu
  ext x
  have h3 := partial_moll (x := x) isOpen_univ hu' hw h1 h2 (subset_univ _)
  rw [indicator_univ, indicator_univ] at h3
  exact h3

private theorem mo_props : ∃ ψ : E 3 → ℝ, (∀ f, MemLp f 2 volume → ∀ n, ContDiff ℝ ∞ (mo ψ f n)) ∧
    (∀ f, HasCompactSupport f → ∀ n, HasCompactSupport (mo ψ f n)) ∧
    (∀ f, MemLp f 2 volume → Tendsto (fun n => eLpNorm (mo ψ f n - f) 2 volume) atTop (𝓝 0)) ∧
    ∀ u g j, MemLp u 2 volume → IsWeakPartialDerivOn univ j u g → ∀ n, partialDeriv j (mo ψ u n) =
        mo ψ g n := by
  obtain ⟨ψ, hψ, hψc, hψn, hψ1, hψs⟩ := unit_mass_in_ball (0 : E 3) one_pos
  refine ⟨ψ, fun f hf n => ?_, fun f hf n => ?_, fun f hf => mo_tendsto hψ hψc hψn hψ1 hψs hf,
    fun u g j hu hw n => mo_partial hψ hψc hψn hψ1 hu hw n⟩
  · obtain ⟨h1, h2⟩ := ik_props hψ hψc hψn hψ1 n
    exact h2.contDiff_convolution_right _ (hf.locallyIntegrable one_le_two) h1
  · obtain ⟨h1, h2⟩ := ik_props hψ hψc hψn hψ1 n
    exact hf.convolution _ h2

private theorem mo_diff {ψ u : E 3 → ℝ} (h : Tendsto (fun n => eLpNorm (mo ψ u n - u) 2 volume)
    atTop
    (𝓝 0)) :
    ∀ᶠ N in atTop, ∀ n ≥ N, ∀ m ≥ N, ∫ x, (mo ψ u n - mo ψ u m) x ^ 2 ≤ 2 * er ψ u n + 2 *
        er ψ u m := by
  obtain ⟨N₀, hN₀⟩ := (sq_tendsto h).1.exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop N₀] with N hN n hn m hm
  exact sq_diff_le (hN₀ n (hN.trans hn)) (hN₀ m (hN.trans hm))

/-- The anisotropic norm of a difference in terms of the derivatives. -/
private theorem aN_eq (i : Fin 3) {f g : E 3 → ℝ} (hf : f ∈ Tst 3) (hg : g ∈ Tst 3) :
    aN i (f - g) = (∫ x, (f - g) x ^ 2) + (∑ j, ∫ x, (partialDeriv j f - partialDeriv j g) x ^ 2) +
      ∑ k ∈ Finset.univ.erase i, ((∫ x, (partialDeriv k f - partialDeriv k g) x ^ 2) +
        ∑ j, ∫ x, (partialDeriv k (partialDeriv j f) - partialDeriv k (partialDeriv j g)) x ^ 2) :=
            by
  have e1 : ∀ j, partialDeriv j (f - g) = partialDeriv j f - partialDeriv j g :=
      partial_sub hf.1 hg.1
  have e2 : ∀ k j, partialDeriv k (partialDeriv j f - partialDeriv j g) =
      partialDeriv k (partialDeriv j f) - partialDeriv k (partialDeriv j g) := fun k j =>
    partial_sub (partial_tst hf j).1 (partial_tst hg j).1 k
  simp only [aN, e1, e2]

/-- Functions with enough tangential regularity have continuous representatives. -/
private theorem cont_rep (i : Fin 3) {W : E 3 → ℝ} {W₁ : Fin 3 → E 3 → ℝ} {W₂ : Fin 3 → Fin 3 →
    E 3 → ℝ}
    (hWc : HasCompactSupport W) (hW : MemLp W 2 volume) (h₁ : ∀ j, MemLp (W₁ j) 2 volume)
    (h₂ : ∀ k ∈ Finset.univ.erase i, ∀ j, MemLp (W₂ k j) 2 volume)
    (hw₁ : ∀ j, IsWeakPartialDerivOn univ j W (W₁ j))
    (hw₂ : ∀ k ∈ Finset.univ.erase i, ∀ j, IsWeakPartialDerivOn univ k (W₁ j) (W₂ k j)) :
    ∃ g : E 3 → ℝ, Continuous g ∧ W =ᵐ[volume] g := by
  obtain ⟨ψ, p1, p2, p3, p4⟩ := mo_props
  have hf : ∀ n, mo ψ W n ∈ Tst 3 := fun n => ⟨p1 W hW n, p2 W hWc n⟩
  have hT : ∀ {f : E 3 → ℝ}, MemLp f 2 volume → Tendsto (er ψ f) atTop (𝓝 0) :=
      fun hf => (sq_tendsto (p3 _ hf)).2
  refine cont_of_cauchy i hf (p3 W hW) (Q := fun n => er ψ W n + (∑ j, er ψ (W₁ j) n) +
    ∑ k ∈ Finset.univ.erase i, (er ψ (W₁ k) n + ∑ j, er ψ (W₂ k j) n)) ?_ ?_
  · have := ((hT hW).add (tendsto_finsetSum Finset.univ fun j _ => hT (h₁ j))).add
      (tendsto_finsetSum (Finset.univ.erase i) fun k hk => (hT (h₁ k)).add
        (tendsto_finsetSum Finset.univ fun j _ => hT (h₂ k hk j)))
    simp only [Finset.sum_const_zero, add_zero] at this
    exact this
  · have b2 := eventually_all.2 fun j => mo_diff (p3 _ (h₁ j))
    have b3 := (Finset.eventually_all (Finset.univ.erase i)).2 fun k hk =>
      eventually_all.2 fun j => mo_diff (p3 _ (h₂ k hk j))
    filter_upwards [mo_diff (p3 W hW), b2, b3] with N c1 c2 c3 n hn m hm
    have a1 := c1 n hn m hm
    have a2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => c2 j n hn m hm
    have a3 := Finset.sum_le_sum fun k (hk : k ∈ Finset.univ.erase i) =>
      add_le_add (c2 k n hn m hm) (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
          c3 k hk j n hn m hm)
    have d₂ : ∀ n, ∀ k ∈ Finset.univ.erase i, ∀ j, partialDeriv k (mo ψ (W₁ j) n) =
        mo ψ (W₂ k j) n :=
      fun n k hk j => p4 _ _ _ (h₁ j) (hw₂ k hk j) n
    have a4 : aN i (mo ψ W n - mo ψ W m) = (∫ x, (mo ψ W n - mo ψ W m) x ^ 2) +
        (∑ j, ∫ x, (mo ψ (W₁ j) n - mo ψ (W₁ j) m) x ^ 2) + ∑ k ∈ Finset.univ.erase i,
          ((∫ x, (mo ψ (W₁ k) n - mo ψ (W₁ k) m) x ^ 2) + ∑ j, ∫ x,
              (mo ψ (W₂ k j) n - mo ψ (W₂ k j) m) x ^ 2) := by
      rw [aN_eq i (hf n) (hf m)]
      simp only [p4 _ _ _ hW (hw₁ _)]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [d₂ n k hk, d₂ m k hk]
    rw [a4]
    refine (add_le_add (add_le_add a1 a2) a3).trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring

end

/-! ### Reflection across a flat boundary -/

section

open MeasureTheory Set Filter Metric
open scoped Topology NNReal RealInnerProductSpace ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)

/-- Reflection of the `i`-th coordinate. -/
private noncomputable def reflI (i : Fin 3) : E 3 ≃ₗᵢ[ℝ] E 3 :=
  LinearIsometryEquiv.piLpCongrRight 2 fun j => if j = i then LinearIsometryEquiv.neg ℝ
      else LinearIsometryEquiv.refl ℝ ℝ

private theorem reflI_apply (i j : Fin 3) (y : E 3) : reflI i y j = if j = i then - y j else y j :=
    by
  simp only [reflI, LinearIsometryEquiv.piLpCongrRight_apply]
  by_cases h : j = i <;> simp [h]

private theorem reflI_reflI (i : Fin 3) (y : E 3) : reflI i (reflI i y) = y := by
  ext j
  rw [reflI_apply, reflI_apply]
  by_cases h : j = i <;> simp [h]

private theorem reflI_mp (i : Fin 3) : MeasurePreserving (reflI i) volume volume :=
    (reflI i).measurePreserving

/-- The sign of a partial derivative under the reflection. -/
private def sgn (i j : Fin 3) : ℝ := if j = i then -1 else 1

private theorem partial_reflI (i j : Fin 3) {ψ : E 3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (y : E 3) :
    partialDeriv j (fun y => ψ (reflI i y)) y = sgn i j * partialDeriv j ψ (reflI i y) := by
  have h1 : HasFDerivAt (fun y => ψ (reflI i y)) ((fderiv ℝ ψ (reflI i y)).comp
      ((reflI i).toContinuousLinearEquiv : E 3 →L[ℝ] E 3)) y :=
    (hψ.differentiable (by simp) _).hasFDerivAt.comp y (reflI i).toContinuousLinearEquiv.hasFDerivAt
  have h2 : reflI i (EuclideanSpace.single j (1 : ℝ)) = sgn i j • EuclideanSpace.single j (1 : ℝ) :=
      by
    ext l
    rw [reflI_apply, sgn]
    by_cases hj : j = i
    · subst hj
      by_cases hl : l = j <;> simp [hl]
    · by_cases hl : l = i
      · subst hl; simp [hj, Ne.symm hj]
      · simp [hl, hj]
  rw [partialDeriv, h1.fderiv]
  change fderiv ℝ ψ (reflI i y) (reflI i (EuclideanSpace.single j 1)) = _
  rw [h2, map_smul]; rfl

/-- Reflection of a function on the half-space, with a sign. -/
private noncomputable def rf (i : Fin 3) (s : ℝ) (f : E 3 → ℝ) (y : E 3) : ℝ :=
  (Hs i).indicator f y + s * (Hs i).indicator f (reflI i y)

variable {i : Fin 3}

private theorem rf_memLp (s : ℝ) {f : E 3 → ℝ} (hf : MemLp f 2 (volume.restrict (Hs i))) : MemLp
    (rf i s f)
    2 volume := by
  have h1 : MemLp ((Hs i).indicator f) 2 volume :=
    (memLp_indicator_iff_restrict (Hs_open i).measurableSet.nullMeasurableSet).2 hf
  exact h1.add ((h1.comp_measurePreserving (reflI_mp i)).const_mul s)

private theorem tst_reflI {ψ : E 3 → ℝ} (hψ : ψ ∈ Tst 3) : (fun y => ψ (reflI i y)) ∈ Tst 3 :=
  ⟨hψ.1.comp (reflI i).toContinuousLinearEquiv.contDiff, hψ.2.comp_homeomorph
      (reflI i).toHomeomorph⟩

private theorem rf_pair (s : ℝ) {f : E 3 → ℝ} (hf : MemLp f 2 (volume.restrict (Hs i))) {ψ : E 3 →
    ℝ}
    (hψ : ψ ∈ Tst 3) :
    ∫ y, rf i s f y * ψ y = ∫ y in Hs i, f y * (ψ y + s * ψ (reflI i y)) := by
  have h1 : MemLp ((Hs i).indicator f) 2 volume :=
    (memLp_indicator_iff_restrict (Hs_open i).measurableSet.nullMeasurableSet).2 hf
  have hψ2 : MemLp ψ 2 volume := hψ.1.continuous.memLp_of_hasCompactSupport hψ.2
  have hψr := tst_reflI (i := i) hψ
  have hψr2 : MemLp (fun y => ψ (reflI i y)) 2 volume :=
      hψr.1.continuous.memLp_of_hasCompactSupport hψr.2
  have i1 : Integrable (fun y => (Hs i).indicator f y * ψ y) := h1.integrable_mul hψ2
  have i2 : Integrable (fun y => (Hs i).indicator f y * ψ (reflI i y)) := h1.integrable_mul hψr2
  have e2 : ∫ y, (Hs i).indicator f (reflI i y) * ψ y = ∫ y, (Hs i).indicator f y * ψ (reflI i y) :=
      by
    rw [← (reflI_mp i).integral_comp (reflI i).toHomeomorph.measurableEmbedding]
    simp only [reflI_reflI]
  have i3 : Integrable (fun y => (Hs i).indicator f (reflI i y) * ψ y) :=
    (h1.comp_measurePreserving (reflI_mp i)).integrable_mul hψ2
  have e3 : ∀ y, rf i s f y * ψ y = (Hs i).indicator f y * ψ y + s *
      ((Hs i).indicator f (reflI i y) * ψ y) := fun y => by
    rw [rf]; ring
  simp only [e3]
  rw [integral_add i1 (i3.const_mul s), integral_const_mul, e2, ← integral_const_mul,
      ← integral_add i1 (i2.const_mul s),
    ← integral_indicator (Hs_open i).measurableSet]
  refine integral_congr_ae (.of_forall fun y => ?_)
  by_cases hy : y ∈ Hs i
  · simp [hy]; ring
  · simp [hy]

private theorem eta_mem (s : ℝ) {ψ : E 3 → ℝ} (hψ : ψ ∈ Tst 3) : (fun y => ψ y + s *
    ψ (reflI i y)) ∈
    Tst 3 := by
  have := (Tst 3).add_mem hψ ((Tst 3).smul_mem s (tst_reflI (i := i) hψ))
  exact this

private theorem eta_partial (s : ℝ) {ψ : E 3 → ℝ} (hψ : ψ ∈ Tst 3) (j : Fin 3) (y : E 3) :
    partialDeriv j (fun y => ψ y + s * ψ (reflI i y)) y = partialDeriv j ψ y + s *
        (sgn i j * partialDeriv j ψ (reflI i y)) := by
  rw [← partial_reflI i j hψ.1]
  have h1 := (hψ.1.differentiable (by simp) y).hasFDerivAt
  have h2 := ((tst_reflI (i := i) hψ).1.differentiable (by simp) y).hasFDerivAt
  rw [partialDeriv, show (fun y => ψ y + s * ψ (reflI i y)) = ψ + fun y => s *
      ψ (reflI i y) from rfl,
    (h1.add (h2.const_mul s)).fderiv]
  rfl

/-- First-order weak derivatives of the even reflection. -/
private theorem rf_weak₁ {x : HL (Hs i) × VL (Hs i)} (hx : x ∈ Vs (Hs i)) (j : Fin 3)
    (hG : MemLp (fun y => x.2 y j) 2 (volume.restrict (Hs i))) :
    IsWeakPartialDerivOn univ j (rf i 1 x.1) (rf i (sgn i j) fun y => x.2 y j) := by
  rintro ψ ⟨h1, h2, -⟩
  have hψ : ψ ∈ Tst 3 := ⟨h1, h2⟩
  rw [Measure.restrict_univ, rf_pair 1 (Lp.memLp x.1) (partial_tst hψ j), rf_pair (sgn i j) hG hψ]
  have h3 := half_ibp hx (eta_mem (i := i) (sgn i j) hψ) (j := j) (by
    by_cases hj : j = i
    · right
      intro y hy
      have : reflI i y = y := by
        ext l
        rw [reflI_apply]
        by_cases hl : l = i
        · subst hl; simp [hy]
        · simp [hl]
      rw [this, sgn, ite_eq_left hj]; ring
    · exact .inl hj)
  rw [← h3]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only
  rw [eta_partial _ hψ]
  have : sgn i j * sgn i j = 1 := by rw [sgn]; split_ifs <;> norm_num
  rw [← mul_assoc, this]

/-- Second-order tangential weak derivatives of the reflection. -/
private theorem rf_weak₂ {k : Fin 3} (hk : k ≠ i) (s : ℝ) {f g : E 3 → ℝ}
    (hf : MemLp f 2 (volume.restrict (Hs i)))
    (hg : MemLp g 2 (volume.restrict (Hs i)))
    (h : ∀ η ∈ Tst 3, ∫ y in Hs i, f y * partialDeriv k η y = -∫ y in Hs i, g y * η y) :
    IsWeakPartialDerivOn univ k (rf i s f) (rf i s g) := by
  rintro ψ ⟨h1, h2, -⟩
  have hψ : ψ ∈ Tst 3 := ⟨h1, h2⟩
  rw [Measure.restrict_univ, rf_pair s hf (partial_tst hψ k), rf_pair s hg hψ, ← h _ (eta_mem (i :=
      i) s hψ)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only
  rw [eta_partial _ hψ, sgn, ite_eq_right hk, one_mul]

/-- **Continuity up to the flat boundary.** -/
private theorem half_cont {w : HL (Hs i)} {G : VL (Hs i)} (hwG : (w, G) ∈ Vs (Hs i)) {R : ℝ}
    (hR : ∀ᵐ y ∂(volume.restrict (Hs i)), R < ‖y‖ → w y = 0)
    (hD : ∀ k (hk : k ≠ i), ∃ K, ∀ h, ‖sh hk (E 3) h G - G‖ ≤ K * |h|) :
    ∃ g : E 3 → ℝ, Continuous g ∧ ⇑w =ᵐ[volume.restrict (Hs i)] g := by
  have hGj : ∀ j, MemLp (fun y => G y j) 2 (volume.restrict (Hs i)) := fun j =>
    (EuclideanSpace.proj j : E 3 →L[ℝ] ℝ).comp_memLp' (Lp.memLp G)
  -- tangential derivatives of the components
  have hsec : ∀ k, k ≠ i → ∀ j, ∃ g' : HL (Hs i), ∀ η ∈ Tst 3,
      ∫ y in Hs i, G y j * partialDeriv k η y = -∫ y in Hs i, g' y * η y := by
    intro k hk j
    obtain ⟨K, hK⟩ := hD k hk
    obtain ⟨g', hg'⟩ := weak_of_dq hk (g := (hGj j).toLp _) (K := K) fun h => by
      refine le_trans ?_ (hK h)
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [Lp.coeFn_sub (sh hk ℝ h ((hGj j).toLp _)) ((hGj j).toLp _), sh_congr hk h
          (MemLp.coeFn_toLp (hGj j)),
        MemLp.coeFn_toLp (hGj j), Lp.coeFn_sub (sh hk (E 3) h G) G, sh_ae hk h G] with y a b c d e
      rw [a, Pi.sub_apply, b, c, d, Pi.sub_apply, e, ← PiLp.sub_apply]
      exact PiLp.norm_apply_le _ j
    refine ⟨g', fun η hη => ?_⟩
    rw [← hg' η hη]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (hGj j)] with y hy
    rw [hy]
  choose! g₂ hg₂ using hsec
  -- a compactly supported representative
  let B : Set (E 3) := closedBall 0 R
  let w₀ : E 3 → ℝ := B.indicator w
  have hw₀ : w₀ =ᵐ[volume.restrict (Hs i)] w := by
    filter_upwards [hR] with y hy
    by_cases h : y ∈ B
    · exact indicator_of_mem h _
    · rw [show w₀ y = 0 from indicator_of_notMem h _, hy (by simpa [B] using h)]
  have hw₀m : MemLp w₀ 2 (volume.restrict (Hs i)) := (Lp.memLp w).ae_eq hw₀.symm
  have hcs : HasCompactSupport (rf i 1 w₀) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E 3) R)
        fun y hy => ?_
    by_contra hcon
    refine hy ?_
    have h1 : w₀ y = 0 := indicator_of_notMem hcon _
    have h2 : w₀ (reflI i y) = 0 := indicator_of_notMem (by
      simpa [B, LinearIsometryEquiv.norm_map] using hcon) _
    have h3 : (Hs i).indicator w₀ y = 0 := indicator_apply_eq_zero.2 fun _ => h1
    have h4 : (Hs i).indicator w₀ (reflI i y) = 0 := indicator_apply_eq_zero.2 fun _ => h2
    rw [rf, h3, h4]; simp
  have hwk : ∀ j, IsWeakPartialDerivOn univ j (rf i 1 w₀) (rf i (sgn i j) fun y => G y j) :=
      fun j φ hφ => by
    rw [← rf_weak₁ hwG j (hGj j) φ hφ, Measure.restrict_univ, rf_pair 1 hw₀m
        (partial_tst ⟨hφ.1, hφ.2.1⟩ j),
      rf_pair 1 (Lp.memLp w) (partial_tst ⟨hφ.1, hφ.2.1⟩ j)]
    refine integral_congr_ae ?_
    filter_upwards [hw₀] with y hy
    rw [hy]
  obtain ⟨g, hg, hgW⟩ := cont_rep i (W₂ := fun k j => rf i (sgn i j) (g₂ k j)) hcs (rf_memLp 1 hw₀m)
    (fun j => rf_memLp _ (hGj j)) (fun k _ j => rf_memLp _ (Lp.memLp _)) hwk
    (fun k hk j => rf_weak₂ (Finset.ne_of_mem_erase hk) _ (hGj j) (Lp.memLp _)
        (hg₂ k (Finset.ne_of_mem_erase hk) j))
  refine ⟨g, hg, ?_⟩
  filter_upwards [hw₀, ae_restrict_of_ae hgW, self_mem_ae_restrict (Hs_open i).measurableSet]
      with y h1 h2 hy
  rw [← h1, ← h2, rf, indicator_of_mem hy]
  have : reflI i y ∉ Hs i := by
    have h3 : y i < 0 := hy
    simp only [Hs, mem_ofPred_eq, reflI_apply, ite_true, not_lt]
    linarith
  rw [indicator_of_notMem this, mul_zero, add_zero]

end

/-! ### The equation in a chart -/

section

open MeasureTheory Set Filter Metric
open scoped Topology NNReal RealInnerProductSpace ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

variable {Ω : Set (E 3)} {x₀ : E 3} {i : Fin 3} {e : OpenPartialHomeomorph (E 3) (E 3)}

namespace Cht

variable (h : Cht Ω x₀ i e)
include h

/-- The coefficient of the transported equation. -/
private noncomputable def cf (_h : Cht Ω x₀ i e) (y : E 3) : E 3 →L[ℝ] E 3 :=
  |(fderiv ℝ e.symm y).det| • (fderiv ℝ e (e.symm y)).comp (adjL (fderiv ℝ e (e.symm y)))

private theorem cf_inner (y ξ η : E 3) : ⟪h.cf y ξ, η⟫ =
    |(fderiv ℝ e.symm y).det| * ⟪adjL (fderiv ℝ e (e.symm y)) ξ, adjL (fderiv ℝ e (e.symm y)) η⟫ :=
        by
  rw [cf, smul_apply, real_inner_smul_left, ContinuousLinearMap.comp_apply, real_inner_comm,
    ← adjL_inner, real_inner_comm]

private theorem cf_smooth : ContDiffOn ℝ ∞ h.cf e.target :=
  h.sm_J.smul (h.sm_M.clm_comp (adjL.contDiff.comp_contDiffOn h.sm_M))

/-- The globally defined coefficient. -/
private noncomputable def cg (h : Cht Ω x₀ i e) (χ : E 3 → ℝ) (y : E 3) : E 3 →L[ℝ] E 3 :=
  ContinuousLinearMap.id ℝ (E 3) + χ y • (h.cf y - ContinuousLinearMap.id ℝ (E 3))

private theorem cg_lip {χ : E 3 → ℝ} (hχ : χ ∈ Tst 3) (hχT : tsupport χ ⊆ e.target) : ∃ L,
    LipschitzWith L
    (h.cg χ) := by
  have h1 : ContDiff ℝ ∞ fun y => χ y • (h.cf y - ContinuousLinearMap.id ℝ (E 3)) :=
    ext_smooth e.open_target hχ.1 hχT (h.cf_smooth.sub contDiffOn_const)
  obtain ⟨L, hL⟩ := h1.lipschitzWith_of_hasCompactSupport
    (hχ.2.smul_right (f' := fun y => h.cf y - ContinuousLinearMap.id ℝ (E 3))) (by simp)
  refine ⟨L, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have := hL.dist_le_mul x y
  rwa [cg, cg, dist_add_left]

private theorem cg_bdd {χ : E 3 → ℝ} (hχ : χ ∈ Tst 3) (hχT : tsupport χ ⊆ e.target) :
    ∃ B, ∀ y, ‖h.cg χ y‖ ≤ B := by
  have h1 : ContDiff ℝ ∞ fun y => χ y • (h.cf y - ContinuousLinearMap.id ℝ (E 3)) :=
    ext_smooth e.open_target hχ.1 hχT (h.cf_smooth.sub contDiffOn_const)
  obtain ⟨B, hB⟩ := HasCompactSupport.exists_bound_of_continuous
    (hχ.2.smul_right (f' := fun y => h.cf y - ContinuousLinearMap.id ℝ (E 3))) h1.continuous
  exact ⟨‖ContinuousLinearMap.id ℝ (E 3)‖ + B, fun y => (norm_add_le _ _).trans
      (add_le_add le_rfl (hB y))⟩

private theorem cg_coercive {χ : E 3 → ℝ} (hχ : χ ∈ Tst 3) (hχT : tsupport χ ⊆ e.target)
    (hχ0 : ∀ y, 0 ≤
    χ y)
    (hχ1 : ∀ y, χ y ≤ 1) : ∃ c, 0 < c ∧ ∀ y ξ, c * ‖ξ‖ ^ 2 ≤ ⟪h.cg χ y ξ, ξ⟫ := by
  obtain ⟨B, hB⟩ := hχ.2.exists_bound_of_continuousOn (h.sm_Dκ.continuousOn.mono hχT)
  obtain ⟨B', hB'⟩ := hχ.2.exists_bound_of_continuousOn
    (((ContinuousLinearMap.continuous_det.comp_continuousOn h.sm_M.continuousOn).abs).mono hχT)
  set b := |B| + 1
  set b' := |B'| + 1
  have hb : 0 < b := by positivity
  have hb' : 0 < b' := by positivity
  set c := min 1 (b'⁻¹ * (b ^ 2)⁻¹) with hc
  have hc0 : 0 < c := lt_min one_pos (by positivity)
  refine ⟨c, hc0, fun y ξ => ?_⟩
  rw [cg, add_apply, inner_add_left, smul_apply, real_inner_smul_left, sub_apply, inner_sub_left,
    ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  have h1 : c * ‖ξ‖ ^ 2 ≤ 1 * ‖ξ‖ ^ 2 := mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  by_cases hy : y ∈ tsupport χ
  · have hyT := hχT hy
    have h2 : c * ‖ξ‖ ^ 2 ≤ ⟪h.cf y ξ, ξ⟫ := by
      rw [h.cf_inner, real_inner_self_eq_norm_sq]
      set η := adjL (fderiv ℝ e (e.symm y)) ξ
      have h3 : ξ = adjL (fderiv ℝ e.symm y) η := (adjL_comp _ _ (h.inv₁ hyT) ξ).symm
      have h4 : ‖ξ‖ ≤ b * ‖η‖ := by
        rw [h3]
        refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_
            (norm_nonneg _))
        rw [adjL_norm]
        exact (hB y hy).trans ((le_abs_self B).trans (by simp [b]))
      have h5 : (b ^ 2)⁻¹ * ‖ξ‖ ^ 2 ≤ ‖η‖ ^ 2 := by
        rw [inv_mul_le_iff₀ (by positivity), ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) h4 2
      have h6 : b'⁻¹ ≤ |(fderiv ℝ e.symm y).det| := by
        have h7 := (h.jac_ne hyT).2
        have h8 : |(fderiv ℝ e (e.symm y)).det| ≤ b' := by
          have := hB' y hy
          simp only [Function.comp, Real.norm_eq_abs, abs_abs] at this
          exact this.trans ((le_abs_self B').trans (by simp [b']))
        rw [inv_le_iff_one_le_mul₀ hb', ← h7, mul_comm]
        exact mul_le_mul_of_nonneg_left h8 (abs_nonneg _)
      calc c * ‖ξ‖ ^ 2 ≤ (b'⁻¹ * (b ^ 2)⁻¹) * ‖ξ‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
        _ = b'⁻¹ * ((b ^ 2)⁻¹ * ‖ξ‖ ^ 2) := by ring
        _ ≤ _ := mul_le_mul h6 h5 (by positivity) (abs_nonneg _)
    have h3 := mul_le_mul_of_nonneg_left h2 (hχ0 y)
    have h4 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 (hχ1 y))
    linarith
  · rw [image_eq_zero_of_notMem_tsupport hy]; linarith

/-- Pulling a test function in the chart back to `Ω`. -/
private theorem pull {ζ ψ : E 3 → ℝ} (hζ : ζ ∈ Tst 3) (hζT : tsupport ζ ⊆ e.target)
    (hψ : ψ ∈ Tst 3) :
    ∃ v ∈ Tst 3, (∀ x ∉ e.source, v x = 0 ∧ gr v x = 0) ∧ ∀ y ∈ e.target, v (e.symm y) = ζ y * ψ y ∧
      gr v (e.symm y) = adjL (fderiv ℝ e (e.symm y)) (gr (fun y => ζ y * ψ y) y) := by
  classical
  let K : Set (E 3) := e.symm '' tsupport ζ
  have hK : IsCompact K := hζ.2.image_of_continuousOn (e.continuousOn_symm.mono hζT)
  have hKS : K ⊆ e.source := by
    rintro _ ⟨y, hy, rfl⟩; exact e.map_target (hζT hy)
  let v : E 3 → ℝ := e.source.indicator fun x => ζ (e x) * ψ (e x)
  have hvK : ∀ x ∉ K, v x = 0 := fun x hx => by
    by_cases hxs : x ∈ e.source
    · have : e x ∉ tsupport ζ := fun h' => hx ⟨e x, h', e.left_inv hxs⟩
      rw [show v x = ζ (e x) * ψ (e x) from indicator_of_mem hxs _, image_eq_zero_of_notMem_tsupport
          this, zero_mul]
    · exact indicator_of_notMem hxs _
  have hζψ : (fun y => ζ y * ψ y) ∈ Tst 3 := ⟨hζ.1.mul hψ.1, hζ.2.mul_right⟩
  have hloc : ∀ x ∈ e.source, v =ᶠ[𝓝 x] fun x => (fun y => ζ y * ψ y) (e x) := fun x hx => by
    filter_upwards [e.open_source.mem_nhds hx] with w hw using indicator_of_mem hw _
  have hvs : ContDiff ℝ ∞ v := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ e.source
    · refine ContDiffAt.congr_of_eventuallyEq ?_ (hloc x hx)
      exact hζψ.1.contDiffAt.comp x (h.smooth.contDiffAt (e.open_source.mem_nhds hx))
    · have h1 : v =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h' => hx (hKS h')] with w hw
            using hvK w hw
      exact contDiffAt_const.congr_of_eventuallyEq h1
  have hvc : HasCompactSupport v := HasCompactSupport.of_support_subset_isCompact hK fun x hx => by
    by_contra hcon; exact hx (hvK x hcon)
  refine ⟨v, ⟨hvs, hvc⟩, fun x hx => ⟨indicator_of_notMem hx _, ?_⟩, fun y hy => ⟨?_, ?_⟩⟩
  · have h1 : v =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h' => hx (hKS h')] with w hw
          using hvK w hw
    ext j
    simp [gr_apply, partialDeriv, h1.fderiv_eq]
  · rw [show v (e.symm y) = _ from indicator_of_mem (e.map_target hy) _, e.right_inv hy]
  · refine ext_inner_right ℝ fun ξ => ?_
    have h1 : HasFDerivAt (fun x => (fun y => ζ y * ψ y) (e x))
        ((fderiv ℝ (fun y => ζ y * ψ y) (e (e.symm y))).comp (fderiv ℝ e (e.symm y))) (e.symm y) :=
      (hζψ.1.differentiable (by simp) _).hasFDerivAt.comp _ (h.d_e (e.map_target hy))
    rw [inner_gr, (hloc _ (e.map_target hy)).fderiv_eq, h1.fderiv, adjL_inner, inner_gr,
        e.right_inv hy]
    rfl

/-- The pointwise form of the transported equation. -/
private theorem pt_eq {ζ χ ψ : E 3 → ℝ} (hζ : ζ ∈ Tst 3) (hψ : ψ ∈ Tst 3) (hζT : tsupport ζ ⊆
    e.target)
    (hχζ : ∀ y ∈ tsupport ζ, χ y = 1) (y : E 3) (u z : ℝ) (p : E 3) :
    ⟪h.cg χ y (ζ y • adjL (fderiv ℝ e.symm y) p + u • gr ζ y), gr ψ y⟫ -
      (ζ y * |(fderiv ℝ e.symm y).det| * z -
        |(fderiv ℝ e.symm y).det| * ⟪adjL (fderiv ℝ e (e.symm y)) (gr ζ y), p⟫) * ψ y -
      ⟪u • h.cf y (gr ζ y), gr ψ y⟫ =
    e.target.indicator (fun y => |(fderiv ℝ e.symm y).det| •
      (⟪p, adjL (fderiv ℝ e (e.symm y)) (gr (fun y => ζ y * ψ y) y)⟫ - z * (ζ y * ψ y))) y := by
  have hgr : gr (fun y => ζ y * ψ y) y = ζ y • gr ψ y + ψ y • gr ζ y := by
    refine ext_inner_right ℝ fun ξ => ?_
    have := (hζ.1.differentiable (by simp) y).hasFDerivAt.mul
        (hψ.1.differentiable (by simp) y).hasFDerivAt
    rw [inner_gr, show (fun y => ζ y * ψ y) = ζ * ψ from rfl, this.fderiv, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, inner_gr, inner_gr]
    rfl
  by_cases hy : y ∈ tsupport ζ
  · have hyT := hζT hy
    rw [indicator_of_mem hyT]
    have h1 : h.cg χ y = h.cf y := by rw [cg, hχζ y hy, one_smul, add_sub_cancel]
    rw [h1, h.cf_inner, real_inner_smul_left, h.cf_inner, map_add, map_smul, map_smul,
      adjL_comp _ _ (h.inv₂ hyT), hgr, map_add, map_smul, map_smul]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        smul_eq_mul]
    rw [real_inner_comm p (adjL (fderiv ℝ e (e.symm y)) (gr ζ y))]
    ring
  · have h1 : ζ y = 0 := image_eq_zero_of_notMem_tsupport hy
    have h2 : gr ζ y = 0 := image_eq_zero_of_notMem_tsupport fun h' => hy (gr_tsupport ζ h')
    by_cases hyT : y ∈ e.target
    · rw [indicator_of_mem hyT, hgr, h1, h2]; simp
    · rw [indicator_of_notMem hyT, h1, h2]; simp

end Cht

end

/-! ### Difference quotients of transported vector fields -/

section

open MeasureTheory Set Filter Metric
open scoped Topology NNReal RealInnerProductSpace ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

variable {Ω : Set (E 3)} {x₀ : E 3} {i : Fin 3} {e : OpenPartialHomeomorph (E 3) (E 3)}

private theorem sh_comp {k : Fin 3} (hk : k ≠ i) {F F' : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (L : F →L[ℝ] F') (h : ℝ)
        (u : Lp F 2 (volume.restrict (Hs i))) :
    sh hk F' h (L.compLp u) = L.compLp (sh hk F h u) := by
  refine Lp.ext ((sh_congr hk h (L.coeFn_compLp u)).trans ?_)
  filter_upwards [L.coeFn_compLp (sh hk F h u), sh_ae hk h u] with y a b
  rw [a, b]

/-- Difference quotients of a vector field from those of its components. -/
private theorem dq_comp {F : VL (Hs i)} {f : Fin 3 → HL (Hs i)}
    (hF : ⇑F =ᵐ[volume.restrict (Hs i)] fun y => ∑ j, f j y • EuclideanSpace.single j (1 : ℝ))
        {C : Fin 3 → ℝ}
    (hf : ∀ j k (hk : k ≠ i) (t : ℝ), ‖sh hk ℝ t (f j) - f j‖ ≤ |t| * C j) {k : Fin 3} (hk : k ≠ i)
        (t : ℝ) :
    ‖sh hk (E 3) t F - F‖ ≤ (∑ j, C j) * |t| := by
  let ι : Fin 3 → ℝ →L[ℝ] E 3 := fun j => ContinuousLinearMap.toSpanSingleton ℝ
      (EuclideanSpace.single j (1 : ℝ))
  have hι : ∀ j, ‖ι j‖ = 1 := fun j => by simp [ι]
  have hFs : F = ∑ j, (ι j).compLp (f j) := by
    refine Lp.ext (hF.trans (EventuallyEq.symm ((Lp.coeFn_finsetSum _ _).trans ?_)))
    filter_upwards [ae_all_iff.2 fun j => (ι j).coeFn_compLp (f j)] with y a
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [a]; rfl
  have e3 : sh hk (E 3) t F - F = ∑ j, (ι j).compLp (sh hk ℝ t (f j) - f j) := by
    rw [hFs, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sh_comp]
    exact (map_sub ((ι j).compLpL 2 (volume.restrict (Hs i))) _ _).symm
  rw [e3, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine ((ι j).norm_compLp_le _).trans ?_
  rw [hι, one_mul, mul_comm]
  exact hf j k hk t

namespace Cht

variable (h : Cht Ω x₀ i e)
include h

/-- Tangential difference quotients of a transported function times a smooth vector field. -/
private theorem dq_field (hΩ : MeasurableSet Ω) {B : E 3 → E 3} (hB : ContDiff ℝ ∞ B)
    (hBc : HasCompactSupport B)
    (hBT : tsupport B ⊆ e.target) {u : HL Ω} {p : VL Ω} (hup : (u, p) ∈ Vs Ω) {F : VL (Hs i)}
    (hF : ⇑F =ᵐ[volume.restrict (Hs i)] fun y => u (e.symm y) • B y) :
    ∃ C, 0 ≤ C ∧ ∀ k (hk : k ≠ i) (t : ℝ), ‖sh hk (E 3) t F - F‖ ≤ C * |t| := by
  have hBj : ∀ j, (fun y => B y j) ∈ Tst 3 := fun j => ⟨(contDiff_euclidean.1 hB) j,
    hBc.comp_left (g := fun v : E 3 => v j) (by simp)⟩
  have hBjT : ∀ j, tsupport (fun y => B y j) ⊆ e.target := fun j => by
    refine (closure_minimal (fun y hy => ?_) (isClosed_tsupport B)).trans hBT
    by_contra hcon
    refine hy ?_
    have h0 : B y = 0 := image_eq_zero_of_notMem_tsupport hcon
    simp only [h0, PiLp.zero_apply]
  refine ⟨∑ j, ‖h.trG hΩ (hBj j) (hBjT j) (u, p)‖, Finset.sum_nonneg fun _ _ => norm_nonneg _,
      fun k hk t => ?_⟩
  refine dq_comp (f := fun j => h.trU hΩ (hBj j) (hBjT j) u) ?_ (fun j k hk t => ?_) hk t
  · filter_upwards [hF, ae_all_iff.2 fun j => h.trU_ae hΩ (hBj j) (hBjT j) (ae_eq_refl u)]
      with y a b
    rw [a]
    conv_lhs => rw [sum_single (B y), Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [b, smul_smul, mul_comm]
  · have h1 := h.tr_Vs hΩ (hBj j) (hBjT j) hup
    have h2 := sh_sub_le hk t h1
    exact h2

end Cht

end

/-! ### Local continuity up to the boundary -/

section

open MeasureTheory Set Filter Metric
open scoped Topology NNReal RealInnerProductSpace ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

/-- Smooth bumps on concentric balls. -/
private theorem exists_bump (c : E 3) {r R : ℝ} (hr : 0 < r) (hR : r < R) : ∃ ζ ∈ Tst 3,
    tsupport ζ =
    closedBall c R ∧
    (∀ y ∈ closedBall c r, ζ y = 1) ∧ (∀ y, 0 ≤ ζ y) ∧ ∀ y, ζ y ≤ 1 := by
  let ζ : ContDiffBump c := ⟨r, R, hr, hR⟩
  exact ⟨ζ, ⟨ζ.contDiff, ζ.hasCompactSupport⟩, ζ.tsupport_eq, fun y hy => ζ.one_of_mem_closedBall
      hy,
    fun y => ζ.nonneg, fun y => ζ.le_one⟩

variable {Ω : Set (E 3)} {x₀ : E 3} {i : Fin 3} {e : OpenPartialHomeomorph (E 3) (E 3)}

namespace Cht

variable (h : Cht Ω x₀ i e)
include h

/-- **The transported equation** on the half-space. -/
private theorem weak_eq (hΩ : MeasurableSet Ω) {u z : HL Ω} {p : VL Ω}
    (hz : ∀ v : Tst 3, ⟪p, (jet Ω v).2⟫ = ⟪z, (jet Ω v).1⟫) {ζ χ : E 3 → ℝ} (hζ : ζ ∈ Tst 3)
    (hζT : tsupport ζ ⊆ e.target) (hχζ : ∀ y ∈ tsupport ζ, χ y = 1)
    {f₀ : HL (Hs i)} {F AG : VL (Hs i)}
    (hf₀ : ⇑f₀ =ᵐ[volume.restrict (Hs i)] fun y => ζ y * |(fderiv ℝ e.symm y).det| * z (e.symm y) -
      |(fderiv ℝ e.symm y).det| * ⟪adjL (fderiv ℝ e (e.symm y)) (gr ζ y), p (e.symm y)⟫)
    (hF : ⇑F =ᵐ[volume.restrict (Hs i)] fun y => u (e.symm y) • h.cf y (gr ζ y))
    (hAG : ⇑AG =ᵐ[volume.restrict (Hs i)] fun y =>
      h.cg χ y (ζ y • adjL (fderiv ℝ e.symm y) (p (e.symm y)) + u (e.symm y) • gr ζ y))
          (ψ : Tst 3) :
    ⟪AG, (jet (Hs i) ψ).2⟫ = ⟪f₀, (jet (Hs i) ψ).1⟫ + ⟪F, (jet (Hs i) ψ).2⟫ := by
  obtain ⟨v, hv, hv0, hvy⟩ := h.pull hζ hζT ψ.2
  have h1 := hz ⟨v, hv⟩
  rw [inner_VL (ae_eq_refl _) (jet_snd ⟨v, hv⟩), inner_HL (ae_eq_refl _) (jet_fst ⟨v, hv⟩)] at h1
  have i1 : Integrable (fun x => ⟪p x, gr v x⟫) (volume.restrict Ω) :=
    integrable_inner_L2 (Lp.memLp p) (gr_memLp Ω hv 2)
  have i2 : Integrable (fun x => z x * v x) (volume.restrict Ω) :=
      (Lp.memLp z).integrable_mul (tst_memLp Ω hv 2)
  have h2 : ∫ x in Ω, (⟪p x, gr v x⟫ - z x * v x) = 0 := by
    rw [integral_sub i1 i2]; exact sub_eq_zero.2 h1
  rw [h.cov hΩ (f := fun x => ⟪p x, gr v x⟫ - z x * v x) fun x hx => by
      rw [(hv0 x hx).1, (hv0 x hx).2]; simp] at h2
  have j1 : Integrable (fun y => ⟪AG y, gr ψ.1 y⟫) (volume.restrict (Hs i)) :=
    integrable_inner_L2 (Lp.memLp AG) (gr_memLp _ ψ.2 2)
  have j2 : Integrable (fun y => f₀ y * ψ.1 y) (volume.restrict (Hs i)) :=
    (Lp.memLp f₀).integrable_mul (tst_memLp _ ψ.2 2)
  have j3 : Integrable (fun y => ⟪F y, gr ψ.1 y⟫) (volume.restrict (Hs i)) :=
    integrable_inner_L2 (Lp.memLp F) (gr_memLp _ ψ.2 2)
  rw [inner_VL (ae_eq_refl AG) (jet_snd ψ), inner_HL (ae_eq_refl f₀) (jet_fst ψ),
      inner_VL (ae_eq_refl F) (jet_snd ψ)]
  have h3 : ∫ y in Hs i, (⟪AG y, gr ψ.1 y⟫ - f₀ y * ψ.1 y - ⟪F y, gr ψ.1 y⟫) = 0 := by
    rw [← h2]
    refine integral_congr_ae ?_
    filter_upwards [hf₀, hF, hAG] with y a b c
    rw [a, b, c, h.pt_eq hζ ψ.2 hζT hχζ]
    by_cases hy : y ∈ e.target
    · rw [indicator_of_mem hy, indicator_of_mem hy, (hvy y hy).1, (hvy y hy).2]
    · rw [indicator_of_notMem hy, indicator_of_notMem hy]
  have j4 : Integrable (fun y => ⟪AG y, gr ψ.1 y⟫ - f₀ y * ψ.1 y) (volume.restrict (Hs i)) :=
      j1.sub j2
  rw [integral_sub j4 j3, integral_sub j1 j2] at h3
  linarith

/-- **Local continuity up to the boundary** in the chart. -/
private theorem chart_cont (hΩ : MeasurableSet Ω) {u z : HL Ω} {p : VL Ω} (hup : (u, p) ∈ Vs Ω)
    (hz : ∀ v : Tst 3, ⟪p, (jet Ω v).2⟫ = ⟪z, (jet Ω v).1⟫) {ζ χ : E 3 → ℝ} (hζ : ζ ∈ Tst 3)
        (hχ : χ ∈ Tst 3)
    (hζT : tsupport ζ ⊆ e.target) (hχT : tsupport χ ⊆ e.target) (hχζ : ∀ y ∈ tsupport ζ, χ y = 1)
    (hχ0 : ∀ y, 0 ≤ χ y) (hχ1 : ∀ y, χ y ≤ 1) :
    ∃ g : E 3 → ℝ, Continuous g ∧ (fun y => ζ y * u (e.symm y)) =ᵐ[volume.restrict (Hs i)] g := by
  -- the vector fields
  have hB' : ContDiff ℝ ∞ fun y => (χ y • h.cf y) (gr ζ y) :=
    (ext_smooth e.open_target hχ.1 hχT h.cf_smooth).clm_apply (gr_smooth hζ.1)
  have hz0 : ∀ y ∉ tsupport ζ, gr ζ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h' => hy (gr_tsupport ζ h')
  have hBe : (fun y => h.cf y (gr ζ y)) = fun y => (χ y • h.cf y) (gr ζ y) := by
    ext1 y
    by_cases hy : y ∈ tsupport ζ
    · rw [hχζ y hy, one_smul]
    · rw [hz0 y hy, map_zero, map_zero]
  have hB : ContDiff ℝ ∞ fun y => h.cf y (gr ζ y) := hBe ▸ hB'
  have hBs : tsupport (fun y => h.cf y (gr ζ y)) ⊆ tsupport ζ := by
    refine closure_minimal (fun y hy => ?_) (isClosed_tsupport ζ)
    by_contra hcon
    exact hy (by simp [hz0 y hcon])
  have hBc : HasCompactSupport fun y => h.cf y (gr ζ y) :=
      hζ.2.of_isClosed_subset (isClosed_tsupport _) hBs
  have hD' : ContDiff ℝ ∞ fun y =>
      (χ y • (|(fderiv ℝ e.symm y).det| • adjL (fderiv ℝ e (e.symm y)))) (gr ζ y) :=
    (ext_smooth e.open_target hχ.1 hχT
        (h.sm_J.smul (adjL.contDiff.comp_contDiffOn h.sm_M))).clm_apply (gr_smooth hζ.1)
  let D : E 3 → E 3 := fun y => |(fderiv ℝ e.symm y).det| • adjL (fderiv ℝ e (e.symm y)) (gr ζ y)
  have hDe : D = fun y => (χ y • (|(fderiv ℝ e.symm y).det| • adjL (fderiv ℝ e (e.symm y))))
      (gr ζ y) := by
    ext1 y
    by_cases hy : y ∈ tsupport ζ
    · rw [hχζ y hy, one_smul]; rfl
    · simp [D, hz0 y hy]
  have hD : ContDiff ℝ ∞ D := hDe ▸ hD'
  have hDs : tsupport D ⊆ tsupport ζ := by
    refine closure_minimal (fun y hy => ?_) (isClosed_tsupport ζ)
    by_contra hcon
    exact hy (by simp [D, hz0 y hcon])
  have hDc : HasCompactSupport D := hζ.2.of_isClosed_subset (isClosed_tsupport _) hDs
  have hJ : (fun y => ζ y * |(fderiv ℝ e.symm y).det|) ∈ Tst 3 :=
    ⟨ext_smooth e.open_target hζ.1 hζT h.sm_J, hζ.2.mul_right⟩
  have hJT : tsupport (fun y => ζ y * |(fderiv ℝ e.symm y).det|) ⊆ e.target :=
    (closure_mono (Function.support_mul_subset_left _ _)).trans hζT
  have hβc : HasCompactSupport fun y => innerSL ℝ (D y) := hDc.comp_left (map_zero _)
  have hβT : tsupport (fun y => innerSL ℝ (D y)) ⊆ e.target :=
    (closure_mono (Function.support_comp_subset (map_zero (innerSL ℝ)) D)).trans (hDs.trans hζT)
  have hβ : Continuous fun y => innerSL ℝ (D y) := (innerSL ℝ).continuous.comp hD.continuous
  -- the data of the transported equation
  set w := h.trU hΩ hζ hζT u with hw
  set G := h.trG hΩ hζ hζT (u, p) with hG
  have hwG : (w, G) ∈ Vs (Hs i) := h.tr_Vs hΩ hζ hζT hup
  let F := h.tr (fld₃ hB hBc).1 (fld₃ hB hBc).2.1 ((fld₃ hB hBc).2.2.trans (hBs.trans hζT)) hΩ u
  let f₀ : HL (Hs i) := h.trU hΩ hJ hJT z - h.tr hβ hβc hβT hΩ p
  obtain ⟨L, hL⟩ := h.cg_lip hχ hχT
  obtain ⟨Ba, hBa⟩ := h.cg_bdd hχ hχT
  obtain ⟨c, hc, hco⟩ := h.cg_coercive hχ hχT hχ0 hχ1
  have hGm := Lp.memLp G
  have hAGm : MemLp (fun y => h.cg χ y (G y)) 2 (volume.restrict (Hs i)) := by
    refine hGm.of_le_mul (c := Ba) ?_ (.of_forall fun y => ?_)
    · exact (ContinuousLinearMap.apply ℝ (E 3)).flip.aestronglyMeasurable_comp₂
        hL.continuous.aestronglyMeasurable hGm.aestronglyMeasurable
    · exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hBa y)
        (norm_nonneg _))
  have hGae := h.trG_ae hΩ hζ hζT (x := (u, p)) (ae_eq_refl _) (ae_eq_refl _)
  have hFae : ⇑F =ᵐ[volume.restrict (Hs i)] fun y => u (e.symm y) • h.cf y (gr ζ y) := by
    filter_upwards [h.tr_ae (fld₃ hB hBc).1 (fld₃ hB hBc).2.1 ((fld₃ hB hBc).2.2.trans
        (hBs.trans hζT)) hΩ
      (ae_eq_refl u)] with y a
    rw [a, ContinuousLinearMap.toSpanSingleton_apply]
  have eq := h.weak_eq hΩ hz hζ hζT hχζ (f₀ := f₀) (F := F) (AG := hAGm.toLp _) (by
    filter_upwards [Lp.coeFn_sub (h.trU hΩ hJ hJT z) (h.tr hβ hβc hβT hΩ p), h.trU_ae hΩ hJ hJT
        (ae_eq_refl z),
      h.tr_ae hβ hβc hβT hΩ (ae_eq_refl p)] with y a b c
    rw [a, Pi.sub_apply, b, c, innerSL_apply_apply, real_inner_smul_left]) hFae (by
    filter_upwards [MemLp.coeFn_toLp hAGm, hGae] with y a b
    rw [a, b])
  obtain ⟨C, hC, hFh⟩ := h.dq_field hΩ hB hBc (hBs.trans hζT) hup hFae
  obtain ⟨R, hR⟩ := hζ.2.isBounded.exists_norm_le
  have hwR : ∀ᵐ y ∂(volume.restrict (Hs i)), R < ‖y‖ → w y = 0 := by
    filter_upwards [h.trU_ae hΩ hζ hζT (ae_eq_refl u)] with y a hy
    rw [hw, a, image_eq_zero_of_notMem_tsupport fun h' => not_le.2 hy (hR y h'), zero_mul]
  obtain ⟨g, hg, hwg⟩ := half_cont hwG hwR fun k hk =>
    ⟨_, fun t => dq_grad hk hwG hL hc hco (MemLp.coeFn_toLp hAGm) hC (hFh k hk) eq t⟩
  exact ⟨g, hg, (h.trU_ae hΩ hζ hζT (ae_eq_refl u)).symm.trans hwg⟩

/-- Almost everywhere equalities on the half-space, in the original coordinates. -/
private theorem back (hΩ : MeasurableSet Ω) {f g : E 3 → ℝ} (hfg : f =ᵐ[volume.restrict (Hs i)] g) :
    ∀ᵐ x ∂(volume.restrict Ω), x ∈ e.source → f (e x) = g (e x) := by
  have h0 := ae_iff.1 ((ae_restrict_iff' (Hs_open i).measurableSet).1 hfg)
  have hN' : volume (e.symm '' ({y | ¬ (y ∈ Hs i → f y = g y)} ∩ e.target)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun y hy => (h.d_symm hy.2).differentiableAt.differentiableWithinAt)
      (measure_mono_null inter_subset_left h0)
  rw [ae_restrict_iff' hΩ]
  filter_upwards [compl_mem_ae_iff.2 hN'] with x hx hxΩ hxS
  by_contra hcon
  refine hx ⟨e x, ⟨fun hn => hcon (hn ((h.half x hxS).1 hxΩ)), e.map_source hxS⟩, e.left_inv hxS⟩

/-- Local continuity near `x₀`, in the original coordinates. -/
private theorem local_cont (hΩ : MeasurableSet Ω) {u z : HL Ω} {p : VL Ω} (hup : (u, p) ∈ Vs Ω)
    (hz : ∀ v : Tst 3, ⟪p, (jet Ω v).2⟫ = ⟪z, (jet Ω v).1⟫) :
    ∃ U : Set (E 3), IsOpen U ∧ x₀ ∈ U ∧ ∃ g : E 3 → ℝ, ContinuousOn g U ∧
      ∀ᵐ x ∂(volume.restrict Ω), x ∈ U → u x = g x := by
  have hy₀ : e x₀ ∈ e.target := e.map_source h.mem
  obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.1 e.open_target _ hy₀
  obtain ⟨ζ, hζ, hζs, hζ1, -, -⟩ := exists_bump (e x₀) (by linarith : 0 < r / 8) (by
      linarith : r / 8 < r / 4)
  obtain ⟨χ, hχ, hχs, hχ1, hχ0, hχ1'⟩ := exists_bump (e x₀) (by linarith : 0 < r / 4) (by
      linarith : r / 4 < r / 2)
  have hζT : tsupport ζ ⊆ e.target := by
    rw [hζs]; exact (closedBall_subset_ball (by linarith)).trans hrT
  have hχT : tsupport χ ⊆ e.target := by
    rw [hχs]; exact (closedBall_subset_ball (by linarith)).trans hrT
  obtain ⟨g, hg, hgae⟩ := h.chart_cont hΩ hup hz hζ hχ hζT hχT (fun y hy => hχ1 y (hζs ▸ hy)) hχ0
      hχ1'
  have hbk := h.back hΩ hgae
  have hx₀' : e x₀ ∈ ball (e x₀) (r / 8) := mem_ball_self (by linarith)
  have hx₀ : x₀ ∈ e.source ∩ e ⁻¹' ball (e x₀) (r / 8) := ⟨h.mem, mem_preimage.2 hx₀'⟩
  have hgc : ContinuousOn (fun x => g (e x)) (e.source ∩ e ⁻¹' ball (e x₀) (r / 8)) :=
    hg.comp_continuousOn (e.continuousOn.mono inter_subset_left)
  refine ⟨_, e.isOpen_inter_preimage isOpen_ball, hx₀, _, hgc, ?_⟩
  filter_upwards [hbk] with x hx hxU
  have h2 := hx hxU.1
  have h3 := hζ1 _ (ball_subset_closedBall hxU.2)
  rw [e.left_inv hxU.1, h3, one_mul] at h2
  exact h2

end Cht

end

/-! ### Continuity up to the boundary for the Neumann operator -/

section

open MeasureTheory Set Filter Metric
open scoped Topology NNReal RealInnerProductSpace ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.NeumannCylinder

/-- Averages over small balls converge to the value of a continuous representative. -/
private theorem avg_tendsto {Ω : Set (E 3)} (hΩ : IsOpen Ω) {u g : E 3 → ℝ} {U : Set (E 3)}
    (hU : IsOpen U)
    (hg : ContinuousOn g U) (hug : ∀ᵐ x ∂(volume.restrict Ω), x ∈ U → u x = g x) {x : E 3}
    (hx : x ∈ closure Ω) (hxU : x ∈ U) :
    Tendsto (fun r => ⨍ y in Ω ∩ ball x r, u y) (𝓝[>] 0) (𝓝 (g x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨d, hd, hdU⟩ := Metric.isOpen_iff.1 hU x hxU
  obtain ⟨d', hd', hdg⟩ := Metric.continuousAt_iff.1 (hg.continuousAt (hU.mem_nhds hxU)) (ε / 2) (by
      positivity)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hd hd')] with r hr
  have hr0 := hr.1
  have hrd : r < d := hr.2.trans_le (min_le_left _ _)
  have hrd' : r < d' := hr.2.trans_le (min_le_right _ _)
  set S := Ω ∩ ball x r with hS
  have hSo : IsOpen S := hΩ.inter isOpen_ball
  have hne : S.Nonempty := by
    obtain ⟨y, hy, hyx⟩ := Metric.mem_closure_iff.1 hx r hr0
    exact ⟨y, hy, by rwa [mem_ball, dist_comm]⟩
  have hpos : volume S ≠ 0 := (hSo.measure_pos volume hne).ne'
  have hfin : volume S ≠ ⊤ := ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  have : IsFiniteMeasure (volume.restrict S) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
  have : NeZero (volume.restrict S) := ⟨by rwa [Ne, Measure.restrict_eq_zero]⟩
  have hae : ∀ᵐ y ∂(volume.restrict S), u y = g y ∧ ‖g y - g x‖ ≤ ε / 2 := by
    have h1 := ae_restrict_of_ae_restrict_of_subset (inter_subset_left : S ⊆ Ω) hug
    filter_upwards [h1, ae_restrict_mem hSo.measurableSet] with y a b
    have hy : y ∈ ball x r := b.2
    exact ⟨a (hdU (ball_subset_ball hrd.le hy)), (hdg ((mem_ball.1 hy).trans hrd')).le⟩
  have hgi : Integrable g (volume.restrict S) := by
    refine Integrable.of_bound ?_ (‖g x‖ + ε / 2) ?_
    · have hSU : S ⊆ U := fun y hy => hdU (ball_subset_ball hrd.le hy.2)
      exact (hg.mono hSU).aestronglyMeasurable hSo.measurableSet
    · filter_upwards [hae] with y a
      calc ‖g y‖ = ‖g x + (g y - g x)‖ := by rw [add_sub_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl a.2)
  have e1 : ⨍ y in S, u y = ⨍ y in S, g y := average_congr (hae.mono fun _ h => h.1)
  have e2 : (⨍ y in S, g y) - g x = ⨍ y in S, (g y - g x) := by
    have h3 : (⨍ _y in S, g x) = g x := average_const _ _
    rw [average_eq, average_eq, integral_sub hgi (integrable_const _), smul_sub, ← average_eq,
        ← average_eq, h3]
  rw [e1, Real.dist_eq, e2]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [average_eq, smul_eq_mul, abs_mul]
  have hm : 0 < (volume.restrict S).real univ := by
    rw [measureReal_def, Measure.restrict_apply_univ]; exact ENNReal.toReal_pos hpos hfin
  rw [abs_of_pos (inv_pos.2 hm), inv_mul_le_iff₀ hm]
  have := norm_integral_le_of_norm_le_const (hae.mono fun _ h => h.2)
  rw [mul_comm] at this
  exact this

/-- **Continuity up to the boundary** of functions in the domain of the Neumann operator. -/
private theorem Neu_cont {Ω : Set (E 3)} (h : IsSmoothBoundedDomain Ω) {u z : HL Ω} (hu : (u, z) ∈
    Neu Ω) :
    ∃ f : E 3 → ℝ, ContinuousOn f (closure Ω) ∧ ⇑u =ᵐ[volume.restrict Ω] f := by
  have hΩ := domain_isOpen h
  obtain ⟨p, hup, hz⟩ := hu
  have hz' : ∀ v : Tst 3, ⟪p, (jet Ω v).2⟫ = ⟪z, (jet Ω v).1⟫ := fun v => hz _ (jet_mem v)
  have hloc : ∀ x : closure Ω, ∃ U : Set (E 3), IsOpen U ∧ (x : E 3) ∈ U ∧ ∃ g : E 3 →
      ℝ, ContinuousOn g U ∧
      ∀ᵐ y ∂(volume.restrict Ω), y ∈ U → u y = g y := fun x => by
    obtain ⟨i, e, he⟩ := exists_chart h x.2
    exact he.local_cont hΩ.measurableSet hup hz'
  choose U hU hxU g hg hug using hloc
  let f : E 3 → ℝ := fun x => limUnder (𝓝[>] (0 : ℝ)) fun r => ⨍ y in Ω ∩ ball x r, u y
  have hf : ∀ x : closure Ω, ∀ y ∈ closure Ω, y ∈ U x → f y = g x y := fun x y hy hyU =>
    (avg_tendsto hΩ (hU x) (hg x) (hug x) hy hyU).limUnder_eq
  refine ⟨f, fun x hx => ?_, ?_⟩
  · have h1 : ContinuousWithinAt (g ⟨x, hx⟩) (closure Ω) x :=
      ((hg ⟨x, hx⟩).continuousAt ((hU _).mem_nhds (hxU ⟨x, hx⟩))).continuousWithinAt
    refine h1.congr_of_eventuallyEq ?_ (hf ⟨x, hx⟩ x hx (hxU ⟨x, hx⟩))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((hU ⟨x, hx⟩).mem_nhds (hxU ⟨x, hx⟩))]
      with y hy hyU using hf _ y hy hyU
  · obtain ⟨s, hs⟩ := h.isBounded.isCompact_closure.elim_finite_subcover U hU fun x hx =>
      mem_iUnion.2 ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
    have h2 : ∀ᵐ y ∂(volume.restrict Ω), ∀ x ∈ s, y ∈ U x → u y = g x y :=
      (Finset.eventually_all s).2 fun x _ => hug x
    filter_upwards [h2, ae_restrict_mem hΩ.measurableSet] with y hy hyΩ
    obtain ⟨x, hx, hyU⟩ := mem_iUnion₂.1 (hs (subset_closure hyΩ))
    rw [hy x hx hyU, hf x y (subset_closure hyΩ) hyU]

end

/-! ### Truncated nonlinearities -/

section

open MeasureTheory Set Filter
open scoped Topology NNReal RealInnerProductSpace ENNReal

/-- Truncation to `[-K, K]`. -/
private noncomputable def cl (K r : ℝ) : ℝ := max (-K) (min r K)

private theorem cl_lip (K : ℝ) : LipschitzWith 1 (cl K) := by
  have h1 : LipschitzWith 1 fun r : ℝ => min r K := LipschitzWith.id.min_const K
  exact h1.const_max (-K)

private theorem cl_abs_le {K : ℝ} (hK : 0 ≤ K) (r : ℝ) : |cl K r| ≤ K := by
  rw [abs_le, cl]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

private theorem cl_abs_le' {K : ℝ} (hK : 0 ≤ K) (r : ℝ) : |cl K r| ≤ |r| := by
  have h := (cl_lip K).dist_le_mul r 0
  have h0 : cl K 0 = 0 := by simp [cl, hK]
  rw [h0, dist_zero_right, dist_zero_right] at h
  simpa using h

private theorem cl_eq {K r : ℝ} (h : |r| ≤ K) : cl K r = r := by
  rw [cl, min_eq_left (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

/-- The truncated proliferation term. -/
private noncomputable def qK (P : ℝ → ℝ) (χ K m p s : ℝ) : ℝ :=
    P p * (cl K s + χ * (1 - cl K p) - cl K m)

private theorem qK_le {P : ℝ → ℝ} {B : ℝ} (hP : ∀ r, |P r| ≤ B) (χ : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (m p s : ℝ) :
    |qK P χ K m p s| ≤ B * (1 + |χ|) * (1 + |m| + |p| + |s|) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hP 0)
  have h1 : |cl K s + χ * (1 - cl K p) - cl K m| ≤ (1 + |χ|) * (1 + |m| + |p| + |s|) := by
    have a1 := cl_abs_le' hK s
    have a2 := cl_abs_le' hK p
    have a3 := cl_abs_le' hK m
    have a4 : |χ * (1 - cl K p)| ≤ |χ| * (1 + |p|) := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg χ)
      rw [abs_one]; linarith
    have a5 := (abs_sub (cl K s + χ * (1 - cl K p)) (cl K m)).trans
      (add_le_add (abs_add_le (cl K s) (χ * (1 - cl K p))) le_rfl)
    have a6 : 0 ≤ |χ| * (|m| + |s|) := by positivity
    linarith [abs_nonneg p]
  rw [qK, abs_mul, mul_assoc]
  exact mul_le_mul (hP p) h1 (abs_nonneg _) hB

private theorem qK_lip {P : ℝ → ℝ} {B : ℝ} (hP : ∀ r, |P r| ≤ B) {L : ℝ≥0} (hL : LipschitzWith L P)
    (χ : ℝ) {K : ℝ}
    (hK : 0 ≤ K) : ∃ C, 0 ≤ C ∧ ∀ m p s m' p' s', |qK P χ K m p s - qK P χ K m' p' s'| ≤
      C * (|m - m'| + |p - p'| + |s - s'|) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hP 0)
  refine ⟨L * (2 * K + |χ| * (1 + K)) + B * (1 + |χ|), by positivity, fun m p s m' p' s' => ?_⟩
  have d : ∀ x y, |cl K x - cl K y| ≤ |x - y| := fun x y => by
    have := (cl_lip K).dist_le_mul x y
    simpa [Real.dist_eq] using this
  set c := cl K s + χ * (1 - cl K p) - cl K m with hc
  set c' := cl K s' + χ * (1 - cl K p') - cl K m' with hc'
  have e : qK P χ K m p s - qK P χ K m' p' s' = (P p - P p') * c + P p' * (c - c') := by
    rw [qK, qK]; ring
  have h1 : |c| ≤ 2 * K + |χ| * (1 + K) := by
    have a1 := cl_abs_le hK s
    have a2 := cl_abs_le hK p
    have a3 := cl_abs_le hK m
    have a4 : |χ * (1 - cl K p)| ≤ |χ| * (1 + K) := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg χ)
      rw [abs_one]; linarith
    have a5 := (abs_sub (cl K s + χ * (1 - cl K p)) (cl K m)).trans
      (add_le_add (abs_add_le (cl K s) (χ * (1 - cl K p))) le_rfl)
    linarith
  have h2 : |c - c'| ≤ (1 + |χ|) * (|m - m'| + |p - p'| + |s - s'|) := by
    have e2 : c - c' = (cl K s - cl K s') + (-χ * (cl K p - cl K p')) + -(cl K m - cl K m') := by
      rw [hc, hc']; ring
    have a1 := d s s'
    have a2 := d p p'
    have a3 := d m m'
    have a4 : |-χ * (cl K p - cl K p')| ≤ |χ| * |p - p'| := by
      rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left a2 (abs_nonneg χ)
    rw [e2]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_neg (cl K m - cl K m')]
    have a6 : 0 ≤ |χ| * (|m - m'| + |s - s'|) := by positivity
    linarith [abs_nonneg (p - p')]
  have h3 : |P p - P p'| ≤ L * |p - p'| := by simpa [Real.dist_eq] using hL.dist_le_mul p p'
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h4 : |P p - P p'| * |c| ≤ L * |p - p'| * (2 * K + |χ| * (1 + K)) :=
    mul_le_mul h3 h1 (abs_nonneg _) (by positivity)
  have h5 : |P p'| * |c - c'| ≤ B * ((1 + |χ|) * (|m - m'| + |p - p'| + |s - s'|)) :=
    mul_le_mul (hP _) h2 (abs_nonneg _) hB
  have h6 : 0 ≤ L * (2 * K + |χ| * (1 + K)) * (|m - m'| + |s - s'|) := by positivity
  linarith

section L2

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

/-- Norm bound in `L²` from a pointwise linear bound. -/
private theorem norm_le_lin [IsFiniteMeasure ν] {w a b c : Lp ℝ 2 ν} {C k : ℝ} (hC : 0 ≤ C)
    (hk : 0 ≤ k)
    (h : ∀ᵐ x ∂ν, |w x| ≤ C * (k + |a x| + |b x| + |c x|)) :
    ‖w‖ ≤ C * (k * ‖(memLp_const (1 : ℝ) : MemLp (fun _ : X => (1 : ℝ)) 2 ν).toLp _‖ + ‖a‖ + ‖b‖ +
        ‖c‖) := by
  have hL : LipschitzWith 1 fun r : ℝ => |r| := lipschitzWith_one_norm
  set o : Lp ℝ 2 ν := (memLp_const (1 : ℝ) : MemLp (fun _ : X => (1 : ℝ)) 2 ν).toLp _
  let A := nem (ν := ν) fun r => |r|
  have hA : ∀ u, ‖A u‖ ≤ ‖u‖ := fun u => by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [nem_ae hL u] with x hx
    rw [hx, Real.norm_eq_abs, abs_abs, Real.norm_eq_abs]
  have h1 : ‖w‖ ≤ ‖C • (k • o + A a + A b + A c)‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [h, Lp.coeFn_smul C (k • o + A a + A b + A c), Lp.coeFn_add (k • o + A a + A b)
        (A c),
      Lp.coeFn_add (k • o + A a) (A b), Lp.coeFn_add (k • o) (A a), Lp.coeFn_smul k o,
      MemLp.coeFn_toLp (memLp_const (1 : ℝ) : MemLp (fun _ : X => (1 : ℝ)) 2 ν), nem_ae hL a,
          nem_ae hL b, nem_ae hL c]
      with x h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    rw [h1, Pi.smul_apply, h2, Pi.add_apply, h3, Pi.add_apply, h4, Pi.add_apply, h5, Pi.smul_apply,
        h6, h7, h8, h9]
    simp only [smul_eq_mul, mul_one, Real.norm_eq_abs]
    exact h0.trans (le_abs_self _)
  refine h1.trans ?_
  rw [norm_smul, Real.norm_of_nonneg hC]
  refine mul_le_mul_of_nonneg_left ?_ hC
  refine (norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ?_ (hA a))) (hA b))) (hA c))
  rw [norm_smul, Real.norm_of_nonneg hk]

open Classical in
/-- The proliferation operator on `L²`. -/
private noncomputable def nq (P : ℝ → ℝ) (χ K : ℝ) (x : Lp ℝ 2 ν × Lp ℝ 2 ν × Lp ℝ 2 ν) : Lp ℝ 2
    ν :=
  if h : MemLp (fun y => qK P χ K (x.1 y) (x.2.1 y) (x.2.2 y)) 2 ν then h.toLp _ else 0

open Classical in
/-- Multiplication of a control by `h(φ)`. -/
private noncomputable def mh (h : ℝ → ℝ) (p U : Lp ℝ 2 ν) : Lp ℝ 2 ν :=
  if hm : MemLp (fun y => h (p y) * U y) 2 ν then hm.toLp _ else 0

variable [IsFiniteMeasure ν]

private theorem nq_ae {P : ℝ → ℝ} {B : ℝ} (hP : ∀ r, |P r| ≤ B) (hPc : Continuous P) (χ : ℝ) {K : ℝ}
    (hK : 0 ≤ K) (x : Lp ℝ 2 ν × Lp ℝ 2 ν × Lp ℝ 2 ν) :
    ⇑(nq P χ K x) =ᵐ[ν] fun y => qK P χ K (x.1 y) (x.2.1 y) (x.2.2 y) := by
  have hm : MemLp (fun y => qK P χ K (x.1 y) (x.2.1 y) (x.2.2 y)) 2 ν := by
    have m1 := Lp.memLp x.1
    have m2 := Lp.memLp x.2.1
    have m3 := Lp.memLp x.2.2
    refine MemLp.mono' ((((memLp_const (1 : ℝ)).add m1.abs).add m2.abs).add m3.abs |>.const_mul
        (B * (1 + |χ|))) ?_
      (.of_forall fun y => qK_le hP χ hK _ _ _)
    have c := (cl_lip K).continuous
    exact (hPc.comp_aestronglyMeasurable m2.aestronglyMeasurable).mul
      (((c.comp_aestronglyMeasurable m3.aestronglyMeasurable).add
        ((aestronglyMeasurable_const.sub
            (c.comp_aestronglyMeasurable m2.aestronglyMeasurable)).const_mul χ)).sub
        (c.comp_aestronglyMeasurable m1.aestronglyMeasurable))
  rw [nq, dite_eq_left_of_eq_true (eq_true hm)]
  exact MemLp.coeFn_toLp hm

private theorem nq_lip {P : ℝ → ℝ} {B : ℝ} (hP : ∀ r, |P r| ≤ B) {L : ℝ≥0} (hL : LipschitzWith L P)
    (χ : ℝ) {K : ℝ}
    (hK : 0 ≤ K) : ∃ C : ℝ≥0, LipschitzWith C (nq P χ K : Lp ℝ 2 ν × Lp ℝ 2 ν × Lp ℝ 2 ν →
        Lp ℝ 2 ν) := by
  obtain ⟨C, hC, h⟩ := qK_lip hP hL χ hK
  refine ⟨Real.toNNReal (C * 3), LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  have h0 : ∀ᵐ z ∂ν, |(nq P χ K x - nq P χ K y : Lp ℝ 2 ν) z| ≤
      C * (0 + |(x.1 - y.1 : Lp ℝ 2 ν) z| + |(x.2.1 - y.2.1 : Lp ℝ 2 ν) z| +
          |(x.2.2 - y.2.2 : Lp ℝ 2 ν) z|) := by
    filter_upwards [Lp.coeFn_sub (nq P χ K x) (nq P χ K y), nq_ae hP hL.continuous χ hK x,
        nq_ae hP hL.continuous χ hK y,
      Lp.coeFn_sub x.1 y.1, Lp.coeFn_sub x.2.1 y.2.1, Lp.coeFn_sub x.2.2 y.2.2] with z a b c d e f
    rw [a, Pi.sub_apply, b, c, d, e, f, zero_add]
    exact h _ _ _ _ _ _
  have h1 := norm_le_lin hC le_rfl h0
  refine h1.trans ?_
  rw [zero_mul, zero_add, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have a1 : ‖x.1 - y.1‖ ≤ ‖x - y‖ := norm_fst_le (x - y)
  have a2 : ‖x.2.1 - y.2.1‖ ≤ ‖x - y‖ := (norm_fst_le (x - y).2).trans (norm_snd_le (x - y))
  have a3 : ‖x.2.2 - y.2.2‖ ≤ ‖x - y‖ := (norm_snd_le (x - y).2).trans (norm_snd_le (x - y))
  linarith

omit [IsFiniteMeasure ν] in
private theorem mh_ae {h : ℝ → ℝ} {B : ℝ} (hh : ∀ r, |h r| ≤ B) (hc : Continuous h)
    (p U : Lp ℝ 2 ν) :
    ⇑(mh h p U) =ᵐ[ν] fun y => h (p y) * U y := by
  have hm : MemLp (fun y => h (p y) * U y) 2 ν := by
    refine (Lp.memLp U).of_le_mul (c := B)
      ((hc.comp_aestronglyMeasurable (Lp.memLp p).aestronglyMeasurable).mul
          (Lp.memLp U).aestronglyMeasurable)
      (.of_forall fun y => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hh _) (norm_nonneg _)
  rw [mh, dite_eq_left_of_eq_true (eq_true hm)]
  exact MemLp.coeFn_toLp hm

omit [IsFiniteMeasure ν] in
private theorem mh_norm {h : ℝ → ℝ} {B : ℝ} (hh : ∀ r, |h r| ≤ B) (hc : Continuous h)
    (p U : Lp ℝ 2 ν) :
    ‖mh h p U‖ ≤ B * ‖U‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [mh_ae hh hc p U] with y hy
  rw [hy, norm_mul]
  exact mul_le_mul_of_nonneg_right (hh _) (norm_nonneg _)

omit [IsFiniteMeasure ν] in
private theorem mh_sub {h : ℝ → ℝ} {B : ℝ} (hh : ∀ r, |h r| ≤ B) (hc : Continuous h)
    (p U V : Lp ℝ 2 ν) :
    mh h p (U - V) = mh h p U - mh h p V := by
  refine Lp.ext ?_
  filter_upwards [mh_ae hh hc p U, mh_ae hh hc p V, mh_ae hh hc p (U - V), Lp.coeFn_sub (mh h p U)
      (mh h p V),
    Lp.coeFn_sub U V] with y a b c d e
  rw [c, d, Pi.sub_apply, a, b, e, Pi.sub_apply]; ring

omit [IsFiniteMeasure ν] in
private theorem mh_cont {h : ℝ → ℝ} {B : ℝ} (hh : ∀ r, |h r| ≤ B) (hc : Continuous h)
    (p : Lp ℝ 2 ν) :
    Continuous (mh h p) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hh 0)
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal B) fun U V => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, ← mh_sub hh hc, Real.coe_toNNReal _ hB]
  exact mh_norm hh hc _ _

omit [IsFiniteMeasure ν] in
private theorem mh_lip {h : ℝ → ℝ} {B : ℝ} (hh : ∀ r, |h r| ≤ B) {L : ℝ≥0} (hL : LipschitzWith L h)
    {U : Lp ℝ 2 ν} {b : ℝ}
    (hU : ∀ᵐ x ∂ν, |U x| ≤ b) (p p' : Lp ℝ 2 ν) : ‖mh h p U - mh h p' U‖ ≤ L * b * ‖p - p'‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [mh_ae hh hL.continuous p U, mh_ae hh hL.continuous p' U, Lp.coeFn_sub (mh h p U)
      (mh h p' U),
    Lp.coeFn_sub p p', hU] with y a b' c d e
  rw [c, Pi.sub_apply, a, b', d, Pi.sub_apply, ← sub_mul, norm_mul]
  have h1 : ‖h (p y) - h (p' y)‖ ≤ L * ‖p y - p' y‖ := by
    have := hL.dist_le_mul (p y) (p' y); rwa [dist_eq_norm, dist_eq_norm] at this
  calc _ ≤ L * ‖p y - p' y‖ * b := mul_le_mul h1 e (abs_nonneg _) (by positivity)
    _ = _ := by ring

end L2

end

/-! ### Sup bounds and comparison -/

section

open MeasureTheory Set Filter
open scoped Topology NNReal RealInnerProductSpace ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

variable {Ω : Set (E 3)} [IsFiniteMeasure (volume.restrict Ω)]

/-- **`L^∞` bound** for `κ u' + A u = r` with `r` bounded in `L²(Ω)`. -/
private theorem sup_est (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hC : ConeCover Ω) {κ T : ℝ}
    (hκ : 0 < κ)
    (hT : 0 ≤ T) : ∃ K, 0 ≤ K ∧ ∀ (R : ℝ) (_ : 0 ≤ R) (M : ℝ) (_ : 0 ≤ M) (u u' z r : ℝ → HL Ω)
      (_ : Traj (Neu Ω) 0 T u u' z) (_ : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), κ • u' t + z t = r t)
      (_ : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ‖r t‖ ≤ R) (_ : ∀ᵐ x ∂(volume.restrict Ω), |u 0 x| ≤
          M),
      ∀ t ∈ Icc 0 T, ∀ᵐ x ∂(volume.restrict Ω), |u t x| ≤ M + K * R := by
  obtain ⟨D, hD, h⟩ := heat_dual hΩ hb hC hκ hT
  have hκi : 0 < κ⁻¹ := inv_pos.2 hκ
  refine ⟨D * (4 * (κ⁻¹ * T) ^ (1 / 4 : ℝ)), by
      positivity, fun R hR M hM u u' z r hu e hr h0 t ht => ?_⟩
  rcases ht.1.eq_or_lt with h00 | h00
  · rw [← h00]
    filter_upwards [h0] with x hx
    have : 0 ≤ D * (4 * (κ⁻¹ * T) ^ (1 / 4 : ℝ)) * R := by positivity
    linarith
  refine abs_le_of_dual hΩ fun v₀ w₀ hv => ?_
  obtain ⟨w, hw1, -, hw3⟩ := h R hR u u' z r hu e hr t ⟨h00, ht.2⟩ v₀ w₀ hv
  have h1 := inner_le_L1 (w := w) h0
  set m := ∫ x in Ω, |v₀ x|
  have hm : 0 ≤ m := integral_nonneg fun _ => abs_nonneg _
  have h2 : |⟪u t, v₀⟫| ≤ |⟪u t, v₀⟫ - ⟪u 0, w⟫| + |⟪u 0, w⟫| := by
    simpa using abs_add_le (⟪u t, v₀⟫ - ⟪u 0, w⟫) ⟪u 0, w⟫
  have h3 : M * ∫ x in Ω, |w x| ≤ M * m := mul_le_mul_of_nonneg_left hw1 hM
  have h4 : (κ⁻¹ * t) ^ (1 / 4 : ℝ) ≤ (κ⁻¹ * T) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left ht.2 hκi.le) (by norm_num)
  have h5 : R * D * (4 * (κ⁻¹ * t) ^ (1 / 4 : ℝ)) * m ≤ R * D * (4 * (κ⁻¹ * T) ^ (1 / 4 : ℝ)) * m :=
      by gcongr
  linarith

/-- **Sup-norm interpolation** on the domain of the Neumann operator. -/
private theorem sup_interp (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hC : ConeCover Ω) : ∃ D,
    0 ≤ D ∧
    ∀ (u z : HL Ω) (_ : (u, z) ∈ Neu Ω) (t : ℝ) (_ : t ∈ Ioc (0 : ℝ) 1), ∀ᵐ x ∂(volume.restrict Ω),
      |u x| ≤ D * (t ^ (-(3 / 4) : ℝ) * ‖u‖ + 4 * t ^ (1 / 4 : ℝ) * ‖z‖) := by
  obtain ⟨D, hD, h⟩ := heat_dual hΩ hb hC one_pos (zero_le_one (α := ℝ))
  refine ⟨D, hD, fun u z huz t ht => abs_le_of_dual hΩ fun v₀ w₀ hv => ?_⟩
  have hTr : Traj (Neu Ω) 0 1 (fun _ => u) (fun _ => 0) (fun _ => z) :=
    ⟨Prim.const 1 u, MemLp.zero, memLp_const z, .of_forall fun _ => by simpa [yG] using huz⟩
  obtain ⟨w, -, hw2, hw3⟩ := h ‖z‖ (norm_nonneg _) _ _ _ (fun _ => z) hTr (.of_forall fun _ => by
      simp)
    (.of_forall fun _ => le_rfl) t ht v₀ w₀ hv
  simp only [inv_one, one_mul] at hw2 hw3
  set m := ∫ x in Ω, |v₀ x|
  have h2 : |⟪u, v₀⟫| ≤ |⟪u, v₀⟫ - ⟪u, w⟫| + |⟪u, w⟫| := by
    simpa using abs_add_le (⟪u, v₀⟫ - ⟪u, w⟫) ⟪u, w⟫
  have h3 : |⟪u, w⟫| ≤ ‖u‖ * (D * t ^ (-(3 / 4) : ℝ) * m) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hw2 (norm_nonneg _))
  linarith

/-- **Comparison principle** in the form needed for the phase variable. -/
private theorem comparison (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {β T : ℝ} (hβ : 0 < β)
    (hT : 0 ≤ T)
    {f g : ℝ → ℝ} {Lf : ℝ≥0} (hf : LipschitzWith Lf f) {Lg : ℝ≥0} (hg : LipschitzWith Lg g)
        (hgm : Monotone g)
    {φ φ' z r : ℝ → HL Ω} (hφ : Traj (Neu Ω) 0 T φ φ' z)
    (e : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), β • φ' t + z t + nem f (φ t) = r t)
    (hs : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ∀ᵐ x ∂(volume.restrict Ω), g (φ t x) *
        (r t x - f (φ t x)) ≤ 0)
    (h0 : ∀ᵐ x ∂(volume.restrict Ω), prm g (φ 0 x) = 0) (hg0 : ∀ r, 0 ≤ prm g r) {t : ℝ}
        (ht : t ∈ Icc 0 T) :
    ∀ᵐ x ∂(volume.restrict Ω), prm g (φ t x) = 0 := by
  have hP : Pot (Neu Ω) (nem g) (pot g) 0 := pot_Pot hΩ hb hg le_rfl (by simpa using hgm)
  have h1 := (hP.prim hT hφ.prim).le_of_deriv_le (Prim.const T (0 : ℝ)) (by
    filter_upwards [e, hφ.graph, hs] with s h1 h2 h3
    have a1 := hP.yG_graph le_rfl h2
    have a2 : ⟪nem g (φ s), r s - nem f (φ s)⟫ ≤ 0 := by
      rw [inner_HL (nem_ae hg (φ s)) (Lp.coeFn_sub (r s) (nem f (φ s)))]
      refine integral_nonpos_of_ae ?_
      filter_upwards [h3, nem_ae hf (φ s)] with x b1 b2
      rw [Pi.sub_apply, b2]; exact b1
    have a3 : β * ⟪nem g (φ s), φ' s⟫ = ⟪nem g (φ s), r s - nem f (φ s)⟫ - ⟪z s, nem g (φ s)⟫ := by
      rw [← inner_smul_right, real_inner_comm (nem g (φ s)) (z s), ← inner_sub_right, ← h1]
      congr 1; abel
    have a4 : β * ⟪nem g (φ s), φ' s⟫ ≤ 0 := by linarith
    by_contra hcon
    push Not at hcon
    linarith [mul_pos hβ hcon]) ht
  have h2 : pot g (φ 0) = 0 := by
    rw [pot, integral_congr_ae h0, integral_zero]
  simp only [sub_self, h2, sub_zero] at h1
  have h3 : ∫ x in Ω, prm g (φ t x) = 0 := le_antisymm h1 (integral_nonneg fun x => hg0 _)
  exact (integral_eq_zero_iff_of_nonneg (fun x => hg0 _) (prm_int hg (φ t))).1 h3

end

/-! ### The truncated potential -/

section

open MeasureTheory Set Filter
open scoped Topology NNReal RealInnerProductSpace ContDiff ENNReal
open Domains.Biology.CancerGenomics.ChemotacticTumourControl

/-- The derivative of the potential, truncated to `[a, b]`. -/
private noncomputable def fab (M : Model) (a b r : ℝ) : ℝ := deriv M.F (max a (min r b))

section Interval

variable (M : Model)

private theorem J_open : IsOpen M.interval :=
  (isOpen_lt continuous_const continuous_coe_real_ereal).inter (isOpen_lt continuous_coe_real_ereal
      continuous_const)

private theorem J_mem {a b r : ℝ} (ha : a ∈ M.interval) (hb : b ∈ M.interval)
    (h : r ∈ Icc a b) : r ∈
    M.interval :=
  ⟨ha.1.trans_le (EReal.coe_le_coe_iff.2 h.1), (EReal.coe_le_coe_iff.2 h.2).trans_lt hb.2⟩

private theorem J_convex : Convex ℝ M.interval :=
  (ordConnected_iff.2 fun _ ha _ hb _ _ h => J_mem M ha hb h).convex

variable {M} (hM : M.Assumptions)
include hM

private theorem J_zero : (0 : ℝ) ∈ M.interval :=
    ⟨by simpa using hM.rMinus_neg, by simpa using hM.rPlus_pos⟩

private theorem F_split {r : ℝ} (hr : r ∈ M.interval) :
    deriv M.F r = deriv (fun r => (M.F₁ r).toReal) r + deriv M.F₂ r := by
  have h1 : DifferentiableAt ℝ (fun r => (M.F₁ r).toReal) r :=
    (hM.F₁_contDiffOn.contDiffAt ((J_open M).mem_nhds hr)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ M.F₂ r := hM.F₂_contDiff.differentiable (by simp) r
  exact deriv_add h1 h2

private theorem F_smooth : ContDiffOn ℝ 5 M.F M.interval :=
    hM.F₁_contDiffOn.add hM.F₂_contDiff.contDiffOn

private theorem F₁_mono : MonotoneOn (deriv fun r => (M.F₁ r).toReal) M.interval := by
  refine ConvexOn.monotoneOn_deriv ⟨J_convex M, fun x hx y hy a b ha hb hab => ?_⟩ fun r hr =>
    (hM.F₁_contDiffOn.contDiffAt ((J_open M).mem_nhds hr)).differentiableAt (by simp)
  have h1 := hM.F₁_convex x y a b ha hb hab
  have n1 : ENNReal.ofReal a * M.F₁ x ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hM.F₁_ne_top x hx)
  have n2 : ENNReal.ofReal b * M.F₁ y ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hM.F₁_ne_top y hy)
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨n1, n2⟩) h1
  rw [ENNReal.toReal_add n1 n2, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal hb] at h2
  exact h2

/-- Structure of the truncated derivative, with a semiconvexity constant that does not depend on
the truncation. -/
private theorem fab_props : ∃ c : ℝ, 0 ≤ c ∧ ∀ a ∈ M.interval, ∀ b ∈ M.interval, a ≤ b →
    (∃ L : ℝ≥0, LipschitzWith L (fab M a b)) ∧ Monotone fun r => fab M a b r + c * r := by
  obtain ⟨K, hK⟩ := hM.F₂_deriv_lipschitz
  refine ⟨K, K.2, fun a ha b hb hab => ⟨?_, fun r s hrs => ?_⟩⟩
  · have hsub : Icc a b ⊆ M.interval := fun r hr => J_mem M ha hb hr
    have h1 : ContDiffOn ℝ 1 (deriv M.F) (Icc a b) :=
      ((F_smooth hM).deriv_of_isOpen (J_open M) (by norm_num)).mono hsub
    obtain ⟨L, hL⟩ := h1.exists_lipschitzOnWith (by simp) (convex_Icc a b) isCompact_Icc
    have h2 : LipschitzWith 1 fun r : ℝ => max a (min r b) :=
        (LipschitzWith.id.min_const b).const_max a
    refine ⟨L * 1, LipschitzWith.of_dist_le_mul fun r s => ?_⟩
    have hm : ∀ r, max a (min r b) ∈ Icc a b :=
        fun r => ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
    refine (hL.dist_le_mul _ (hm r) _ (hm s)).trans ?_
    rw [NNReal.coe_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h2.dist_le_mul r s) L.2
  · set r' := max a (min r b)
    set s' := max a (min s b)
    have hr' : r' ∈ M.interval := J_mem M ha hb ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
    have hs' : s' ∈ M.interval := J_mem M ha hb ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
    have hrs' : r' ≤ s' := max_le_max le_rfl (min_le_min hrs le_rfl)
    have h1 := F₁_mono hM hr' hs' hrs'
    have h2 : |deriv M.F₂ r' - deriv M.F₂ s'| ≤ K * |r' - s'| := by
      simpa [Real.dist_eq] using hK.dist_le_mul r' s'
    have h3 : |r' - s'| ≤ s - r := by
      have h4 : LipschitzWith 1 fun r : ℝ => max a (min r b) :=
          (LipschitzWith.id.min_const b).const_max a
      have := h4.dist_le_mul r s
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_sub_comm r s, abs_of_nonneg
          (sub_nonneg.2 hrs)] at this
      exact this
    simp only [fab]
    rw [F_split hM hr', F_split hM hs']
    have h5 := mul_le_mul_of_nonneg_left h3 K.coe_nonneg
    have h6 := (abs_le.1 (h2.trans h5)).2
    linarith

omit hM in
private theorem fab_eq {a b r : ℝ} (h : r ∈ Icc a b) : fab M a b r = deriv M.F r := by
  rw [fab, min_eq_left h.2, max_eq_right h.1]

omit hM in
private theorem bdd_of {P : ℝ → ℝ} (h : ∀ k ≤ 3, ∃ C : ℝ, ∀ r, |iteratedDeriv k P r| ≤ C) : ∃ B, 0 ≤
    B ∧
    ∀ r, |P r| ≤ B := by
  obtain ⟨B, hB⟩ := h 0 (by norm_num)
  simp only [iteratedDeriv_zero] at hB
  exact ⟨B, (abs_nonneg _).trans (hB 0), hB⟩

/-- The range of the initial phase stays inside a compact subinterval that contains `0`. -/
private theorem φ₀_range : ∃ a ∈ M.interval, ∃ b ∈ M.interval, a ≤ 0 ∧ 0 ≤ b ∧
    ∀ x ∈ closure M.Ω, M.φ₀ x ∈ Icc a b := by
  have hc : IsCompact (closure M.Ω) := hM.domain.isBounded.isCompact_closure
  have hne : (closure M.Ω).Nonempty := hM.domain.isConnected.nonempty.closure
  obtain ⟨x, hx, hxm⟩ := hc.exists_isMinOn hne hM.φ₀_continuousOn
  obtain ⟨y, hy, hym⟩ := hc.exists_isMaxOn hne hM.φ₀_continuousOn
  have h0 := J_zero hM
  refine ⟨min 0 (M.φ₀ x), ?_, max 0 (M.φ₀ y), ?_, min_le_left _ _, le_max_left _ _, fun w hw =>
    ⟨(min_le_right _ _).trans (hxm hw), (hym hw).trans (le_max_right _ _)⟩⟩
  · rcases min_choice 0 (M.φ₀ x) with h | h
    · rw [h]; exact h0
    · rw [h]; exact hM.φ₀_mem x hx
  · rcases max_choice 0 (M.φ₀ y) with h | h
    · rw [h]; exact h0
    · rw [h]; exact hM.φ₀_mem y hy

end Interval

/-- The positive part above level `b`. -/
private noncomputable def gp (b r : ℝ) : ℝ := max (r - b) 0

private theorem gp_lip (b : ℝ) : LipschitzWith 1 (gp b) := by
  have h : LipschitzWith 1 fun r : ℝ => r - b := LipschitzWith.of_dist_le_mul fun x y => by simp
  exact h.max_const 0

private theorem gp_mono (b : ℝ) : Monotone (gp b) := fun x y h => max_le_max (by linarith) le_rfl

private theorem gp_prm {b : ℝ} (hb : 0 ≤ b) (r : ℝ) : 0 ≤ prm (gp b) r ∧ (r ≤ b → prm (gp b) r =
    0) ∧
    (prm (gp b) r = 0 → r ≤ b) := by
  have hz : ∀ s ≤ b, gp b s = 0 := fun s hs => max_eq_right (by linarith)
  have h0 : ∀ r ≤ b, prm (gp b) r = 0 := fun r hr => by
    rw [prm, intervalIntegral.integral_congr (g := fun _ => 0) fun s hs => ?_]
    · simp
    · exact hz s ((mem_uIcc.1 hs).elim (fun h => h.2.trans hr) fun h => h.2.trans hb)
  have h1 : ∀ r, b < r → prm (gp b) r = (r - b) ^ 2 / 2 := fun r hr => by
    have hi : ∀ x y, IntervalIntegrable (gp b) volume x y :=
        fun x y => (gp_lip b).continuous.intervalIntegrable x y
    have e1 : prm (gp b) r = prm (gp b) b + ∫ s in b..r, gp b s :=
      (intervalIntegral.integral_add_adjacent_intervals (hi 0 b) (hi b r)).symm
    have e2 : ∫ s in b..r, gp b s = ∫ s in b..r, (s - b) :=
        intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le hr.le] at hs
      exact max_eq_left (by linarith [hs.1])
    rw [e1, h0 b le_rfl, e2, intervalIntegral.integral_sub (by simp) (by simp), integral_id]
    simp; ring
  refine ⟨?_, h0 r, fun h => ?_⟩
  · rcases le_or_gt r b with hr | hr
    · rw [h0 r hr]
    · rw [h1 r hr]; positivity
  · by_contra hcon
    push Not at hcon
    rw [h1 r hcon] at h
    have : 0 < (r - b) ^ 2 := by have := sub_pos.2 hcon; positivity
    linarith

/-- The negative part below level `a`. -/
private noncomputable def gn (a r : ℝ) : ℝ := - gp (-a) (-r)

private theorem gn_lip (a : ℝ) : LipschitzWith 1 (gn a) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have := (gp_lip (-a)).dist_le_mul (-x) (-y)
  simp only [gn]
  rw [dist_neg_neg] at this ⊢
  exact this

private theorem gn_mono (a : ℝ) : Monotone (gn a) :=
    fun _ _ h => neg_le_neg (gp_mono _ (neg_le_neg h))

private theorem gn_prm_eq (a r : ℝ) : prm (gn a) r = prm (gp (-a)) (-r) := by
  rw [prm, prm]
  simp only [gn]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg (fun s => gp (-a) s),
      neg_zero,
    intervalIntegral.integral_symm, neg_neg]

end

/-! ### Truncated solutions and their energy bounds -/

section

open MeasureTheory Set Filter
open scoped Topology NNReal RealInnerProductSpace ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (MemH1On)
open MathlibExt.Analysis.PDE.NeumannCylinder
open Domains.Biology.CancerGenomics.ChemotacticTumourControl

/-- A solution of the truncated system as a curve in `L²(Ω)`. -/
private structure HS (M : Model) (K a b Um : ℝ) (μ μ' zμ φ φ' zφ σ σ' zσ U₁ U₂ : ℝ → HL M.Ω) : Prop
    where
  sys : Sys (Neu M.Ω) 0 M.T M.α M.β M.χ (nem (fab M a b)) μ μ' zμ φ φ' zφ σ σ' zσ
    (fun t => nq M.P M.χ K (μ t, φ t, σ t) - mh M.h (φ t) (U₁ t))
    (fun t => U₂ t - nq M.P M.χ K (μ t, φ t, σ t))
  iμ : ⇑(μ 0) =ᵐ[volume.restrict M.Ω] M.μ₀
  iφ : ⇑(φ 0) =ᵐ[volume.restrict M.Ω] M.φ₀
  iσ : ⇑(σ 0) =ᵐ[volume.restrict M.Ω] M.σ₀
  bU : ∀ᵐ t ∂(volume.restrict (Ioc 0 M.T)), (∀ᵐ x ∂(volume.restrict M.Ω), |U₁ t x| ≤ Um) ∧
    ∀ᵐ x ∂(volume.restrict M.Ω), |U₂ t x| ≤ Um

section Init

variable {M : Model} (hM : M.Assumptions)
include hM

private theorem fin_dom : IsFiniteMeasure (volume.restrict M.Ω) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hM.domain.isBounded.measure_lt_top⟩

private theorem h1_Vs {u : E 3 → ℝ} (hu : MemH1On M.Ω u) : ∃ p, (hu.1.toLp u, p) ∈ Vs M.Ω := by
  choose D hD using hu.2
  exact ⟨_, Vs_of_weak (domain_isOpen hM.domain) (coneCover hM.domain) hu.1 (fun i => (hD i).1)
      fun i => (hD i).2⟩

/-- The initial phase belongs to the domain of the Neumann operator. -/
private theorem φ₀_Neu : ∃ z, (hM.φ₀_memW0.1.toLp M.φ₀, z) ∈ Neu M.Ω := by
  obtain ⟨h1, D, L, hD, hL, h2⟩ := hM.φ₀_memW0
  have hV := Vs_of_weak (domain_isOpen hM.domain) (coneCover hM.domain) h1 (fun i => (hD i).1)
      fun i => (hD i).2
  have hL' : MemLp (fun x => - L x) 2 (volume.restrict M.Ω) := hL.neg
  refine ⟨hL'.toLp _, mem_Neu_of_tst hV fun v => ?_⟩
  rw [inner_VL (MemLp.coeFn_toLp _) (jet_snd v), inner_HL (MemLp.coeFn_toLp _) (jet_fst v)]
  have h3 := h2 v.1 ⟨v.2.1, v.2.2, subset_univ _⟩
  simp only [inner_eq_sum, gr_apply, neg_mul]
  rw [integral_neg, h3, neg_neg]

end Init

private theorem one_bound {Ω : Set (E 3)} [IsFiniteMeasure (volume.restrict Ω)] {U : HL Ω} {b : ℝ}
    (h : ∀ᵐ x ∂(volume.restrict Ω), |U x| ≤ b) :
    ‖U‖ ≤ b * ‖(memLp_const (1 : ℝ) : MemLp (fun _ : E 3 => (1 : ℝ)) 2 (volume.restrict Ω)).toLp
        _‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [h, MemLp.coeFn_toLp (memLp_const (1 : ℝ) : MemLp (fun _ : E 3 => (1 : ℝ)) 2
      (volume.restrict Ω))]
    with x h1 h2
  rw [h2, norm_one, mul_one]
  exact h1

/-- Growth of the source terms. -/
private theorem hs_grow {M : Model} (hM : M.Assumptions) {Um : ℝ} (hUm : 0 ≤ Um) : ∃ C₀, 0 ≤ C₀ ∧
    ∀ K, 0 ≤ K → ∀ m p s U₁ U₂ : HL M.Ω, (∀ᵐ x ∂(volume.restrict M.Ω), |U₁ x| ≤ Um) →
      (∀ᵐ x ∂(volume.restrict M.Ω), |U₂ x| ≤ Um) →
      ‖nq M.P M.χ K (m, p, s) - mh M.h p U₁‖ ≤ C₀ * (1 + ‖m‖ + ‖p‖ + ‖s‖) ∧
      ‖U₂ - nq M.P M.χ K (m, p, s)‖ ≤ C₀ * (1 + ‖m‖ + ‖p‖ + ‖s‖) := by
  have := fin_dom hM
  obtain ⟨BP, hBP0, hBP⟩ := bdd_of hM.P_bounded
  obtain ⟨Bh, hBh0, hBh⟩ := bdd_of hM.h_bounded
  set o := ‖(memLp_const (1 : ℝ) : MemLp (fun _ : E 3 => (1 : ℝ)) 2 (volume.restrict M.Ω)).toLp _‖
      with ho
  have ho0 : 0 ≤ o := norm_nonneg _
  set A := BP * (1 + |M.χ|) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A * (1 + o) + Bh * (Um * o) + Um * o, by positivity, fun K hK m p s U₁ U₂ h1 h2 => ?_⟩
  have q1 : ‖nq M.P M.χ K (m, p, s)‖ ≤ A * (1 * o + ‖m‖ + ‖p‖ + ‖s‖) := by
    refine norm_le_lin hA0 zero_le_one ?_
    filter_upwards [nq_ae hBP hM.P_contDiff.continuous M.χ hK (m, p, s)] with x hx
    rw [hx]
    exact qK_le hBP M.χ hK _ _ _
  have q2 : ‖mh M.h p U₁‖ ≤ Bh * (Um * o) := (mh_norm hBh hM.h_contDiff.continuous p U₁).trans
    (mul_le_mul_of_nonneg_left (one_bound h1) hBh0)
  have q3 := one_bound h2
  set S := ‖m‖ + ‖p‖ + ‖s‖ with hS
  have hS0 : 0 ≤ S := by positivity
  have q4 : A * (1 * o + ‖m‖ + ‖p‖ + ‖s‖) ≤ A * (1 + o) * (1 + S) := by
    have h3 : 0 ≤ o * S := mul_nonneg ho0 hS0
    have h4 : 1 * o + ‖m‖ + ‖p‖ + ‖s‖ ≤ (1 + o) * (1 + S) := by
      rw [hS] at h3 ⊢
      linarith
    exact (mul_le_mul_of_nonneg_left h4 hA0).trans_eq (by ring)
  have q5 : Bh * (Um * o) ≤ Bh * (Um * o) * (1 + S) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
  have q6 : Um * o ≤ Um * o * (1 + S) := le_mul_of_one_le_right (by positivity) (by linarith)
  have e : 1 + ‖m‖ + ‖p‖ + ‖s‖ = 1 + S := by rw [hS]; ring
  have q7 : 0 ≤ Bh * (Um * o) * (1 + S) := by positivity
  have q8 : 0 ≤ Um * o * (1 + S) := by positivity
  rw [e]
  constructor
  · refine (norm_sub_le _ _).trans ?_
    linarith
  · refine (norm_sub_le _ _).trans ?_
    linarith

/-- Bounds of the initial data and of the nonlinearity at them, uniform in the truncation. -/
private theorem init_bounds {M : Model} (hM : M.Assumptions) (h𝒢 : SA (Neu M.Ω)) {a₀ b₀ : ℝ}
    (ha₀ : a₀ ∈
    M.interval)
    (hb₀ : b₀ ∈ M.interval) (ha0 : a₀ ≤ 0) (hb0 : 0 ≤ b₀) (hφr : ∀ x ∈ closure M.Ω, M.φ₀ x ∈
        Icc a₀ b₀) :
    ∃ M₀, 0 ≤ M₀ ∧ ∀ m p s : HL M.Ω, ⇑m =ᵐ[volume.restrict M.Ω] M.μ₀ → ⇑p =ᵐ[volume.restrict M.Ω]
        M.φ₀ →
      ⇑s =ᵐ[volume.restrict M.Ω] M.σ₀ → (InitB h𝒢 M₀ m ∧ InitB h𝒢 M₀ p ∧ InitB h𝒢 M₀ s) ∧
      (∃ z₀, (p, z₀) ∈ Neu M.Ω ∧ ‖z₀‖ ≤ M₀) ∧ ∀ a b L, LipschitzWith L (fab M a b) → a ≤ a₀ → b₀ ≤
          b →
        ‖nem (fab M a b) (0 : HL M.Ω)‖ ≤ M₀ ∧ ‖nem (fab M a b) p‖ ≤ M₀ := by
  have hfin := fin_dom hM
  have hΩ := domain_isOpen hM.domain
  obtain ⟨pμ, hpμ⟩ := h1_Vs hM hM.μ₀_memH1
  obtain ⟨pσ, hpσ⟩ := h1_Vs hM hM.σ₀_memH1
  obtain ⟨z₀, hz₀⟩ := φ₀_Neu hM
  obtain ⟨pφ, hpφ, -⟩ := id hz₀
  obtain ⟨M₁, hM₁⟩ := InitB_of_Vs h𝒢 hpμ
  obtain ⟨M₂, hM₂⟩ := InitB_of_Vs h𝒢 hpσ
  obtain ⟨M₃, hM₃⟩ := InitB_of_Vs h𝒢 hpφ
  have p1 : 0 ≤ M₁ := (norm_nonneg _).trans hM₁.1
  have p2 : 0 ≤ M₂ := (norm_nonneg _).trans hM₂.1
  have p3 : 0 ≤ M₃ := (norm_nonneg _).trans hM₃.1
  have p4 := norm_nonneg z₀
  have hdc : ContinuousOn (deriv M.F) (Icc a₀ b₀) :=
    ((F_smooth hM).continuousOn_deriv_of_isOpen (J_open M) (by norm_num)).mono fun r hr =>
        J_mem M ha₀ hb₀ hr
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hdc
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨ha0, hb0⟩)
  obtain ⟨o, ho⟩ : ∃ o, o = ‖(memLp_const (1 : ℝ) : MemLp (fun _ : E 3 => (1 : ℝ)) 2
    (volume.restrict M.Ω)).toLp _‖ := ⟨_, rfl⟩
  have ho0 : 0 ≤ o := ho ▸ norm_nonneg _
  have hBo : 0 ≤ B * o := mul_nonneg hB0 ho0
  refine ⟨M₁ + M₂ + M₃ + B * o + ‖z₀‖, by linarith, fun m p s hm hp hs => ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · rw [show m = hM.μ₀_memH1.1.toLp M.μ₀ from Lp.ext (hm.trans (MemLp.coeFn_toLp _).symm)]
    exact hM₁.mono (by linarith)
  · rw [show p = hM.φ₀_memW0.1.toLp M.φ₀ from Lp.ext (hp.trans (MemLp.coeFn_toLp _).symm)]
    exact hM₃.mono (by linarith)
  · rw [show s = hM.σ₀_memH1.1.toLp M.σ₀ from Lp.ext (hs.trans (MemLp.coeFn_toLp _).symm)]
    exact hM₂.mono (by linarith)
  · refine ⟨z₀, ?_, by linarith⟩
    rw [show p = hM.φ₀_memW0.1.toLp M.φ₀ from Lp.ext (hp.trans (MemLp.coeFn_toLp _).symm)]
    exact hz₀
  · intro a b L hL haa hbb
    constructor
    · refine (one_bound (b := B) ?_).trans (by rw [← ho]; linarith)
      filter_upwards [nem_ae hL (0 : HL M.Ω), Lp.coeFn_zero ℝ 2 (volume.restrict M.Ω)] with x h1 h2
      rw [h1, h2, Pi.zero_apply, fab_eq ⟨haa.trans ha0, hb0.trans hbb⟩]
      exact hB 0 ⟨ha0, hb0⟩
    · refine (one_bound (b := B) ?_).trans (by rw [← ho]; linarith)
      filter_upwards [nem_ae hL p, hp, self_mem_ae_restrict hΩ.measurableSet] with x h1 h2 hx
      have h3 := hφr x (subset_closure hx)
      rw [h1, h2, fab_eq ⟨haa.trans h3.1, h3.2.trans hbb⟩]
      exact hB _ h3

/-- Uniform energy bounds for the truncated solutions. -/
private theorem unif₁ {M : Model} (hM : M.Assumptions) {Um : ℝ} (hUm : 0 ≤ Um) {a₀ b₀ : ℝ}
    (ha₀ : a₀ ∈
    M.interval)
    (hb₀ : b₀ ∈ M.interval) (ha0 : a₀ ≤ 0) (hb0 : 0 ≤ b₀) (hφr : ∀ x ∈ closure M.Ω, M.φ₀ x ∈
        Icc a₀ b₀) :
    ∃ C D R : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ R ∧ ∀ K a b, 0 ≤ K → a ∈ M.interval → b ∈ M.interval → a ≤ a₀ →
        b₀ ≤ b →
      ∀ μ μ' zμ φ φ' zφ σ σ' zσ U₁ U₂ : ℝ → HL M.Ω, HS M K a b Um μ μ' zμ φ φ' zφ σ σ' zσ U₁ U₂ →
      (BT M.T C μ μ' zμ ∧ BT M.T C φ φ' zφ ∧ BT M.T C σ σ' zσ) ∧
      (∀ s ∈ Icc 0 M.T, ∀ t ∈ Icc 0 M.T, ‖φ t - φ s‖ ≤ D * |t - s|) ∧
      (∀ t ∈ Icc 0 M.T, ∃ z, (φ t, z) ∈ Neu M.Ω ∧ ‖z‖ ≤ D) ∧
      (∀ᵐ t ∂(volume.restrict (Ioc 0 M.T)), ‖(nq M.P M.χ K (μ t, φ t, σ t) - mh M.h (φ t)
          (U₁ t)) - φ' t‖ ≤ R) ∧
      ∀ᵐ t ∂(volume.restrict (Ioc 0 M.T)), ‖M.χ • zφ t + (U₂ t - nq M.P M.χ K (μ t, φ t, σ t))‖ ≤
          R := by
  have hfin := fin_dom hM
  have hΩ := domain_isOpen hM.domain
  have h𝒢 := Neu_SA hΩ
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨c, hc, hfab⟩ := fab_props hM
  obtain ⟨C₀, hC₀, hgrow⟩ := hs_grow hM hUm
  obtain ⟨M₀, hM0, hini⟩ := init_bounds hM h𝒢 ha₀ hb₀ ha0 hb0 hφr
  have hT := hM.T_pos
  obtain ⟨C, hC, hap⟩ := apriori h𝒢 (χ := M.χ) hT.le hM.α_pos hM.β_pos hc hC₀ hM0
  obtain ⟨D, hD, hlip⟩ := lipschitz_time h𝒢 (α := M.α) (χ := M.χ) hT hM.β_pos hc hC hM0
  refine ⟨C, D, C₀ * (1 + 3 * C) + (1 + |M.χ|) * D, hC, hD, by positivity, ?_⟩
  intro K a b hK ha hb' haa hbb μ μ' zμ φ φ' zφ σ σ' zσ U₁ U₂ h
  obtain ⟨⟨L, hL⟩, hmono⟩ := hfab a ha b hb' (haa.trans (ha0.trans (hb0.trans hbb)))
  have hP := pot_Pot hΩ hM.domain.isBounded hL hc hmono
  obtain ⟨⟨i1, i2, i3⟩, ⟨z₀, hz₀, hz₀M⟩, i4⟩ := hini _ _ _ h.iμ h.iφ h.iσ
  obtain ⟨f0, fφ⟩ := i4 a b L hL haa hbb
  have hgr : Grow M.T C₀ μ φ σ (fun t => nq M.P M.χ K (μ t, φ t, σ t) - mh M.h (φ t) (U₁ t))
      (fun t => U₂ t - nq M.P M.χ K (μ t, φ t, σ t)) := by
    filter_upwards [h.bU] with t ht
    exact hgrow K hK _ _ _ _ _ ht.1 ht.2
  have hBT := hap 0 le_rfl _ _ hP _ _ _ _ _ _ _ _ _ _ _ h.sys hgr i1 i2 i3 f0 fφ
  have hLT := hlip _ _ hP _ _ _ _ _ _ _ _ _ _ _ h.sys hBT.1 hBT.2.1 hBT.2.2 z₀ hz₀ hz₀M fφ
  have hsm : ∀ᵐ t ∂(volume.restrict (Ioc 0 M.T)), C₀ * (1 + ‖μ t‖ + ‖φ t‖ + ‖σ t‖) ≤ C₀ *
      (1 + 3 * C) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' : t ∈ Icc 0 M.T := ⟨ht.1.le, ht.2⟩
    exact mul_le_mul_of_nonneg_left (by
        linarith [hBT.1.sup t ht', hBT.2.1.sup t ht', hBT.2.2.sup t ht']) hC₀
  have hχD : 0 ≤ |M.χ| * D := by positivity
  refine ⟨hBT, hLT.1, hLT.2.2, ?_, ?_⟩
  · filter_upwards [hgr, hsm, hLT.2.1] with t h1 h2 h3
    refine (norm_sub_le _ _).trans ?_
    linarith [h1.1]
  · filter_upwards [hgr, hsm, hLT.2.1] with t h1 h2 h3
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    linarith [h1.2, mul_le_mul_of_nonneg_left h3.2 (abs_nonneg M.χ)]

end

/-! ### Uniform bounds and separation -/

section

open MeasureTheory Set Filter
open scoped Topology NNReal RealInnerProductSpace ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.NeumannCylinder
open Domains.Biology.CancerGenomics.ChemotacticTumourControl

private theorem top_bdd {X : Type*} [MeasurableSpace X] {ν : Measure X} {f : X → ℝ}
    (hf : MemLp f ⊤ ν) :
    ∃ B, 0 ≤ B ∧ ∀ᵐ x ∂ν, |f x| ≤ B := by
  refine ⟨(eLpNorm f ⊤ ν).toReal, ENNReal.toReal_nonneg, ?_⟩
  have h1 := ae_le_eLpNormEssSup (f := f) (μ := ν)
  rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at h1
  filter_upwards [h1] with x hx
  have h2 := ENNReal.toReal_mono hf.ne hx
  simpa using h2

/-- **Uniform bounds and separation** for the truncated solutions. -/
private theorem unif {M : Model} (hM : M.Assumptions) {Um : ℝ} (hUm : 0 ≤ Um) :
    ∃ K₀ a₁ b₁ C D : ℝ, 0 ≤ K₀ ∧ a₁ ∈ M.interval ∧ b₁ ∈ M.interval ∧ a₁ ≤ 0 ∧ 0 ≤ b₁ ∧ 0 ≤ C ∧ 0 ≤
        D ∧
      (∀ x ∈ closure M.Ω, M.φ₀ x ∈ Icc a₁ b₁) ∧
      ∀ K a b, 0 ≤ K → a ∈ M.interval → b ∈ M.interval → a ≤ a₁ → b₁ ≤ b →
      ∀ μ μ' zμ φ φ' zφ σ σ' zσ U₁ U₂ : ℝ → HL M.Ω, HS M K a b Um μ μ' zμ φ φ' zφ σ σ' zσ U₁ U₂ →
      (BT M.T C μ μ' zμ ∧ BT M.T C φ φ' zφ ∧ BT M.T C σ σ' zσ) ∧
      (∀ s ∈ Icc 0 M.T, ∀ t ∈ Icc 0 M.T, ‖φ t - φ s‖ ≤ D * |t - s|) ∧
      (∀ t ∈ Icc 0 M.T, ∃ z, (φ t, z) ∈ Neu M.Ω ∧ ‖z‖ ≤ D) ∧
      ∀ t ∈ Icc 0 M.T, ∀ᵐ x ∂(volume.restrict M.Ω), |μ t x| ≤ K₀ ∧ |σ t x| ≤ K₀ ∧ φ t x ∈
          Icc a₁ b₁ := by
  have hfin := fin_dom hM
  have hΩ := domain_isOpen hM.domain
  have hb := hM.domain.isBounded
  have hcone := coneCover hM.domain
  have hT := hM.T_pos.le
  obtain ⟨a₀, ha₀, b₀, hb₀, ha0, hb0, hφr⟩ := φ₀_range hM
  obtain ⟨C, D, R, hC, hD, hR, h₁⟩ := unif₁ hM hUm ha₀ hb₀ ha0 hb0 hφr
  obtain ⟨Kμ, hKμ, hμ⟩ := sup_est hΩ hb hcone hM.α_pos hT
  obtain ⟨Kσ, hKσ, hσ⟩ := sup_est hΩ hb hcone one_pos hT
  obtain ⟨Bμ, hBμ, hμ₀⟩ := top_bdd hM.μ₀_bdd
  obtain ⟨Bσ, hBσ, hσ₀⟩ := top_bdd hM.σ₀_bdd
  set K₀ := (Bμ + Kμ * R) + (Bσ + Kσ * R) with hK₀
  have q1 : 0 ≤ Bμ + Kμ * R := by positivity
  have q2 : 0 ≤ Bσ + Kσ * R := by positivity
  have hK0 : 0 ≤ K₀ := add_nonneg q1 q2
  set G := (1 + |M.χ|) * K₀ with hG
  obtain ⟨b', hb', hb'F⟩ := hM.deriv_F_upper G
  obtain ⟨a', ha', ha'F⟩ := hM.deriv_F_lower (-G)
  have ha1 : min a₀ a' ∈ M.interval :=
      by rcases min_choice a₀ a' with h | h <;> rw [h] <;> assumption
  have hb1 : max b₀ b' ∈ M.interval :=
      by rcases max_choice b₀ b' with h | h <;> rw [h] <;> assumption
  refine ⟨K₀, min a₀ a', max b₀ b', C, D, hK0, ha1, hb1, (min_le_left _ _).trans ha0,
      hb0.trans (le_max_left _ _),
    hC, hD, fun x hx => ⟨(min_le_left _ _).trans (hφr x hx).1, (hφr x hx).2.trans
        (le_max_left _ _)⟩, ?_⟩
  intro K a b hK ha hbJ haa hbb μ μ' zμ φ φ' zφ σ σ' zσ U₁ U₂ h
  obtain ⟨hBT, hlip, hdom, hr1, hr2⟩ := h₁ K a b hK ha hbJ (haa.trans (min_le_left _ _))
      ((le_max_left _ _).trans hbb)
    _ _ _ _ _ _ _ _ _ _ _ h
  obtain ⟨_, _, hfab⟩ := fab_props hM
  have hab : a ≤ b :=
      haa.trans ((min_le_left _ _).trans (ha0.trans (hb0.trans ((le_max_left _ _).trans hbb))))
  obtain ⟨⟨L, hL⟩, -⟩ := hfab a ha b hbJ hab
  have sμ := hμ R hR Bμ hBμ _ _ _ _ h.sys.hμ (by
    filter_upwards [h.sys.e1] with t ht
    rw [← ht, add_right_comm, add_sub_cancel_right]) hr1 (by
    filter_upwards [h.iμ, hμ₀] with x h1 h2; rw [h1]; exact h2)
  have sσ := hσ R hR Bσ hBσ _ _ _ _ h.sys.hσ (by
    filter_upwards [h.sys.e3] with t ht
    rw [← ht, one_smul]) hr2 (by
    filter_upwards [h.iσ, hσ₀] with x h1 h2; rw [h1]; exact h2)
  have hgb : ∀ t ∈ Icc 0 M.T, ∀ᵐ x ∂(volume.restrict M.Ω), |(μ t + M.χ • σ t : HL M.Ω) x| ≤ G := by
    intro t ht
    filter_upwards [sμ t ht, sσ t ht, Lp.coeFn_add (μ t) (M.χ • σ t), Lp.coeFn_smul M.χ (σ t)]
        with x h1 h2 h3 h4
    rw [h3, Pi.add_apply, h4, Pi.smul_apply, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, hG, add_mul, one_mul]
    exact add_le_add (h1.trans (by rw [hK₀]; linarith)) (mul_le_mul_of_nonneg_left
        (h2.trans (by rw [hK₀]; linarith)) (abs_nonneg _))
  have hφ0 : ∀ᵐ x ∂(volume.restrict M.Ω), φ 0 x ∈ Icc (min a₀ a') (max b₀ b') := by
    filter_upwards [h.iφ, self_mem_ae_restrict hΩ.measurableSet] with x h1 hx
    rw [h1]
    exact ⟨(min_le_left _ _).trans (hφr x (subset_closure hx)).1,
        (hφr x (subset_closure hx)).2.trans (le_max_left _ _)⟩
  have hb1' : 0 ≤ max b₀ b' := hb0.trans (le_max_left _ _)
  have ha1' : 0 ≤ -(min a₀ a') := by linarith [(min_le_left a₀ a').trans ha0]
  have up := fun t (ht : t ∈ Icc 0 M.T) => comparison hΩ hb hM.β_pos hT hL (gp_lip (max b₀ b'))
      (gp_mono _) h.sys.hφ h.sys.e2 (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    filter_upwards [hgb s ⟨hs.1.le, hs.2⟩] with x hx
    rcases le_or_gt (φ s x) (max b₀ b') with h1 | h1
    · rw [show gp (max b₀ b') (φ s x) = 0 from max_eq_right (by linarith), zero_mul]
    · refine mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) ?_
      have h2 : max a (min (φ s x) b) ∈ Icc (max b₀ b') b :=
        ⟨(le_min h1.le hbb).trans (le_max_right _ _), max_le hab (min_le_right _ _)⟩
      have h3 := hb'F _ (J_mem M hb1 hbJ h2) ((le_max_right _ _).trans h2.1)
      have h4 := (abs_le.1 hx).2
      rw [fab]; linarith) (by
    filter_upwards [hφ0] with x hx using (gp_prm hb1' _).2.1 hx.2) (fun r => (gp_prm hb1' r).1) ht
  have lo := fun t (ht : t ∈ Icc 0 M.T) => comparison hΩ hb hM.β_pos hT hL (gn_lip (min a₀ a'))
      (gn_mono _) h.sys.hφ h.sys.e2 (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    filter_upwards [hgb s ⟨hs.1.le, hs.2⟩] with x hx
    rcases le_or_gt (min a₀ a') (φ s x) with h1 | h1
    · rw [show gn (min a₀ a') (φ s x) = 0 from by
        rw [gn, gp, max_eq_right (by linarith), neg_zero], zero_mul]
    · refine mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (le_max_right _ _)) ?_
      have h2 : max a (min (φ s x) b) ∈ Icc a (min a₀ a') :=
        ⟨le_max_left _ _, max_le haa ((min_le_left _ _).trans h1.le)⟩
      have h3 := ha'F _ (J_mem M ha ha1 h2) (h2.2.trans (min_le_right _ _))
      have h4 := (abs_le.1 hx).1
      rw [fab]; linarith) (by
    filter_upwards [hφ0] with x hx
    rw [gn_prm_eq]
    exact (gp_prm ha1' _).2.1 (by linarith [hx.1])) (fun r => by
        rw [gn_prm_eq]; exact (gp_prm ha1' _).1) ht
  refine ⟨hBT, hlip, hdom, fun t ht => ?_⟩
  filter_upwards [sμ t ht, sσ t ht, up t ht, lo t ht] with x h1 h2 h3 h4
  rw [gn_prm_eq] at h4
  exact ⟨h1.trans (by rw [hK₀]; linarith), h2.trans (by rw [hK₀]; linarith),
    ⟨by linarith [(gp_prm ha1' _).2.2 h4], (gp_prm hb1' _).2.2 h3⟩⟩

end

/-! ### Existence of truncated solutions -/

section

open MeasureTheory Set Filter
open scoped Topology NNReal RealInnerProductSpace ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.NeumannCylinder
open Domains.Biology.CancerGenomics.ChemotacticTumourControl

/-- **Existence of a truncated solution** for given bounded controls. -/
private theorem hs_exists {M : Model} (hM : M.Assumptions) {Um : ℝ} (hUm : 0 ≤ Um) {K a b : ℝ}
    (hK : 0 ≤ K)
    (ha : a ∈ M.interval) (hb : b ∈ M.interval) (hab : a ≤ b) {V₁ V₂ : ℝ → HL M.Ω}
    (hV₁ : MemLp V₁ 2 (volume.restrict (Ioc 0 M.T)))
        (hV₂ : MemLp V₂ 2 (volume.restrict (Ioc 0 M.T)))
    (hbV : ∀ᵐ t ∂(volume.restrict (Ioc 0 M.T)), (∀ᵐ x ∂(volume.restrict M.Ω), |V₁ t x| ≤ Um) ∧
      ∀ᵐ x ∂(volume.restrict M.Ω), |V₂ t x| ≤ Um) :
    ∃ μ μ' zμ φ φ' zφ σ σ' zσ, HS M K a b Um μ μ' zμ φ φ' zφ σ σ' zσ V₁ V₂ := by
  have hfin := fin_dom hM
  have hΩ := domain_isOpen hM.domain
  have h𝒢 := Neu_SA hΩ
  have hcone := coneCover hM.domain
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨BP, hBP0, hBP⟩ := bdd_of hM.P_bounded
  obtain ⟨Bh, hBh0, hBh⟩ := bdd_of hM.h_bounded
  obtain ⟨LP, hLP⟩ := hM.P_lipschitz
  obtain ⟨Lh, hLh⟩ := hM.h_lipschitz
  obtain ⟨c, hc, hfab⟩ := fab_props hM
  obtain ⟨⟨L, hL⟩, hmono⟩ := hfab a ha b hb hab
  have hP := pot_Pot hΩ hM.domain.isBounded hL hc hmono
  obtain ⟨C₀, hC₀, hgrow⟩ := hs_grow hM hUm
  -- everywhere defined bounded measurable versions of the controls
  let W₁ : ℝ → HL M.Ω := fun t => nem (cl Um) (hV₁.aestronglyMeasurable.mk V₁ t)
  let W₂ : ℝ → HL M.Ω := fun t => nem (cl Um) (hV₂.aestronglyMeasurable.mk V₂ t)
  have mW₁ : StronglyMeasurable W₁ :=
    (nem_lip (cl_lip Um)).continuous.comp_stronglyMeasurable
        hV₁.aestronglyMeasurable.stronglyMeasurable_mk
  have mW₂ : StronglyMeasurable W₂ :=
    (nem_lip (cl_lip Um)).continuous.comp_stronglyMeasurable
        hV₂.aestronglyMeasurable.stronglyMeasurable_mk
  have bnem : ∀ U : HL M.Ω, ∀ᵐ x ∂(volume.restrict M.Ω), |nem (cl Um) U x| ≤ Um := fun U => by
    filter_upwards [nem_ae (cl_lip Um) U] with x hx
    rw [hx]; exact cl_abs_le hUm _
  have hW : ∀ {V : ℝ → HL M.Ω} (hV : MemLp V 2 (volume.restrict (Ioc 0 M.T))),
      (∀ᵐ t ∂(volume.restrict (Ioc 0 M.T)), ∀ᵐ x ∂(volume.restrict M.Ω), |V t x| ≤ Um) →
      ∀ᵐ t ∂(volume.restrict (Ioc 0 M.T)), nem (cl Um) (hV.aestronglyMeasurable.mk V t) = V t := by
    intro V hV hbd
    filter_upwards [hV.aestronglyMeasurable.ae_eq_mk, hbd] with t h1 h2
    rw [← h1]
    refine Lp.ext ?_
    filter_upwards [nem_ae (cl_lip Um) (V t), h2] with x h3 h4
    rw [h3]; exact cl_eq h4
  have eW₁ := hW hV₁ (hbV.mono fun _ h => h.1)
  have eW₂ := hW hV₂ (hbV.mono fun _ h => h.2)
  obtain ⟨Cq, hCq⟩ := nq_lip (ν := volume.restrict M.Ω) hBP hLP M.χ hK
  let n₁ : ℝ → HL M.Ω × HL M.Ω × HL M.Ω → HL M.Ω := fun t x => nq M.P M.χ K x - mh M.h x.2.1 (W₁ t)
  let n₂ : ℝ → HL M.Ω × HL M.Ω × HL M.Ω → HL M.Ω := fun t x => W₂ t - nq M.P M.χ K x
  have u1 : UL n₁ := by
    refine UL.sub ⟨Cq, fun _ => hCq⟩ ⟨Real.toNNReal (Lh * Um), fun t => LipschitzWith.of_dist_le_mul
        fun x y => ?_⟩
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    refine (mh_lip hBh hLh (bnem _) x.2.1 y.2.1).trans (mul_le_mul_of_nonneg_left ?_ (by
        positivity))
    exact (norm_fst_le (x - y).2).trans (norm_snd_le (x - y))
  have u2 : UL n₂ := UL.sub ⟨0, fun t => LipschitzWith.const _⟩ ⟨Cq, fun _ => hCq⟩
  obtain ⟨pμ, hpμ⟩ := h1_Vs hM hM.μ₀_memH1
  obtain ⟨pσ, hpσ⟩ := h1_Vs hM hM.σ₀_memH1
  obtain ⟨z₀, pφ, hpφ, -⟩ := φ₀_Neu hM
  obtain ⟨M₁, hM₁⟩ := InitB_of_Vs h𝒢 hpμ
  obtain ⟨M₂, hM₂⟩ := InitB_of_Vs h𝒢 hpσ
  obtain ⟨M₃, hM₃⟩ := InitB_of_Vs h𝒢 hpφ
  have p1 : 0 ≤ M₁ := (norm_nonneg _).trans hM₁.1
  have p2 : 0 ≤ M₂ := (norm_nonneg _).trans hM₂.1
  have p3 : 0 ≤ M₃ := (norm_nonneg _).trans hM₃.1
  obtain ⟨μ, μ', zμ, φ, φ', zφ, σ, σ', zσ, hS, i1, i2, i3⟩ := exists_sys h𝒢 (Neu_Cpt hΩ hcone) (χ :=
      M.χ) hM.T_pos.le
    hM.α_pos hM.β_pos hC₀ hP u1 u2
    (fun x => stronglyMeasurable_const.sub
        ((mh_cont hBh hM.h_contDiff.continuous x.2.1).comp_stronglyMeasurable mW₁))
    (fun x => mW₂.sub stronglyMeasurable_const)
    (fun t x => (hgrow K hK x.1 x.2.1 x.2.2 (W₁ t) (W₂ t) (bnem _) (bnem _)).1)
    (fun t x => (hgrow K hK x.1 x.2.1 x.2.2 (W₁ t) (W₂ t) (bnem _) (bnem _)).2)
    (M := M₁ + M₂ + M₃) (hM₁.mono (by linarith)) (hM₃.mono (by linarith)) (hM₂.mono (by linarith))
  have ae1 : (fun t => n₁ t (μ t, φ t, σ t)) =ᵐ[volume.restrict (Ioc 0 M.T)]
      fun t => nq M.P M.χ K (μ t, φ t, σ t) - mh M.h (φ t) (V₁ t) := by
    filter_upwards [eW₁] with t ht
    simp only [n₁, W₁, ht]
  have ae2 : (fun t => n₂ t (μ t, φ t, σ t)) =ᵐ[volume.restrict (Ioc 0 M.T)]
      fun t => V₂ t - nq M.P M.χ K (μ t, φ t, σ t) := by
    filter_upwards [eW₂] with t ht
    simp only [n₂, W₂, ht]
  refine ⟨μ, μ', zμ, φ, φ', zφ, σ, σ', zσ, ⟨hS.hμ, hS.hφ, hS.hσ, hS.hn₁.ae_eq ae1, hS.hn₂.ae_eq ae2,
      ?_, hS.e2, ?_⟩,
    ?_, ?_, ?_, hbV⟩
  · filter_upwards [hS.e1, ae1] with t h1 h2
    rw [h1]; exact h2
  · filter_upwards [hS.e3, ae2] with t h1 h2
    rw [h1]; congr 1
  · rw [i1]; exact MemLp.coeFn_toLp hM.μ₀_memH1.1
  · rw [i2]; exact MemLp.coeFn_toLp hM.φ₀_memW0.1
  · rw [i3]; exact MemLp.coeFn_toLp hM.σ₀_memH1.1

end

/-! ### Testing with products -/

section

open MeasureTheory Set Filter
open scoped Topology NNReal RealInnerProductSpace ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.PDE
open MathlibExt.Analysis.PDE.NeumannCylinder

private theorem Q_measure (Ω : Set (E 3)) (T : ℝ) : (volume.restrict
    (NeumannCylinder.cylinder Ω T) :
    Measure (E 3 × ℝ)) =
    (volume.restrict Ω).prod (volume.restrict (Ioc 0 T)) := by
  rw [NeumannCylinder.cylinder, Measure.volume_eq_prod, ← Measure.prod_restrict,
    Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := T))]

private theorem ae_slice {X : Type*} [MeasurableSpace X] {m : Measure X} {ν : Measure ℝ} [SFinite m]
    [SFinite ν]
    {P : X × ℝ → Prop} (h : ∀ᵐ z ∂(m.prod ν), P z) : ∀ᵐ t ∂ν, ∀ᵐ x ∂m, P (x, t) := by
  have h1 : ∀ᵐ z ∂(ν.prod m), P z.swap := (Measure.measurePreserving_swap (μ := ν) (ν :=
      m)).quasiMeasurePreserving.ae h
  exact Measure.ae_ae_of_ae_prod h1

/-- Smooth compactly supported functions of time, supported in `S`. -/
private def Tm (S : Set ℝ) (θ : ℝ → ℝ) : Prop := ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆
    S

private theorem prod_test {v : E 3 → ℝ} (hv : v ∈ Tst 3) {A : Set (E 3)} (hvA : tsupport v ⊆ A)
    {S : Set ℝ}
    {θ : ℝ → ℝ}
    (hθ : Tm S θ) : IsSpaceTimeTestFunction (A ×ˢ S) fun z : E 3 × ℝ => v z.1 * θ z.2 := by
  have h1 : Function.support (fun z : E 3 × ℝ => v z.1 * θ z.2) ⊆ tsupport v ×ˢ tsupport θ :=
      fun z hz =>
    ⟨subset_tsupport _ (left_ne_zero_of_mul hz), subset_tsupport _ (right_ne_zero_of_mul hz)⟩
  have h2 : tsupport (fun z : E 3 × ℝ => v z.1 * θ z.2) ⊆ tsupport v ×ˢ tsupport θ :=
    closure_minimal h1 ((isClosed_tsupport _).prod (isClosed_tsupport _))
  refine ⟨(hv.1.comp contDiff_fst).mul (hθ.1.comp contDiff_snd), ?_,
      h2.trans (prod_mono hvA hθ.2.2)⟩
  exact HasCompactSupport.of_support_subset_isCompact (hv.2.prod hθ.2.1) h1

private theorem prod_fderiv {v : E 3 → ℝ} (hv : v ∈ Tst 3) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (z : E 3 × ℝ)
    (w : E 3) (s : ℝ) :
    fderiv ℝ (fun z : E 3 × ℝ => v z.1 * θ z.2) z (w, s) = fderiv ℝ v z.1 w * θ z.2 + v z.1 *
        (s * deriv θ z.2) := by
  have h1 : HasFDerivAt (fun z : E 3 × ℝ => v z.1) ((fderiv ℝ v z.1).comp (ContinuousLinearMap.fst ℝ
      (E 3) ℝ)) z :=
    (hv.1.differentiable (by simp) z.1).hasFDerivAt.comp z hasFDerivAt_fst
  have h2 : HasFDerivAt (fun z : E 3 × ℝ => θ z.2) ((fderiv ℝ θ z.2).comp (ContinuousLinearMap.snd ℝ
      (E 3) ℝ)) z :=
    (hθ.differentiable (by simp) z.2).hasFDerivAt.comp z hasFDerivAt_snd
  have h3 : fderiv ℝ θ z.2 s = s * deriv θ z.2 := by
    have h4 : s = s • (1 : ℝ) := by simp
    conv_lhs => rw [h4, map_smul]
    rfl
  rw [show (fun z : E 3 × ℝ => v z.1 * θ z.2) = (fun z => v z.1) * fun z => θ z.2 from rfl,
      (h1.mul h2).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, h3]
  ring

variable {Ω : Set (E 3)} {T : ℝ}

/-- Pairing with a product test function in terms of slices. -/
private theorem slc_pair {f : E 3 × ℝ → ℝ}
    (hf : MemLp f 2 ((volume.restrict Ω).prod (volume.restrict (Ioc 0 T))))
    {a : E 3 → ℝ} (ha : MemLp a 2 (volume.restrict Ω)) {θ : ℝ → ℝ}
        (hθ : MemLp θ 2 (volume.restrict (Ioc 0 T))) :
    ∫ z, f z * (a z.1 * θ z.2) ∂((volume.restrict Ω).prod (volume.restrict (Ioc 0 T))) =
      ∫ t in Ioc 0 T, θ t * ⟪slc (volume.restrict Ω) f t, ha.toLp a⟫ := by
  have hm : MemLp (fun z : E 3 × ℝ => a z.1 * θ z.2) 2 ((volume.restrict Ω).prod
      (volume.restrict (Ioc 0 T))) := by
    have hm0 : AEStronglyMeasurable (fun z : E 3 × ℝ => a z.1 * θ z.2)
        ((volume.restrict Ω).prod (volume.restrict (Ioc 0 T))) :=
      ha.aestronglyMeasurable.comp_fst.mul hθ.aestronglyMeasurable.comp_snd
    rw [memLp_two_iff_integrable_sq hm0]
    refine (ha.integrable_sq.mul_prod hθ.integrable_sq).congr (.of_forall fun z => ?_)
    simp only; ring
  have hi : Integrable (fun z : E 3 × ℝ => f z * (a z.1 * θ z.2)) ((volume.restrict Ω).prod
      (volume.restrict (Ioc 0 T))) :=
    hf.integrable_mul hm
  rw [integral_prod_symm _ hi]
  refine integral_congr_ae ?_
  filter_upwards [slc_ae hf] with t ht
  rw [inner_HL ht (MemLp.coeFn_toLp ha), ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only; ring

/-- The fundamental lemma in time. -/
private theorem time_zero {d : ℝ → ℝ} (hd : MemLp d 2 (volume.restrict (Ioc 0 T)))
    (h : ∀ θ, Tm (Ioo 0 T) θ → ∫ t in Ioc 0 T, θ t * d t = 0) : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
        d t = 0 := by
  have e : (volume.restrict (Ioo 0 T) : Measure ℝ) = volume.restrict (Ioc 0 T) :=
    Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume))
  have h1 : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioo 0 T → d t = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero ?_ fun θ h1 h2 h3 => ?_
    · refine IntegrableOn.locallyIntegrableOn ?_
      rw [IntegrableOn, e]
      exact hd.integrable one_le_two
    · have h4 := h θ ⟨h1, h2, h3⟩
      rw [← e] at h4
      rw [← h4]
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (h3 h), zero_mul]
  rw [← e, ae_restrict_iff' measurableSet_Ioo]
  exact h1

/-- Exchanging quantifiers over a subset of a separable Hilbert space. -/
private theorem ae_all_sep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [SecondCountableTopology H]
    {ν : Measure ℝ} {A : ℝ → H} {S : Set H} (h : ∀ s ∈ S, ∀ᵐ t ∂ν, ⟪A t, s⟫ = 0) :
    ∀ᵐ t ∂ν, ∀ s ∈ S, ⟪A t, s⟫ = 0 := by
  obtain ⟨c, hcS, hc, hcd⟩ := TopologicalSpace.IsSeparable.exists_countable_dense_subset
    (TopologicalSpace.IsSeparable.of_separableSpace S)
  have h1 : ∀ᵐ t ∂ν, ∀ s ∈ c, ⟪A t, s⟫ = 0 := (ae_ball_iff hc).2 fun s hs => h s (hcS hs)
  filter_upwards [h1] with t ht s hs
  have h2 : closure c ⊆ {s | ⟪A t, s⟫ = 0} :=
      closure_minimal ht (isClosed_eq (by fun_prop) continuous_const)
  exact h2 (hcd hs)

/-- Exchanging quantifiers over a subset of a product of separable Hilbert spaces. -/
private theorem ae_all_sep₂ {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [SecondCountableTopology H]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [SecondCountableTopology H']
    {ν : Measure ℝ} {A : ℝ → H} {B : ℝ → H'} {S : Set (H × H')}
    (h : ∀ s ∈ S, ∀ᵐ t ∂ν, ⟪A t, s.1⟫ + ⟪B t, s.2⟫ = 0) :
    ∀ᵐ t ∂ν, ∀ s ∈ S, ⟪A t, s.1⟫ + ⟪B t, s.2⟫ = 0 := by
  obtain ⟨c, hcS, hc, hcd⟩ := TopologicalSpace.IsSeparable.exists_countable_dense_subset
    (TopologicalSpace.IsSeparable.of_separableSpace S)
  have h1 : ∀ᵐ t ∂ν, ∀ s ∈ c, ⟪A t, s.1⟫ + ⟪B t, s.2⟫ = 0 := (ae_ball_iff hc).2 fun s hs =>
      h s (hcS hs)
  filter_upwards [h1] with t ht s hs
  have h2 : closure c ⊆ {s | ⟪A t, s.1⟫ + ⟪B t, s.2⟫ = 0} :=
    closure_minimal ht (isClosed_eq (by fun_prop) continuous_const)
  exact h2 (hcd hs)

end

/-! ### Weak derivatives of time slices -/

section

open MeasureTheory Set Filter
open scoped Topology NNReal RealInnerProductSpace ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.PDE
open MathlibExt.Analysis.PDE.NeumannCylinder

/-- Primitives of time test functions, cut off for negative times. -/
private theorem time_prim {T : ℝ} (hT : 0 < T) {η : ℝ → ℝ} (hη : Tm (Ioo 0 T) η) : ∃ θ,
    Tm (Iio T) θ ∧
    ∀ t ∈ Ioo 0 T, deriv θ t = η t := by
  let N : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, η s
  have hηc := hη.1.continuous
  have hN : ∀ t, HasDerivAt N (η t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hηc.intervalIntegrable _ _)
      (hηc.stronglyMeasurableAtFilter _ _) hηc.continuousAt
  have hNs : ContDiff ℝ ∞ N := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun t => (hN t).differentiableAt, ?_⟩
    rw [show deriv N = η from funext fun t => (hN t).deriv]
    exact hη.1
  obtain ⟨T', hT', hsT'⟩ : ∃ T' < T, ∀ t ∈ tsupport η, t ≤ T' := by
    rcases (tsupport η).eq_empty_or_nonempty with h | h
    · exact ⟨0, hT, fun t ht => by rw [h] at ht; exact absurd ht (notMem_empty t)⟩
    · obtain ⟨s, hs, hm⟩ := hη.2.1.exists_isMaxOn h continuousOn_id
      exact ⟨s, (hη.2.2 hs).2, fun t ht => hm ht⟩
  have hNT : ∀ t, T' ≤ t → N t = N T := fun t ht => by
    have h1 : N T - N t = ∫ s in t..T, η s :=
      intervalIntegral.integral_interval_sub_left (hηc.intervalIntegrable _ _)
          (hηc.intervalIntegrable _ _)
    have h2 : ∫ s in t..T, η s = 0 := by
      refine (intervalIntegral.integral_congr_ae (g := fun _ => 0) ?_).trans (by simp)
      have hne : ∀ᵐ s : ℝ, s ≠ T' := by
        have := (measure_singleton T' : (volume : Measure ℝ) {T'} = 0)
        filter_upwards [compl_mem_ae_iff.2 this] with s hs using hs
      filter_upwards [hne] with s hs hst
      refine image_eq_zero_of_notMem_tsupport fun h => hs (le_antisymm (hsT' s h) ?_)
      rcases le_total t T with h3 | h3
      · rw [uIoc_of_le h3] at hst; exact ht.trans hst.1.le
      · rw [uIoc_of_ge h3] at hst; exact hT'.le.trans hst.1.le
    linarith
  let θ : ℝ → ℝ := fun t => Real.smoothTransition (t + 1) * (N t - N T)
  have hθe : ∀ t, θ t = Real.smoothTransition (t + 1) * (N t - N T) := fun _ => rfl
  have hsupp : Function.support θ ⊆ Icc (-1) T' := fun t ht => by
    by_contra hcon
    refine ht ?_
    rcases not_and_or.1 hcon with h | h
    · rw [hθe, Real.smoothTransition.zero_of_nonpos (by linarith [not_le.1 h]), zero_mul]
    · rw [hθe, hNT t (not_le.1 h).le, sub_self, mul_zero]
  have hts : tsupport θ ⊆ Icc (-1) T' := closure_minimal hsupp isClosed_Icc
  refine ⟨θ, ⟨?_, HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp, fun t ht =>
    (hts ht).2.trans_lt hT'⟩, fun t ht => ?_⟩
  · exact (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
      (hNs.sub contDiff_const)
  · have h1 : θ =ᶠ[𝓝 t] fun t => N t - N T := by
      filter_upwards [Ioi_mem_nhds ht.1] with s hs
      rw [hθe, Real.smoothTransition.one_of_one_le (by linarith [mem_Ioi.1 hs]), one_mul]
    rw [h1.deriv_eq, ((hN t).sub_const _).deriv]

private theorem tm_memLp {T : ℝ} {S : Set ℝ} {θ : ℝ → ℝ} (h : ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
    tsupport θ ⊆ S) :
    MemLp θ 2 (volume.restrict (Ioc 0 T)) := h.1.continuous.memLp_of_hasCompactSupport h.2.1

variable {Ω : Set (E 3)} {T : ℝ} [IsFiniteMeasure (volume.restrict Ω)]

/-- A function with a weak time derivative and an initial value, as an absolutely continuous
curve. -/
private theorem wt_slice (hΩ : IsOpen Ω) (hT : 0 < T) {f g : E 3 × ℝ → ℝ} {f₀ : E 3 → ℝ}
    (h : HasWeakTimeDerivInitial Ω T f g f₀) :
    MemLp (slc (volume.restrict Ω) g) 2 (volume.restrict (Ioc 0 T)) ∧
    ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), slc (volume.restrict Ω) f t =
      h.2.2.1.toLp f₀ + ∫ s in (0 : ℝ)..t, slc (volume.restrict Ω) g s := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨hf, hg, hf₀, hw⟩ := h
  rw [Q_measure] at hf hg hw
  have mf := slc_memLp hf
  have mg := slc_memLp hg
  refine ⟨mg, ?_⟩
  have hi : IntervalIntegrable (slc (volume.restrict Ω) g) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    exact mg.integrable one_le_two
  have hP := Prim.ofIntegral hi (hf₀.toLp f₀)
  set F : ℝ → HL Ω := fun t => hf₀.toLp f₀ + ∫ s in (0 : ℝ)..t, slc (volume.restrict Ω) g s with hF
  have hFc := hP.continuousOn hT.le
  have mF : MemLp F 2 (volume.restrict (Ioc 0 T)) := by
    obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn hFc).isBounded.exists_norm_le
    refine MemLp.of_bound ((hFc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) B
        ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hB _ ⟨t, ⟨ht.1.le, ht.2⟩,
        rfl⟩
  have key : ∀ v ∈ Tst 3, ∀ (hv : MemLp v 2 (volume.restrict Ω)), ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      ⟪slc (volume.restrict Ω) f t - F t, hv.toLp v⟫ = 0 := by
    intro v hv hvm
    refine time_zero ((mf.sub mF).inner_const _) fun η hη => ?_
    obtain ⟨θ, hθ, hθη⟩ := time_prim hT hη
    have h1 := hw _ (prod_test hv (subset_univ _) hθ)
    have hθ' : MemLp (deriv θ) 2 (volume.restrict (Ioc 0 T)) :=
      (hθ.1.continuous_deriv (by simp)).memLp_of_hasCompactSupport hθ.2.1.deriv
    have e1 : ∀ z : E 3 × ℝ, f z * fderiv ℝ (fun z : E 3 × ℝ => v z.1 * θ z.2) z (0, 1) = f z *
        (v z.1 * deriv θ z.2) :=
      fun z => by rw [prod_fderiv hv hθ.1]; simp
    simp only [e1] at h1
    rw [slc_pair hf hvm hθ', slc_pair hg hvm (tm_memLp hθ)] at h1
    have e2 : ∫ x in Ω, f₀ x * (v x * θ 0) = θ 0 * ⟪hf₀.toLp f₀, hvm.toLp v⟫ := by
      rw [inner_HL (MemLp.coeFn_toLp hf₀) (MemLp.coeFn_toLp hvm), ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only; ring
    rw [e2] at h1
    -- integration by parts for the primitive
    have hy : Prim T (fun t => ⟪F t, hvm.toLp v⟫) (fun t => ⟪slc (volume.restrict Ω) g t,
        hvm.toLp v⟫) := by
      have := hP.innerP (Prim.const T (hvm.toLp v)) hT.le
      simpa using this
    have hθP : Prim T θ (deriv θ) := by
      refine ⟨(hθ.1.continuous_deriv (by simp)).intervalIntegrable _ _, fun t _ => ?_⟩
      rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => hθ.1.differentiable (by simp) x)
        ((hθ.1.continuous_deriv (by simp)).intervalIntegrable _ _)]
      ring
    have h2 := (hθP.smul hy hT.le).eq T ⟨hT.le, le_rfl⟩
    have hθT : θ T = 0 := image_eq_zero_of_notMem_tsupport fun h => lt_irrefl T (hθ.2.2 h)
    have i1 : IntervalIntegrable (fun t => θ t * ⟪slc (volume.restrict Ω) g t, hvm.toLp v⟫) volume 0
        T :=
      hy.int.continuousOn_mul hθ.1.continuous.continuousOn
    have i2 : IntervalIntegrable (fun t => deriv θ t * ⟪F t, hvm.toLp v⟫) volume 0 T := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hT.le]
      exact (hθ.1.continuous_deriv (by simp)).continuousOn.mul (hy.continuousOn hT.le)
    simp only [smul_eq_mul, hθT, zero_mul] at h2
    rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_of_le hT.le] at h2
    have hF0 : F 0 = hf₀.toLp f₀ := by simp [F]
    rw [hF0] at h2
    have i3 : Integrable (fun t => deriv θ t * ⟪slc (volume.restrict Ω) f t, hvm.toLp v⟫)
        (volume.restrict (Ioc 0 T)) :=
      hθ'.integrable_mul (mf.inner_const _)
    have i4 : Integrable (fun t => deriv θ t * ⟪F t, hvm.toLp v⟫) (volume.restrict (Ioc 0 T)) :=
      hθ'.integrable_mul (mF.inner_const _)
    have h3 : ∫ t in Ioc 0 T, deriv θ t * ⟪slc (volume.restrict Ω) f t - F t, hvm.toLp v⟫ = 0 := by
      simp only [inner_sub_left, mul_sub]
      rw [integral_sub i3 i4]
      linarith
    refine Eq.trans (integral_congr_ae ?_) h3
    have hoo : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), t ∈ Ioo 0 T := by
      rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := T))]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hoo] with t ht
    rw [hθη t ht]
  have hall := ae_all_sep (A := fun t => slc (volume.restrict Ω) f t - F t)
    (S := {u : HL Ω | ∃ v ∈ Tst 3, tsupport v ⊆ Ω ∧ ⇑u =ᵐ[volume.restrict Ω] v}) (by
      rintro s ⟨v, hv, -, hsv⟩
      have hvm := tst_memLp Ω hv 2
      rw [show s = hvm.toLp v from Lp.ext (hsv.trans (MemLp.coeFn_toLp hvm).symm)]
      exact key v hv hvm)
  filter_upwards [hall] with t ht
  have h4 : ∀ u : HL Ω, ⟪slc (volume.restrict Ω) f t - F t, u⟫ = 0 := fun u =>
    (dense_tst hΩ).induction ht (isClosed_eq (by fun_prop) continuous_const) u
  exact sub_eq_zero.1 (inner_self_eq_zero.1 (h4 _))

omit [IsFiniteMeasure (volume.restrict Ω)] in
/-- A function with a Neumann Laplacian, as a curve in the graph of the Neumann operator. -/
private theorem wn_slice (hΩ : IsOpen Ω) (hC : ConeCover Ω) {f L : E 3 × ℝ → ℝ} {D : Fin 3 →
    E 3 × ℝ → ℝ}
    (h : HasNeumannLaplacian Ω T f D L) :
    MemLp (slc (volume.restrict Ω) L) 2 (volume.restrict (Ioc 0 T)) ∧
    ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), (slc (volume.restrict Ω) f t, - slc (volume.restrict Ω) L
        t) ∈ Neu Ω := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨⟨hf, hD, hw⟩, hL, hN⟩ := h
  rw [Q_measure] at hf hL hw hN
  have hD' := fun i => Q_measure Ω T ▸ hD i
  have mf := slc_memLp hf
  have mL := slc_memLp hL
  have mD := fun i => slc_memLp (hD' i)
  refine ⟨mL, ?_⟩
  -- spatial weak derivatives of the slices
  have hS1 : ∀ i, ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ∀ s ∈ {s : HL Ω × HL Ω | ∃ w ∈ Tst 3,
      tsupport w ⊆ Ω ∧
      ⇑s.1 =ᵐ[volume.restrict Ω] partialDeriv i w ∧ ⇑s.2 =ᵐ[volume.restrict Ω] w},
      ⟪slc (volume.restrict Ω) f t, s.1⟫ + ⟪slc (volume.restrict Ω) (D i) t, s.2⟫ = 0 := by
    intro i
    refine ae_all_sep₂ ?_
    rintro s ⟨w, hwT, hws, hs1, hs2⟩
    have hwm := tst_memLp Ω hwT 2
    have hpm := tst_memLp Ω (partial_tst hwT i) 2
    rw [show s.1 = hpm.toLp _ from Lp.ext (hs1.trans (MemLp.coeFn_toLp hpm).symm),
      show s.2 = hwm.toLp _ from Lp.ext (hs2.trans (MemLp.coeFn_toLp hwm).symm)]
    refine time_zero ((mf.inner_const _).add ((mD i).inner_const _)) fun θ hθ => ?_
    have h1 := hw _ (prod_test hwT hws hθ) i
    have e4 : ∀ z : E 3 × ℝ, f z * fderiv ℝ (fun z : E 3 × ℝ => w z.1 * θ z.2) z
        (EuclideanSpace.single i 1, 0) =
        f z * (partialDeriv i w z.1 * θ z.2) :=
            fun z => by rw [prod_fderiv hwT hθ.1]; simp [partialDeriv]
    simp only [e4] at h1
    rw [slc_pair hf hpm (tm_memLp hθ), slc_pair (hD' i) hwm (tm_memLp hθ)] at h1
    simp only [mul_add]
    have i1 : Integrable (fun t => θ t * ⟪slc (volume.restrict Ω) f t, hpm.toLp _⟫)
        (volume.restrict (Ioc 0 T)) :=
      (tm_memLp hθ).integrable_mul (mf.inner_const _)
    have i2 : Integrable (fun t => θ t * ⟪slc (volume.restrict Ω) (D i) t, hwm.toLp _⟫)
        (volume.restrict (Ioc 0 T)) :=
      (tm_memLp hθ).integrable_mul ((mD i).inner_const _)
    rw [integral_add i1 i2, h1]
    ring
  let p : ℝ → VL Ω := fun t => (vec_memLp fun i => Lp.memLp (slc (volume.restrict Ω) (D i) t)).toLp
      _
  have hp : ∀ t (v : Tst 3), ⟪p t, (jet Ω v).2⟫ = ∑ i, ⟪slc (volume.restrict Ω) (D i) t,
      (tst_memLp Ω (partial_tst v.2 i) 2).toLp _⟫ := by
    intro t v
    have i0 : ∀ i, Integrable (fun x => slc (volume.restrict Ω) (D i) t x * partialDeriv i v.1 x)
        (volume.restrict Ω) :=
      fun i => (Lp.memLp (slc (volume.restrict Ω) (D i) t)).integrable_mul
          (tst_memLp Ω (partial_tst v.2 i) 2)
    rw [inner_VL (MemLp.coeFn_toLp _) (jet_snd v)]
    simp only [inner_eq_sum, gr_apply]
    rw [integral_finsetSum _ fun i _ => i0 i]
    exact Finset.sum_congr rfl fun i _ => (inner_HL (ae_eq_refl _) (MemLp.coeFn_toLp _)).symm
  have hS2 : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ∀ s ∈ range (jet Ω),
      ⟪slc (volume.restrict Ω) L t, s.1⟫ + ⟪p t, s.2⟫ = 0 := by
    refine ae_all_sep₂ ?_
    rintro s ⟨v, rfl⟩
    simp only [hp]
    refine time_zero ((mL.inner_const _).add (memLp_finsetSum _ fun i _ => (mD i).inner_const _))
        fun θ hθ => ?_
    have h1 := hN (fun z => v.1 z.1 * θ z.2) (by
      have := prod_test v.2 (subset_univ _) (S := univ) ⟨hθ.1, hθ.2.1, subset_univ _⟩
      rwa [univ_prod_univ] at this)
    have e4 : ∀ z : E 3 × ℝ, ∑ i, D i z * fderiv ℝ (fun z : E 3 × ℝ => v.1 z.1 * θ z.2) z
        (EuclideanSpace.single i 1, 0) =
        ∑ i, D i z * (partialDeriv i v.1 z.1 * θ z.2) := fun z =>
      Finset.sum_congr rfl fun i _ => by
        rw [prod_fderiv v.2 hθ.1, zero_mul, mul_zero, add_zero]; rfl
    simp only [e4] at h1
    have i1 : ∀ i, Integrable (fun z : E 3 × ℝ => D i z * (partialDeriv i v.1 z.1 * θ z.2))
        ((volume.restrict Ω).prod (volume.restrict (Ioc 0 T))) := fun i => by
      have c1 : Continuous fun z : E 3 × ℝ => partialDeriv i v.1 z.1 * θ z.2 :=
        ((partial_tst v.2 i).1.continuous.comp continuous_fst).mul
            (hθ.1.continuous.comp continuous_snd)
      have c2 := (prod_test (partial_tst v.2 i) (subset_univ _) hθ).2.1
      have c3 : MemLp (fun z : E 3 × ℝ => partialDeriv i v.1 z.1 * θ z.2) 2
          ((volume.restrict Ω).prod (volume.restrict (Ioc 0 T))) := c1.memLp_of_hasCompactSupport c2
      exact (hD' i).integrable_mul c3
    have i2 : ∀ i, Integrable (fun t => θ t * ⟪slc (volume.restrict Ω) (D i) t,
        (tst_memLp Ω (partial_tst v.2 i) 2).toLp _⟫) (volume.restrict (Ioc 0 T)) := fun i =>
      (tm_memLp hθ).integrable_mul ((mD i).inner_const _)
    have i3 : Integrable (fun t => θ t * ⟪slc (volume.restrict Ω) L t, (jet Ω v).1⟫)
        (volume.restrict (Ioc 0 T)) :=
      (tm_memLp hθ).integrable_mul (mL.inner_const _)
    have h2 : ∫ z, L z * (v.1 z.1 * θ z.2) ∂((volume.restrict Ω).prod (volume.restrict (Ioc 0 T))) =
        ∫ t in Ioc 0 T, θ t * ⟪slc (volume.restrict Ω) L t, (jet Ω v).1⟫ :=
            slc_pair hL (tst_memLp Ω v.2 2) (tm_memLp hθ)
    rw [integral_finsetSum _ fun i _ => i1 i, h2] at h1
    simp only [fun i => slc_pair (hD' i) (tst_memLp Ω (partial_tst v.2 i) 2) (tm_memLp (T := T) hθ)]
        at h1
    simp only [mul_add, Finset.mul_sum]
    rw [integral_add i3 (integrable_finsetSum _ fun i _ => i2 i), h1, integral_finsetSum _
        fun i _ => i2 i]
    ring
  filter_upwards [ae_all_iff.2 hS1, hS2] with t h1 h2
  have hV : (slc (volume.restrict Ω) f t, p t) ∈ Vs Ω := by
    have := Vs_of_weak hΩ hC (Lp.memLp (slc (volume.restrict Ω) f t))
        (fun i => Lp.memLp (slc (volume.restrict Ω) (D i) t))
      fun i w hw => ?_
    · rwa [Lp.toLp_coeFn] at this
    · have hwT : w ∈ Tst 3 := ⟨hw.1, hw.2.1⟩
      have hwm := tst_memLp Ω hwT 2
      have hpm := tst_memLp Ω (partial_tst hwT i) 2
      have h3 := h1 i (hpm.toLp _, hwm.toLp _) ⟨w, hwT, hw.2.2, MemLp.coeFn_toLp hpm,
          MemLp.coeFn_toLp hwm⟩
      have h4 := inner_HL (ae_eq_refl (slc (volume.restrict Ω) f t)) (MemLp.coeFn_toLp hpm)
      have h5 := inner_HL (ae_eq_refl (slc (volume.restrict Ω) (D i) t)) (MemLp.coeFn_toLp hwm)
      rw [← h4, ← h5]
      exact eq_neg_of_add_eq_zero_left h3
  refine mem_Neu_of_tst hV fun v => ?_
  have h3 := h2 _ ⟨v, rfl⟩
  rw [inner_neg_left]
  exact eq_neg_of_add_eq_zero_right h3

end

/-! ### Strong solutions as truncated solutions -/

section

open MeasureTheory Set Filter
open scoped Topology NNReal RealInnerProductSpace ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE
open MathlibExt.Analysis.PDE.NeumannCylinder
open Domains.Biology.CancerGenomics.ChemotacticTumourControl

private theorem closure_Q {M : Model} (hM : M.Assumptions) : closure M.Q = closure M.Ω ×ˢ
    Icc 0 M.T := by
  rw [Model.Q, NeumannCylinder.cylinder, closure_prod_eq, closure_Ioo hM.T_pos.ne]

/-- A curve that agrees almost everywhere with the slices of a continuous function agrees always. -/
private theorem slice_all {Ω : Set (E 3)} (hΩ : IsOpen Ω) {T : ℝ} (hT : 0 < T) {φ : E 3 × ℝ → ℝ}
    (hφ : ContinuousOn φ (closure Ω ×ˢ Icc 0 T)) {F : ℝ → HL Ω} (hF : ContinuousOn F (Icc 0 T))
    (h : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ⇑(F t) =ᵐ[volume.restrict Ω] fun x => φ (x, t)) {t : ℝ}
    (ht : t ∈ Icc 0 T) : ⇑(F t) =ᵐ[volume.restrict Ω] fun x => φ (x, t) := by
  obtain ⟨s, hs, hst⟩ := exists_seq_of_ae hT h ht
  have h1 : Tendsto (fun n => F (s n)) atTop (𝓝 (F t)) := (hF t ht).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hst, .of_forall fun n => ⟨(hs n).1.1.le, (hs n).1.2⟩⟩)
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
  filter_upwards [hae, ae_all_iff.2 fun n => (hs n).2, self_mem_ae_restrict hΩ.measurableSet]
      with x h2 h3 hx
  have h4 : Tendsto (fun n => φ (x, s (ns n))) atTop (𝓝 (φ (x, t))) := by
    refine (hφ (x, t) ⟨subset_closure hx, ht⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨?_, .of_forall fun n =>
      ⟨subset_closure hx, ⟨(hs _).1.1.le, (hs _).1.2⟩⟩⟩)
    exact tendsto_const_nhds.prodMk_nhds (hst.comp hns.tendsto_atTop)
  refine tendsto_nhds_unique h2 (h4.congr fun n => ?_)
  exact (h3 (ns n)).symm

/-- The three equations at a fixed time, from their pointwise forms. -/
private theorem eqs_at {M : Model} (hM : M.Assumptions) {K a b : ℝ} (hK : 0 ≤ K) (hKa : |a| ≤ K)
    (hKb : |b| ≤ K) {L : ℝ≥0}
    (hL : LipschitzWith L (fab M a b)) {m p s dm dp ds lm lp ls U₁ U₂ : HL M.Ω}
    (h : ∀ᵐ x ∂(volume.restrict M.Ω), (M.α * dm x + dp x - lm x = M.P (p x) * M.coupling (m x) (p x)
        (s x) - M.h (p x) * U₁ x ∧
      M.β * dp x - lp x + deriv M.F (p x) = m x + M.χ * s x ∧
      ds x - ls x = -M.χ * lp x - M.P (p x) * M.coupling (m x) (p x) (s x) + U₂ x) ∧
      |m x| ≤ K ∧ |s x| ≤ K ∧ p x ∈ Icc a b) :
    M.α • dm + dp + - lm = nq M.P M.χ K (m, p, s) - mh M.h p U₁ ∧
    M.β • dp + - lp + nem (fab M a b) p = m + M.χ • s ∧
    ds + - ls = M.χ • - lp + (U₂ - nq M.P M.χ K (m, p, s)) := by
  have hfin := fin_dom hM
  obtain ⟨BP, hBP0, hBP⟩ := bdd_of hM.P_bounded
  obtain ⟨Bh, hBh0, hBh⟩ := bdd_of hM.h_bounded
  have q : ∀ᵐ x ∂(volume.restrict M.Ω), nq M.P M.χ K (m, p, s) x = M.P (p x) * M.coupling (m x)
      (p x) (s x) := by
    filter_upwards [nq_ae hBP hM.P_contDiff.continuous M.χ hK (m, p, s), h] with x b1 b2
    have m4 := b2.2.2.2
    have m5 : |p x| ≤ K := abs_le.2 ⟨by linarith [m4.1, (abs_le.1 hKa).1], by
        linarith [m4.2, (abs_le.1 hKb).2]⟩
    rw [b1, qK, cl_eq b2.2.2.1, cl_eq m5, cl_eq b2.2.1, Model.coupling]
  refine ⟨?_, ?_, ?_⟩
  · refine Lp.ext ?_
    filter_upwards [h, q, mh_ae hBh hM.h_contDiff.continuous p U₁, Lp.coeFn_add (M.α • dm + dp)
        (- lm),
      Lp.coeFn_add (M.α • dm) dp, Lp.coeFn_smul M.α dm, Lp.coeFn_neg lm,
      Lp.coeFn_sub (nq M.P M.χ K (m, p, s)) (mh M.h p U₁)] with x b1 b2 b7 b8 b9 b10 b11 b12
    rw [b8, Pi.add_apply, b9, Pi.add_apply, b10, Pi.smul_apply, b11, Pi.neg_apply, b12,
        Pi.sub_apply, b2, b7,
      smul_eq_mul, ← sub_eq_add_neg]
    exact b1.1.1
  · refine Lp.ext ?_
    filter_upwards [h, nem_ae hL p, Lp.coeFn_add (M.β • dp + - lp) (nem (fab M a b) p), Lp.coeFn_add
        (M.β • dp) (- lp),
      Lp.coeFn_smul M.β dp, Lp.coeFn_neg lp, Lp.coeFn_add m (M.χ • s), Lp.coeFn_smul M.χ s]
          with x b1 b5 b6 b7 b8 b9 b10 b11
    rw [b6, Pi.add_apply, b7, Pi.add_apply, b8, Pi.smul_apply, b9, Pi.neg_apply, b5, b10,
        Pi.add_apply, b11, Pi.smul_apply,
      fab_eq b1.2.2.2, smul_eq_mul, smul_eq_mul, ← sub_eq_add_neg]
    exact b1.1.2.1
  · refine Lp.ext ?_
    filter_upwards [h, q, Lp.coeFn_add ds (- ls), Lp.coeFn_neg ls, Lp.coeFn_neg lp,
      Lp.coeFn_add (M.χ • - lp) (U₂ - nq M.P M.χ K (m, p, s)), Lp.coeFn_smul M.χ (- lp),
      Lp.coeFn_sub U₂ (nq M.P M.χ K (m, p, s))] with x b1 b2 b7 b8 b9 b10 b11 b12
    rw [b7, Pi.add_apply, b8, Pi.neg_apply, b10, Pi.add_apply, b11, Pi.smul_apply, b9, Pi.neg_apply,
        b12, Pi.sub_apply,
      b2, smul_eq_mul, ← sub_eq_add_neg, b1.1.2.2]
    ring

/-- The curve of a function with a weak time derivative and a Neumann Laplacian. -/
private theorem to_curve {Ω : Set (E 3)} [IsFiniteMeasure (volume.restrict Ω)] (hΩ : IsOpen Ω)
    (hC : ConeCover Ω) {T : ℝ}
    (hT : 0 < T) {f g L : E 3 × ℝ → ℝ} {f₀ : E 3 → ℝ} {D : Fin 3 → E 3 × ℝ → ℝ}
    (h : HasWeakTimeDerivInitial Ω T f g f₀) (hN : HasNeumannLaplacian Ω T f D L) :
    ∃ F : ℝ → HL Ω, Traj (Neu Ω) 0 T F (slc (volume.restrict Ω) g)
        (fun t => - slc (volume.restrict Ω) L t) ∧
      ⇑(F 0) =ᵐ[volume.restrict Ω] f₀ ∧
      ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), slc (volume.restrict Ω) f t = F t ∧
          ⇑(F t) =ᵐ[volume.restrict Ω] (fun x => f (x, t)) ∧
        ⇑(slc (volume.restrict Ω) g t) =ᵐ[volume.restrict Ω] (fun x => g (x, t)) ∧
        ⇑(slc (volume.restrict Ω) L t) =ᵐ[volume.restrict Ω] fun x => L (x, t) := by
  obtain ⟨d, c⟩ := wt_slice hΩ hT h
  obtain ⟨l, n⟩ := wn_slice hΩ hC hN
  have hi : IntervalIntegrable (slc (volume.restrict Ω) g) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    exact d.integrable one_le_two
  have mf := h.1
  have mg := h.2.1
  have mL := hN.2.1
  rw [Q_measure] at mf mg mL
  refine ⟨fun t => h.2.2.1.toLp f₀ + ∫ s in (0 : ℝ)..t, slc (volume.restrict Ω) g s,
    ⟨Prim.ofIntegral hi _, d, l.neg, ?_⟩, ?_, ?_⟩
  · filter_upwards [c, n] with t a1 a2
    rw [yG, zero_smul, sub_zero, ← a1]
    exact a2
  · simp only [intervalIntegral.integral_same, add_zero]
    exact MemLp.coeFn_toLp h.2.2.1
  · filter_upwards [c, slc_ae mf, slc_ae mg, slc_ae mL] with t a1 a2 a3 a4
    exact ⟨a1, a1 ▸ a2, a3, a4⟩

/-- Every strong solution is a truncated solution for large truncation parameters. -/
private theorem to_HS {M : Model} (hM : M.Assumptions) {u : Control} {Um : ℝ}
    (hu₁ : MemLp u.1 2 (volume.restrict M.Q)) (hu₂ : MemLp u.2 2 (volume.restrict M.Q))
    (hub : ∀ᵐ z ∂(volume.restrict M.Q), |u.1 z| ≤ Um ∧ |u.2 z| ≤ Um) {μ φ σ : SpaceTime → ℝ}
    (h : M.IsStateSolution u μ φ σ) {a₁ b₁ : ℝ} (ha₁ : a₁ ∈ M.interval) (hb₁ : b₁ ∈ M.interval)
        (K₀ : ℝ) :
    ∃ K a b, 0 ≤ K ∧ K₀ ≤ K ∧ a ∈ M.interval ∧ b ∈ M.interval ∧ a ≤ a₁ ∧ b₁ ≤ b ∧
      ∃ m m' zm p p' zp s s' zs : ℝ → HL M.Ω, HS M K a b Um m m' zm p p' zp s s' zs
        (slc (volume.restrict M.Ω) u.1) (slc (volume.restrict M.Ω) u.2) ∧
        (∀ t ∈ Icc 0 M.T, ⇑(p t) =ᵐ[volume.restrict M.Ω] fun x => φ (x, t)) ∧
        ∀ᵐ t ∂(volume.restrict (Ioc 0 M.T)), (⇑(m t) =ᵐ[volume.restrict M.Ω] fun x => μ (x, t)) ∧
          ⇑(s t) =ᵐ[volume.restrict M.Ω] fun x => σ (x, t) := by
  have hfin := fin_dom hM
  have hΩ := domain_isOpen hM.domain
  have hcone := coneCover hM.domain
  have hT := hM.T_pos
  obtain ⟨⟨μt, φt, σt, Lμ, Lφ, Lσ, Dμ, Dφ, Dσ, tμ, tφ, tσ, nμ, nφ, nσ, heq⟩, bμ, bσ, hφc, hφJ⟩ := h
  obtain ⟨Bμ, hBμ, hbμ⟩ := top_bdd bμ
  obtain ⟨Bσ, hBσ, hbσ⟩ := top_bdd bσ
  have hcQ : IsCompact (closure M.Q) := by
    rw [closure_Q hM]; exact hM.domain.isBounded.isCompact_closure.prod isCompact_Icc
  have hneQ : (closure M.Q).Nonempty := by
    rw [closure_Q hM]; exact hM.domain.isConnected.nonempty.closure.prod ⟨0, le_rfl, hT.le⟩
  obtain ⟨z₁, hz₁, hm₁⟩ := hcQ.exists_isMinOn hneQ hφc
  obtain ⟨z₂, hz₂, hm₂⟩ := hcQ.exists_isMaxOn hneQ hφc
  obtain ⟨a, haJ, haa, haφ⟩ : ∃ a ∈ M.interval, a ≤ a₁ ∧ a ≤ φ z₁ := by
    refine ⟨min a₁ (φ z₁), ?_, min_le_left _ _, min_le_right _ _⟩
    rcases min_choice a₁ (φ z₁) with h | h <;> rw [h]
    exacts [ha₁, hφJ _ hz₁]
  obtain ⟨b, hbJ, hbb, hbφ⟩ : ∃ b ∈ M.interval, b₁ ≤ b ∧ φ z₂ ≤ b := by
    refine ⟨max b₁ (φ z₂), ?_, le_max_left _ _, le_max_right _ _⟩
    rcases max_choice b₁ (φ z₂) with h | h <;> rw [h]
    exacts [hb₁, hφJ _ hz₂]
  have hrange : ∀ z ∈ closure M.Q, φ z ∈ Icc a b :=
      fun z hz => ⟨haφ.trans (hm₁ hz), (hm₂ hz).trans hbφ⟩
  obtain ⟨K, hKμ, hKσ, hKa, hKb, hK₀⟩ : ∃ K, Bμ ≤ K ∧ Bσ ≤ K ∧ |a| ≤ K ∧ |b| ≤ K ∧ K₀ ≤ K :=
    ⟨Bμ + Bσ + |a| + |b| + |K₀|, by linarith [abs_nonneg a, abs_nonneg b, abs_nonneg K₀],
      by linarith [abs_nonneg a, abs_nonneg b, abs_nonneg K₀], by
          linarith [abs_nonneg b, abs_nonneg K₀],
      by linarith [abs_nonneg a, abs_nonneg K₀], by
          linarith [abs_nonneg a, abs_nonneg b, le_abs_self K₀]⟩
  have hK : 0 ≤ K := hBμ.trans hKμ
  obtain ⟨m, Tm, m0, hm⟩ := to_curve hΩ hcone hT tμ nμ
  obtain ⟨p, Tp, p0, hp⟩ := to_curve hΩ hcone hT tφ nφ
  obtain ⟨s, Ts, s0, hs⟩ := to_curve hΩ hcone hT tσ nσ
  have hQm : (volume.restrict M.Q : Measure (E 3 × ℝ)) = (volume.restrict M.Ω).prod
      (volume.restrict (Ioc 0 M.T)) :=
    Q_measure M.Ω M.T
  have hinQ : ∀ᵐ z ∂(volume.restrict M.Q), z ∈ M.Q :=
    self_mem_ae_restrict (hΩ.measurableSet.prod measurableSet_Ioo)
  rw [hQm] at heq hbμ hbσ hub hinQ hu₁ hu₂
  have S := ae_slice (heq.and ((hbμ.and hbσ).and (hub.and hinQ)))
  have hUae := (slc_ae hu₁).and (slc_ae hu₂)
  obtain ⟨_, _, hfab⟩ := fab_props hM
  obtain ⟨⟨L, hL⟩, -⟩ := hfab a haJ b hbJ ((haφ.trans (hm₁ hz₂)).trans hbφ)
  have hEq : ∀ᵐ t ∂(volume.restrict (Ioc 0 M.T)),
      M.α • slc (volume.restrict M.Ω) μt t + slc (volume.restrict M.Ω) φt t + -slc
          (volume.restrict M.Ω) Lμ t =
        nq M.P M.χ K (m t, p t, s t) - mh M.h (p t) (slc (volume.restrict M.Ω) u.1 t) ∧
      M.β • slc (volume.restrict M.Ω) φt t + -slc (volume.restrict M.Ω) Lφ t + nem (fab M a b)
          (p t) = m t + M.χ • s t ∧
      slc (volume.restrict M.Ω) σt t + -slc (volume.restrict M.Ω) Lσ t =
          M.χ • -slc (volume.restrict M.Ω) Lφ t +
          (slc (volume.restrict M.Ω) u.2 t - nq M.P M.χ K (m t, p t, s t)) := by
    filter_upwards [S, hm, hp, hs, hUae] with t S1 a1 a2 a3 a4
    refine eqs_at hM hK hKa hKb hL ?_
    filter_upwards [S1, a1.2.1, a1.2.2.1, a1.2.2.2, a2.2.1, a2.2.2.1, a2.2.2.2, a3.2.1, a3.2.2.1,
        a3.2.2.2, a4.1, a4.2]
      with x b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
    rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11]
    exact ⟨b0.1, b0.2.1.1.trans hKμ, b0.2.1.2.trans hKσ, hrange _ (subset_closure b0.2.2.2)⟩
  have hn₁ := (((Tm.du.const_smul M.α).add Tp.du).add Tm.dz).ae_eq (hEq.mono fun t ht => ht.1)
  have hn₂ : MemLp (fun t => slc (volume.restrict M.Ω) u.2 t - nq M.P M.χ K (m t, p t, s t)) 2
      (volume.restrict (Ioc 0 M.T)) := by
    refine ((Ts.du.add Ts.dz).sub (Tp.dz.const_smul M.χ)).ae_eq (hEq.mono fun t ht => ?_)
    have := ht.2.2
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
    rw [this, add_sub_cancel_left]
  have hbU : ∀ᵐ t ∂(volume.restrict (Ioc 0 M.T)),
      (∀ᵐ x ∂(volume.restrict M.Ω), |slc (volume.restrict M.Ω) u.1 t x| ≤ Um) ∧
      ∀ᵐ x ∂(volume.restrict M.Ω), |slc (volume.restrict M.Ω) u.2 t x| ≤ Um := by
    filter_upwards [S, hUae] with t S1 a1
    constructor
    · filter_upwards [S1, a1.1] with x b1 b2; rw [b2]; exact b1.2.2.1.1
    · filter_upwards [S1, a1.2] with x b1 b2; rw [b2]; exact b1.2.2.1.2
  refine ⟨K, a, b, hK, hK₀, haJ, hbJ, haa, hbb, m, _, _, p, _, _, s, _, _,
    ⟨⟨Tm, Tp, Ts, hn₁, hn₂, hEq.mono fun t ht => ht.1, hEq.mono fun t ht => ht.2.1,
        hEq.mono fun t ht => ht.2.2⟩,
      m0, p0, s0, hbU⟩, fun t ht => ?_, by
        filter_upwards [hm, hs] with t a1 a2 using ⟨a1.2.1, a2.2.1⟩⟩
  exact slice_all hΩ hT (by rw [← closure_Q hM]; exact hφc) (Tp.prim.continuousOn hT.le)
      (hp.mono fun t ht => ht.2.1) ht

end

/-! ### Weak time derivatives of glued functions -/

section

open MeasureTheory Set Filter
open scoped Topology NNReal RealInnerProductSpace ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.PDE
open MathlibExt.Analysis.PDE.NeumannCylinder

variable {Ω : Set (E 3)} {T : ℝ}

/-- Slices of a space-time test function. -/
private theorem st_slice {S : Set (E 3 × ℝ)} {ψ : E 3 × ℝ → ℝ} (h : IsSpaceTimeTestFunction S ψ)
    (t : ℝ) :
    (fun x => ψ (x, t)) ∈ Tst 3 ∧ (∀ x ∈ tsupport (fun x => ψ (x, t)), (x, t) ∈ S) ∧
      ∀ i x, partialDeriv i (fun x => ψ (x, t)) x = fderiv ℝ ψ (x, t) (EuclideanSpace.single i 1,
          0) := by
  have hc : Continuous fun x : E 3 => (x, t) := by fun_prop
  have hsub : tsupport (fun x => ψ (x, t)) ⊆ (fun x : E 3 => (x, t)) ⁻¹' tsupport ψ :=
    closure_minimal (fun x hx => subset_tsupport ψ hx) ((isClosed_tsupport ψ).preimage hc)
  refine ⟨⟨h.1.comp (contDiff_id.prodMk contDiff_const), ?_⟩, fun x hx => h.2.2 (hsub hx),
      fun i x => ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact (h.2.1.image continuous_fst) fun x hx => ?_
    exact ⟨(x, t), subset_tsupport ψ hx, rfl⟩
  · have h1 : HasFDerivAt (fun x : E 3 => (x, t)) (ContinuousLinearMap.inl ℝ (E 3) ℝ) x :=
      hasFDerivAt_prodMk_left x t
    have h2 := (h.1.differentiable (by simp) (x, t)).hasFDerivAt.comp x h1
    rw [partialDeriv, show (fun x => ψ (x, t)) = ψ ∘ fun x => (x, t) from rfl, h2.fderiv]
    simp

private theorem st_bdd {ψ : E 3 × ℝ → ℝ} (h1 : Continuous ψ) (h2 : HasCompactSupport ψ)
    [IsFiniteMeasure
    (volume.restrict Ω)] :
    MemLp ψ 2 ((volume.restrict Ω).prod (volume.restrict (Ioc 0 T))) :=
        h1.memLp_of_hasCompactSupport h2

/-- Pairing of two functions on `Q` in terms of slices. -/
private theorem slc_pair₂ {f g : E 3 × ℝ → ℝ}
    (hf : MemLp f 2 ((volume.restrict Ω).prod (volume.restrict (Ioc 0 T))))
    (hg : MemLp g 2 ((volume.restrict Ω).prod (volume.restrict (Ioc 0 T)))) :
    ∫ z, f z * g z ∂((volume.restrict Ω).prod (volume.restrict (Ioc 0 T))) =
      ∫ t in Ioc 0 T, ⟪slc (volume.restrict Ω) f t, slc (volume.restrict Ω) g t⟫ := by
  rw [integral_prod_symm (fun z => f z * g z) (hf.integrable_mul hg)]
  refine integral_congr_ae ?_
  filter_upwards [slc_ae hf, slc_ae hg] with t h1 h2
  exact (inner_HL h1 h2).symm

variable [IsFiniteMeasure (volume.restrict Ω)]

private theorem slc_test {ψ : E 3 × ℝ → ℝ} (h1 : Continuous ψ) (h2 : HasCompactSupport ψ) (t : ℝ) :
    ⇑(slc (volume.restrict Ω) ψ t) =ᵐ[volume.restrict Ω] fun x => ψ (x, t) := by
  have hm : MemLp (fun x => ψ (x, t)) 2 (volume.restrict Ω) := by
    obtain ⟨C, hC⟩ := h2.exists_bound_of_continuous h1
    exact MemLp.of_bound (h1.comp (by fun_prop)).aestronglyMeasurable C (.of_forall fun x => hC _)
  rw [slc, dite_eq_left_of_eq_true (eq_true hm)]
  exact MemLp.coeFn_toLp hm

/-- The slices of a test function form an absolutely continuous curve. -/
private theorem st_prim (hT : 0 ≤ T) {ψ : E 3 × ℝ → ℝ} (h1 : ContDiff ℝ ∞ ψ)
    (h2 : HasCompactSupport ψ) :
    Prim T (slc (volume.restrict Ω) ψ) (slc (volume.restrict Ω) fun z => fderiv ℝ ψ z (0, 1)) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  set dψ : E 3 × ℝ → ℝ := fun z => fderiv ℝ ψ z (0, 1) with hdψ
  have c1 : Continuous dψ := (h1.continuous_fderiv (by simp)).clm_apply continuous_const
  have c2 : HasCompactSupport dψ := h2.fderiv_apply (𝕜 := ℝ) _
  have md : MemLp dψ 2 ((volume.restrict Ω).prod (volume.restrict (Ioc 0 T))) := st_bdd c1 c2
  have hi : IntervalIntegrable (slc (volume.restrict Ω) dψ) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    exact (slc_memLp md).integrable one_le_two
  refine ⟨hi, fun t ht => ?_⟩
  refine ext_inner_left ℝ fun v => ?_
  have hsub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  have hit : IntegrableOn (slc (volume.restrict Ω) dψ) (Ioc 0 t) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 hi).mono_set hsub
  obtain ⟨C, hC⟩ := c2.exists_bound_of_continuous c1
  have iv := (Lp.memLp v).integrable one_le_two
  have ip : Integrable (fun z : E 3 × ℝ => v z.1 * dψ z) ((volume.restrict Ω).prod
      (volume.restrict (Ioc 0 t))) := by
    have i1 : Integrable (fun z : E 3 × ℝ => v z.1) ((volume.restrict Ω).prod
        (volume.restrict (Ioc 0 t))) := by
      simpa using iv.mul_prod (integrable_const (1 : ℝ) (μ := volume.restrict (Ioc 0 t)))
    exact i1.mul_bdd (c := C) c1.aestronglyMeasurable (.of_forall hC)
  have e1 : ⟪v, ∫ s in (0 : ℝ)..t, slc (volume.restrict Ω) dψ s⟫ = ∫ x in Ω, v x *
      (ψ (x, t) - ψ (x, 0)) := by
    rw [intervalIntegral.integral_of_le ht.1, ← integral_inner hit]
    have e2 : ∀ s, ⟪v, slc (volume.restrict Ω) dψ s⟫ = ∫ x in Ω, v x * dψ (x, s) := fun s =>
      inner_HL (ae_eq_refl _) (slc_test c1 c2 s)
    simp only [e2]
    rw [← integral_integral_swap (f := fun x s => v x * dψ (x, s)) ip]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only
    rw [integral_const_mul, ← intervalIntegral.integral_of_le ht.1]
    congr 1
    have hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s => ψ (x, s)) (dψ (x, s)) s := fun s _ => by
      have h3 : HasDerivAt (fun s : ℝ => (x, s)) ((0 : E 3), (1 : ℝ)) s :=
          (hasDerivAt_const s x).prodMk (hasDerivAt_id s)
      exact (h1.differentiable (by simp) (x, s)).hasFDerivAt.comp_hasDerivAt s h3
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by
        fun_prop) _ _)
  rw [inner_add_right, e1, inner_HL (ae_eq_refl v) (slc_test h1.continuous h2 t),
    inner_HL (ae_eq_refl v) (slc_test h1.continuous h2 0)]
  have b : ∀ s : ℝ, Integrable (fun x => v x * ψ (x, s)) (volume.restrict Ω) := fun s => by
    obtain ⟨C', hC'⟩ := h2.exists_bound_of_continuous h1.continuous
    exact iv.mul_bdd (c := C') (h1.continuous.comp (by fun_prop)).aestronglyMeasurable
        (.of_forall fun x => hC' _)
  simp only [mul_sub]
  rw [integral_sub (b t) (b 0)]
  ring

/-- Gluing a curve to a function with a weak time derivative. -/
private theorem glue_time (hT : 0 < T) {F F' : ℝ → HL Ω} (hF : Prim T F F') {f g : E 3 × ℝ → ℝ}
    {f₀ : E 3 →
    ℝ}
    (hf : MemLp f 2 (volume.restrict (NeumannCylinder.cylinder Ω T)))
    (hg : MemLp g 2 (volume.restrict (NeumannCylinder.cylinder Ω T)))
        (hf₀ : MemLp f₀ 2 (volume.restrict Ω))
    (ef : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), slc (volume.restrict Ω) f t = F t)
    (eg : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), slc (volume.restrict Ω) g t = F' t)
    (e0 : ⇑(F 0) =ᵐ[volume.restrict Ω] f₀) : HasWeakTimeDerivInitial Ω T f g f₀ := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  refine ⟨hf, hg, hf₀, fun ψ hψ => ?_⟩
  rw [Q_measure] at hf hg ⊢
  have c1 : Continuous fun z => fderiv ℝ ψ z (0, 1) :=
      (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have c2 : HasCompactSupport fun z => fderiv ℝ ψ z (0, 1) := hψ.2.1.fderiv_apply (𝕜 := ℝ) _
  rw [slc_pair₂ hf (st_bdd c1 c2), slc_pair₂ hg (st_bdd hψ.1.continuous hψ.2.1)]
  have hP := (hF.innerP (st_prim (Ω := Ω) hT.le hψ.1 hψ.2.1) hT.le).eq T ⟨hT.le, le_rfl⟩
  have hψT : slc (volume.restrict Ω) ψ T = 0 := by
    refine Lp.ext ((slc_test hψ.1.continuous hψ.2.1 T).trans ?_)
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx
    rw [hx]
    exact image_eq_zero_of_notMem_tsupport fun h => lt_irrefl T (hψ.2.2 h).2
  have hcF := hF.continuousOn hT.le
  have mF' : IntervalIntegrable F' volume 0 T := hF.int
  have hPi := (hF.innerP (st_prim (Ω := Ω) hT.le hψ.1 hψ.2.1) hT.le).int
  have i2 : Integrable (fun t => ⟪F' t, slc (volume.restrict Ω) ψ t⟫) (volume.restrict (Ioc 0 T)) :=
      by
    refine (integrable_inner_L2 (slc_memLp hg)
        (slc_memLp (st_bdd (T := T) hψ.1.continuous hψ.2.1))).congr ?_
    filter_upwards [eg] with t ht; rw [ht]
  have i1 : Integrable (fun t => ⟪F t, slc (volume.restrict Ω) (fun z => fderiv ℝ ψ z (0, 1)) t⟫)
      (volume.restrict (Ioc 0 T)) := by
    refine (integrable_inner_L2 (slc_memLp hf) (slc_memLp (st_bdd (T := T) c1 c2))).congr ?_
    filter_upwards [ef] with t ht; rw [ht]
  rw [hψT, inner_zero_right, intervalIntegral.integral_of_le hT.le, integral_add i1 i2] at hP
  have e1 : ∫ t in Ioc 0 T, ⟪slc (volume.restrict Ω) f t, slc (volume.restrict Ω)
      (fun z => fderiv ℝ ψ z (0, 1)) t⟫ =
      ∫ t in Ioc 0 T, ⟪F t, slc (volume.restrict Ω) (fun z => fderiv ℝ ψ z (0, 1)) t⟫ :=
    integral_congr_ae (by filter_upwards [ef] with t ht; rw [ht])
  have e2 : ∫ t in Ioc 0 T, ⟪slc (volume.restrict Ω) g t, slc (volume.restrict Ω) ψ t⟫ =
      ∫ t in Ioc 0 T, ⟪F' t, slc (volume.restrict Ω) ψ t⟫ :=
    integral_congr_ae (by filter_upwards [eg] with t ht; rw [ht])
  rw [e1, e2, ← inner_HL e0 (slc_test hψ.1.continuous hψ.2.1 0)]
  linarith

end

/-! ### Neumann Laplacians of glued functions -/

section

open MeasureTheory Set Filter
open scoped Topology NNReal RealInnerProductSpace ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.PDE
open MathlibExt.Analysis.PDE.NeumannCylinder

variable {Ω : Set (E 3)} {T : ℝ}

private theorem grad_unique {u z : HL Ω} {p q : VL Ω} (hp : (u, p) ∈ Vs Ω) (hq : (u, q) ∈ Vs Ω)
    (hp' : ∀ b ∈ Vs Ω, ⟪p, b.2⟫ = ⟪z, b.1⟫) (hq' : ∀ b ∈ Vs Ω, ⟪q, b.2⟫ = ⟪z, b.1⟫) : p = q := by
  have h1 := (Vs Ω).sub_mem hp hq
  rw [Prod.mk_sub_mk, sub_self] at h1
  have h2 := hp' _ h1
  have h3 := hq' _ h1
  simp only at h2 h3
  have h4 : ⟪p - q, p - q⟫ = 0 := by rw [inner_sub_left, h2, h3, sub_self]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h4)

/-- The gradient of the resolvent as a continuous linear map. -/
private theorem exists_grad (h𝒢 : SA (Neu Ω)) : ∃ G : HL Ω →L[ℝ] VL Ω, ∀ u z : HL Ω, (u, z) ∈
    Neu Ω →
    (u, G (u + z)) ∈ Vs Ω ∧ ∀ b ∈ Vs Ω, ⟪G (u + z), b.2⟫ = ⟪z, b.1⟫ := by
  have hs : ∀ g : HL Ω, ∃ p, (g - h𝒢.yos one_pos g, p) ∈ Vs Ω ∧
      ∀ b ∈ Vs Ω, ⟪p, b.2⟫ = ⟪h𝒢.yos one_pos g, b.1⟫ := fun g => by
    have := h𝒢.yos_spec one_pos g
    rw [yG, one_smul] at this
    exact this
  choose G hG1 hG2 using hs
  let L : HL Ω →ₗ[ℝ] VL Ω :=
    { toFun := G
      map_add' := fun f g => by
        refine grad_unique (hG1 (f + g)) ?_ (hG2 (f + g)) fun b hb => ?_
        · have := (Vs Ω).add_mem (hG1 f) (hG1 g)
          rw [Prod.mk_add_mk] at this
          convert this using 2
          rw [map_add]; abel
        · rw [inner_add_left, hG2 f b hb, hG2 g b hb, map_add, inner_add_left]
      map_smul' := fun c f => by
        refine grad_unique (hG1 (c • f)) ?_ (hG2 (c • f)) fun b hb => ?_
        · have := (Vs Ω).smul_mem c (hG1 f)
          rw [Prod.smul_mk] at this
          convert this using 2
          rw [map_smul, smul_sub]
        · simp only [RingHom.id_apply]
          rw [real_inner_smul_left, hG2 f b hb, map_smul, real_inner_smul_left] }
  refine ⟨L.mkContinuous 1 fun g => ?_, fun u z huz => ?_⟩
  · change ‖G g‖ ≤ 1 * ‖g‖
    have h1 := hG2 g _ (hG1 g)
    simp only [real_inner_self_eq_norm_sq] at h1
    have h2 := h𝒢.norm_le one_pos (h𝒢.yos_spec one_pos g)
    have h3 := h𝒢.res_norm_le one_pos g
    rw [one_smul] at h3
    rw [inv_one, one_mul] at h2
    have h4 : ‖G g‖ ^ 2 ≤ ‖g‖ ^ 2 := by
      rw [h1, sq]
      exact (real_inner_le_norm _ _).trans (mul_le_mul h2 h3 (norm_nonneg _) (norm_nonneg _))
    rw [one_mul]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h4
  · change (u, G (u + z)) ∈ Vs Ω ∧ ∀ b ∈ Vs Ω, ⟪G (u + z), b.2⟫ = ⟪z, b.1⟫
    have h1 : yG (Neu Ω) 1 (u + z) z := by rw [yG, one_smul, add_sub_cancel_right]; exact huz
    have h2 := h𝒢.yG_unique one_pos (h𝒢.yos_spec one_pos (u + z)) h1
    have h3 := hG1 (u + z)
    have h4 := hG2 (u + z)
    rw [h2] at h3 h4
    rw [add_sub_cancel_right] at h3
    exact ⟨h3, h4⟩

private theorem Vs_weak {x : HL Ω × VL Ω} (hx : x ∈ Vs Ω) {w : E 3 → ℝ} (hw : w ∈ Tst 3)
    (hs : tsupport w ⊆
    Ω) (i : Fin 3) :
    ∫ y in Ω, x.1 y * partialDeriv i w y = -∫ y in Ω, x.2 y i * w y := by
  let b : E 3 := EuclideanSpace.single i (1 : ℝ)
  have m1 := tst_memLp Ω (partial_tst hw i) 2
  have m2 := tst_memLp Ω hw 2
  have m3 : MemLp (fun y => w y • b) 2 (volume.restrict Ω) :=
      (ContinuousLinearMap.toSpanSingleton ℝ b).comp_memLp' m2
  have e1 : ∀ u : HL Ω, ∫ y in Ω, u y * partialDeriv i w y = ⟪u, m1.toLp _⟫ := fun u =>
    (inner_HL (ae_eq_refl _) (MemLp.coeFn_toLp m1)).symm
  have e2 : ∀ p : VL Ω, ∫ y in Ω, p y i * w y = ⟪p, m3.toLp _⟫ := fun p => by
    rw [inner_VL (ae_eq_refl _) (MemLp.coeFn_toLp m3)]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [b, inner_smul_right]
    rw [real_inner_comm, EuclideanSpace.inner_single_left]
    simp [mul_comm]
  rw [e1, e2]
  refine Vs_induct (P := fun x => ⟪x.1, m1.toLp _⟫ = -⟪x.2, m3.toLp _⟫) (isClosed_eq (by fun_prop)
      (by fun_prop))
    (fun v => ?_) hx
  rw [← e1, ← e2]
  have h4 : ∫ y in Ω, (jet Ω v).1 y * partialDeriv i w y = ∫ y in Ω, v.1 y * partialDeriv i w y :=
    integral_congr_ae (by filter_upwards [jet_fst (Ω := Ω) v] with y hy; rw [hy])
  have h5 : ∫ y in Ω, (jet Ω v).2 y i * w y = ∫ y in Ω, partialDeriv i v.1 y * w y :=
    integral_congr_ae (by filter_upwards [jet_snd (Ω := Ω) v] with y hy; rw [hy]; rfl)
  have h6 : ∫ y in Ω, v.1 y * partialDeriv i w y = ∫ y, v.1 y * partialDeriv i w y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hy (hs (partial_tsupport w i h)), mul_zero]
  have h7 : ∫ y in Ω, partialDeriv i v.1 y * w y = ∫ y, partialDeriv i v.1 y * w y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hy (hs h), mul_zero]
  rw [h4, h5, h6, h7]
  exact ibp_tst v.2 hw i

variable [IsFiniteMeasure (volume.restrict Ω)]

/-- Gluing a curve in the graph of the Neumann operator to a function with a Neumann Laplacian. -/
private theorem glue_neumann (h𝒢 : SA (Neu Ω)) {F Z : ℝ → HL Ω}
    (hF : MemLp F 2 (volume.restrict (Ioc 0 T)))
    (hZ : MemLp Z 2 (volume.restrict (Ioc 0 T))) (hG : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
        (F t, Z t) ∈ Neu Ω)
    {f L : E 3 × ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (NeumannCylinder.cylinder Ω T)))
    (hL : MemLp L 2 (volume.restrict (NeumannCylinder.cylinder Ω T)))
    (ef : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), slc (volume.restrict Ω) f t = F t)
    (eL : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), slc (volume.restrict Ω) L t = -Z t) :
    ∃ D, HasNeumannLaplacian Ω T f D L := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨G, hGs⟩ := exists_grad h𝒢
  have hpr : ∀ i : Fin 3, ∃ d : E 3 × ℝ → ℝ, MemLp d 2 ((volume.restrict Ω).prod
      (volume.restrict (Ioc 0 T))) ∧
      ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), slc (volume.restrict Ω) d t =
        (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).compLp (G (F t + Z t)) := fun i => by
    have h1 :=
        (((EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).compLpL 2 (volume.restrict Ω)).comp G).comp_memLp'
        (hF.add hZ)
    exact exists_glue h1
  choose D hD hDs using hpr
  have hcomp : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ∀ i, ⇑(slc (volume.restrict Ω) (D i) t)
      =ᵐ[volume.restrict Ω]
      fun x => G (F t + Z t) x i := by
    filter_upwards [ae_all_iff.2 hDs] with t ht i
    rw [ht i]
    exact ContinuousLinearMap.coeFn_compLp _ _
  rw [Q_measure] at hf hL
  refine ⟨D, ⟨by rw [Q_measure]; exact hf, fun i => by
      rw [Q_measure]; exact hD i, fun ψ hψ i => ?_⟩,
    by rw [Q_measure]; exact hL, fun v hv => ?_⟩
  · have c1 : Continuous fun z => fderiv ℝ ψ z (EuclideanSpace.single i 1, 0) :=
      (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
    have c2 : HasCompactSupport fun z => fderiv ℝ ψ z (EuclideanSpace.single i 1, 0) :=
        hψ.2.1.fderiv_apply (𝕜 := ℝ) _
    rw [Q_measure, slc_pair₂ hf (st_bdd c1 c2), slc_pair₂ (hD i) (st_bdd hψ.1.continuous hψ.2.1),
        ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [ef, hG, hcomp] with t h1 h2 h3
    obtain ⟨s1, s2, s3⟩ := st_slice hψ t
    have h4 := Vs_weak (hGs _ _ h2).1 s1 (fun x hx => (s2 x hx).1) i
    rw [h1, inner_HL (ae_eq_refl _) (slc_test c1 c2 t), inner_HL (h3 i)
        (slc_test hψ.1.continuous hψ.2.1 t), ← h4]
    exact integral_congr_ae (.of_forall fun x => by simp only [s3])
  · have c1 : ∀ i, Continuous fun z => fderiv ℝ v z (EuclideanSpace.single i 1, 0) := fun i =>
      (hv.1.continuous_fderiv (by simp)).clm_apply continuous_const
    have c2 : ∀ i, HasCompactSupport fun z => fderiv ℝ v z (EuclideanSpace.single i 1, 0) :=
        fun i =>
      hv.2.1.fderiv_apply (𝕜 := ℝ) _
    have i1 : ∀ i, Integrable (fun z => D i z * fderiv ℝ v z (EuclideanSpace.single i 1, 0))
        ((volume.restrict Ω).prod (volume.restrict (Ioc 0 T))) :=
            fun i => (hD i).integrable_mul (st_bdd (c1 i) (c2 i))
    have i2 : ∀ i, Integrable (fun t => ⟪slc (volume.restrict Ω) (D i) t,
        slc (volume.restrict Ω) (fun z => fderiv ℝ v z (EuclideanSpace.single i 1, 0)) t⟫)
            (volume.restrict (Ioc 0 T)) :=
      fun i => integrable_inner_L2 (slc_memLp (hD i)) (slc_memLp (st_bdd (c1 i) (c2 i)))
    rw [Q_measure, slc_pair₂ hL (st_bdd hv.1.continuous hv.2.1), integral_finsetSum _ fun i _ =>
        i1 i]
    simp only [fun i => slc_pair₂ (hD i) (st_bdd (T := T) (Ω := Ω) (c1 i) (c2 i))]
    rw [← integral_finsetSum _ fun i _ => i2 i, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [eL, hG, hcomp] with t h1 h2 h3
    obtain ⟨s1, -, s3⟩ := st_slice hv t
    have h4 := (hGs _ _ h2).2 _ (jet_mem ⟨_, s1⟩)
    have h5 : slc (volume.restrict Ω) v t = (jet Ω ⟨_, s1⟩).1 :=
      Lp.ext ((slc_test hv.1.continuous hv.2.1 t).trans (jet_fst ⟨_, s1⟩).symm)
    rw [h1, inner_neg_left, h5, ← h4, inner_VL (ae_eq_refl _) (jet_snd ⟨_, s1⟩)]
    congr 1
    have i3 : ∀ i, Integrable (fun x => G (F t + Z t) x i * partialDeriv i (fun x => v (x, t)) x)
        (volume.restrict Ω) :=
      fun i => ((EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).comp_memLp'
          (Lp.memLp (G (F t + Z t)))).integrable_mul
        (tst_memLp Ω (partial_tst s1 i) 2)
    simp only [inner_eq_sum, gr_apply]
    rw [integral_finsetSum _ fun i _ => i3 i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_HL (h3 i) (slc_test (c1 i) (c2 i) t)]
    exact integral_congr_ae (.of_forall fun x => by simp only [s3])

end

/-! ### Joint continuity of the phase -/

section

open MeasureTheory Set Filter
open scoped Topology NNReal RealInnerProductSpace ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.NeumannCylinder

/-- For continuous functions, bounds that hold almost everywhere in an open set hold on its
closure. -/
private theorem le_on_closure {Ω : Set (E 3)} (hΩ : IsOpen Ω) {f : E 3 → ℝ}
    (hf : ContinuousOn f (closure Ω)) {b : ℝ}
    (h : ∀ᵐ x ∂(volume.restrict Ω), f x ≤ b) : ∀ x ∈ closure Ω, f x ≤ b := by
  have h1 : ∀ x ∈ Ω, f x ≤ b := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have hU : IsOpen (Ω ∩ f ⁻¹' Ioi b) :=
        (hf.mono subset_closure).isOpen_inter_preimage hΩ isOpen_Ioi
    have h2 : volume (Ω ∩ f ⁻¹' Ioi b) = 0 := by
      have h3 := ae_iff.1 ((ae_restrict_iff' hΩ.measurableSet).1 h)
      refine measure_mono_null (fun y hy => ?_) h3
      intro h4
      exact absurd (h4 hy.1) (not_le.2 hy.2)
    exact (hU.measure_pos volume ⟨x, hx, hcon⟩).ne' h2
  intro x hx
  have h3 : ContinuousWithinAt f Ω x := (hf x hx).mono subset_closure
  have : (𝓝[Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  exact le_of_tendsto h3 (by filter_upwards [self_mem_nhdsWithin] with y hy using h1 y hy)

/-- **Joint continuity** of a curve that is Lipschitz in `L²` and bounded in the operator domain. -/
private theorem joint_cont {Ω : Set (E 3)} (h : IsSmoothBoundedDomain Ω) [IsFiniteMeasure
    (volume.restrict Ω)] {T D : ℝ}
    (hD : 0 ≤ D) {F : ℝ → HL Ω}
    (hl : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖F t - F s‖ ≤ D * |t - s|)
    (hd : ∀ t ∈ Icc 0 T, ∃ z, (F t, z) ∈ Neu Ω ∧ ‖z‖ ≤ D) :
    ∃ φ : E 3 × ℝ → ℝ, ContinuousOn φ (closure Ω ×ˢ Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, ⇑(F t) =ᵐ[volume.restrict Ω] fun x => φ (x, t) := by
  have hΩ := domain_isOpen h
  obtain ⟨C, hC, hsup⟩ := sup_interp hΩ h.isBounded (coneCover h)
  choose! z hz hzD using hd
  have hrep : ∀ t ∈ Icc 0 T, ∃ f : E 3 → ℝ, ContinuousOn f (closure Ω) ∧
      ⇑(F t) =ᵐ[volume.restrict Ω] f :=
    fun t ht => Neu_cont h (hz t ht)
  choose! f hf hFf using hrep
  refine ⟨fun p => f p.2 p.1, ?_, fun t ht => hFf t ht⟩
  -- uniform closeness in space
  have hunif : ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, |t - s| < δ → ∀ x ∈ closure Ω,
      |f t x - f s x| ≤ ε := by
    intro ε hε
    obtain ⟨τ, hτ, hτ1, hτε⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ C * (4 * τ ^ (1 / 4 : ℝ) * (2 * D)) ≤ ε /
        2 := by
      have h1 : Tendsto (fun τ : ℝ => C * (4 * τ ^ (1 / 4 : ℝ) * (2 * D))) (𝓝[>] 0) (𝓝 0) := by
        have h2 : Continuous fun τ : ℝ => C * (4 * τ ^ (1 / 4 : ℝ) * (2 * D)) := by
          have : Continuous fun τ : ℝ => τ ^ (1 / 4 : ℝ) := Real.continuous_rpow_const (by norm_num)
          fun_prop
        have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa [Real.zero_rpow] using h3
      obtain ⟨τ, h4, h5⟩ := ((h1.eventually (ge_mem_nhds (by positivity : 0 < ε / 2))).and
        (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
      exact ⟨τ, h5.1, h5.2.le, h4⟩
    set A := C * (τ ^ (-(3 / 4) : ℝ) * D) with hA
    have hA0 : 0 ≤ A := by positivity
    refine ⟨ε / (2 * (A + 1)), by positivity, fun s hs t ht hst => ?_⟩
    have h1 := hsup (F t - F s) (z t - z s) ((Neu Ω).sub_mem (hz t ht) (hz s hs)) τ ⟨hτ, hτ1⟩
    have h2 : ‖z t - z s‖ ≤ 2 * D := (norm_sub_le _ _).trans (by linarith [hzD t ht, hzD s hs])
    have h3 := hl s hs t ht
    have h4 : C * (τ ^ (-(3 / 4) : ℝ) * ‖F t - F s‖ + 4 * τ ^ (1 / 4 : ℝ) * ‖z t - z s‖) ≤ ε := by
      have a1 : C * (τ ^ (-(3 / 4) : ℝ) * ‖F t - F s‖) ≤ A * |t - s| := by
        rw [hA, mul_assoc, mul_assoc]; gcongr
      have a2 : C * (4 * τ ^ (1 / 4 : ℝ) * ‖z t - z s‖) ≤ C * (4 * τ ^ (1 / 4 : ℝ) * (2 * D)) :=
          by gcongr
      have a3 : A * |t - s| ≤ ε / 2 := by
        have a4 : A * |t - s| ≤ (A + 1) * (ε / (2 * (A + 1))) :=
          mul_le_mul (by linarith) hst.le (abs_nonneg _) (by linarith)
        refine a4.trans (le_of_eq ?_)
        field_simp
      linarith
    have h5 : ∀ᵐ x ∂(volume.restrict Ω), |f t x - f s x| ≤ ε := by
      filter_upwards [h1, hFf t ht, hFf s hs, Lp.coeFn_sub (F t) (F s)] with x b1 b2 b3 b4
      rw [b4, Pi.sub_apply, b2, b3] at b1
      exact b1.trans h4
    exact le_on_closure hΩ ((hf t ht).sub (hf s hs)).abs h5
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := hunif (ε / 3) (by positivity)
  obtain ⟨δ', hδ', h2⟩ := Metric.continuousWithinAt_iff.1 (hf t ht x hx) (ε / 3) (by positivity)
  refine ⟨min δ δ', lt_min hδ hδ', ?_⟩
  rintro ⟨y, s⟩ ⟨hy, hs⟩ hd'
  rw [Prod.dist_eq, max_lt_iff] at hd'
  have h3 := h1 t ht s hs (by rw [← Real.dist_eq]; exact hd'.2.trans_le (min_le_left _ _)) y hy
  have h4 := h2 hy (hd'.1.trans_le (min_le_right _ _))
  rw [Real.dist_eq] at h4 ⊢
  calc |f s y - f t x| ≤ |f s y - f t y| + |f t y - f t x| := abs_sub_le _ _ _
    _ < ε := by linarith

end

/-! ### Pointwise equations and glued trajectories -/

section

open MeasureTheory Set Filter
open scoped Topology NNReal RealInnerProductSpace ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE
open MathlibExt.Analysis.PDE.NeumannCylinder
open Domains.Biology.CancerGenomics.ChemotacticTumourControl

/-- Almost everywhere statements on `Q` from the slices. -/
private theorem unslice {X : Type*} [MeasurableSpace X] {m : Measure X} {ν : Measure ℝ} [SFinite m]
    [SFinite ν]
    {e : X × ℝ → ℝ} (he : AEStronglyMeasurable e (m.prod ν)) {S : Set ℝ} (hS : MeasurableSet S)
    (h : ∀ᵐ t ∂ν, ∀ᵐ x ∂m, e (x, t) ∈ S) : ∀ᵐ z ∂(m.prod ν), e z ∈ S := by
  have h1 := he.ae_eq_mk
  have hm : Measurable (he.mk e) := he.stronglyMeasurable_mk.measurable
  have h2 : ∀ᵐ t ∂ν, ∀ᵐ x ∂m, he.mk e (x, t) ∈ S := by
    filter_upwards [h, ae_slice h1] with t a b
    filter_upwards [a, b] with x c d
    rw [← d]; exact c
  have h3 : ∀ᵐ z ∂(ν.prod m), he.mk e z.swap ∈ S :=
    (Measure.ae_prod_iff_ae_ae ((hm.comp measurable_swap) hS)).2 h2
  have h4 : ∀ᵐ z ∂(m.prod ν), he.mk e z ∈ S := by
    have := (Measure.measurePreserving_swap (μ := m) (ν := ν)).quasiMeasurePreserving.ae h3
    simpa using this
  filter_upwards [h1, h4] with z a b
  rw [a]; exact b

/-- The pointwise form of the equations at a fixed time. -/
private theorem eqs_pt {M : Model} (hM : M.Assumptions) {K a b : ℝ} (hK : 0 ≤ K) (hKa : |a| ≤ K)
    (hKb : |b| ≤ K) {L : ℝ≥0}
    (hL : LipschitzWith L (fab M a b)) {m p s dm dp ds zm zp zs U₁ U₂ : HL M.Ω}
    (e1 : M.α • dm + dp + zm = nq M.P M.χ K (m, p, s) - mh M.h p U₁)
    (e2 : M.β • dp + zp + nem (fab M a b) p = m + M.χ • s)
    (e3 : ds + zs = M.χ • zp + (U₂ - nq M.P M.χ K (m, p, s)))
    (h : ∀ᵐ x ∂(volume.restrict M.Ω), |m x| ≤ K ∧ |s x| ≤ K ∧ p x ∈ Icc a b) :
    ∀ᵐ x ∂(volume.restrict M.Ω), (M.α * dm x + dp x + zm x = M.P (p x) * M.coupling (m x) (p x)
        (s x) - M.h (p x) * U₁ x ∧
      M.β * dp x + zp x + deriv M.F (p x) = m x + M.χ * s x ∧
      ds x + zs x = M.χ * zp x - M.P (p x) * M.coupling (m x) (p x) (s x) + U₂ x) := by
  have hfin := fin_dom hM
  obtain ⟨BP, hBP0, hBP⟩ := bdd_of hM.P_bounded
  obtain ⟨Bh, hBh0, hBh⟩ := bdd_of hM.h_bounded
  have q : ∀ᵐ x ∂(volume.restrict M.Ω), nq M.P M.χ K (m, p, s) x = M.P (p x) * M.coupling (m x)
      (p x) (s x) := by
    filter_upwards [nq_ae hBP hM.P_contDiff.continuous M.χ hK (m, p, s), h] with x b1 b2
    have m4 := b2.2.2
    have m5 : |p x| ≤ K := abs_le.2 ⟨by linarith [m4.1, (abs_le.1 hKa).1], by
        linarith [m4.2, (abs_le.1 hKb).2]⟩
    rw [b1, qK, cl_eq b2.2.1, cl_eq m5, cl_eq b2.1, Model.coupling]
  have r1 : ∀ᵐ x ∂(volume.restrict M.Ω), M.α * dm x + dp x + zm x =
      M.P (p x) * M.coupling (m x) (p x) (s x) - M.h (p x) * U₁ x := by
    have e1' : ⇑(M.α • dm + dp + zm) =ᵐ[volume.restrict M.Ω] ⇑(nq M.P M.χ K (m, p, s) - mh M.h p
        U₁) := by rw [e1]
    filter_upwards [e1', q, mh_ae hBh hM.h_contDiff.continuous p U₁, Lp.coeFn_add (M.α • dm + dp)
        zm,
      Lp.coeFn_add (M.α • dm) dp, Lp.coeFn_smul M.α dm,
      Lp.coeFn_sub (nq M.P M.χ K (m, p, s)) (mh M.h p U₁)] with x b1 b2 b7 b8 b9 b10 b12
    rw [b8, Pi.add_apply, b9, Pi.add_apply, b10, Pi.smul_apply, b12, Pi.sub_apply, b2, b7,
        smul_eq_mul] at b1
    exact b1
  have r2 : ∀ᵐ x ∂(volume.restrict M.Ω), M.β * dp x + zp x + deriv M.F (p x) = m x + M.χ * s x := by
    have e2' : ⇑(M.β • dp + zp + nem (fab M a b) p) =ᵐ[volume.restrict M.Ω] ⇑(m + M.χ • s) :=
        by rw [e2]
    filter_upwards [e2', h, nem_ae hL p, Lp.coeFn_add (M.β • dp + zp) (nem (fab M a b) p),
        Lp.coeFn_add (M.β • dp) zp,
      Lp.coeFn_smul M.β dp, Lp.coeFn_add m (M.χ • s), Lp.coeFn_smul M.χ s] with x b0 b1 b5 b6 b7 b8
          b10 b11
    rw [b6, Pi.add_apply, b7, Pi.add_apply, b8, Pi.smul_apply, b5, b10, Pi.add_apply, b11,
        Pi.smul_apply,
      fab_eq b1.2.2, smul_eq_mul, smul_eq_mul] at b0
    exact b0
  have r3 : ∀ᵐ x ∂(volume.restrict M.Ω), ds x + zs x = M.χ * zp x - M.P (p x) * M.coupling (m x)
      (p x) (s x) + U₂ x := by
    have e3' : ⇑(ds + zs) =ᵐ[volume.restrict M.Ω] ⇑(M.χ • zp + (U₂ - nq M.P M.χ K (m, p, s))) :=
        by rw [e3]
    filter_upwards [e3', q, Lp.coeFn_add ds zs, Lp.coeFn_add (M.χ • zp)
        (U₂ - nq M.P M.χ K (m, p, s)),
      Lp.coeFn_smul M.χ zp, Lp.coeFn_sub U₂ (nq M.P M.χ K (m, p, s))] with x b1 b2 b7 b10 b11 b12
    rw [b7, Pi.add_apply, b10, Pi.add_apply, b11, Pi.smul_apply, b12, Pi.sub_apply, b2, smul_eq_mul]
        at b1
    rw [b1]; ring
  filter_upwards [r1, r2, r3] with x h1 h2 h3 using ⟨h1, h2, h3⟩

private theorem prim_L2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : ℝ}
    (hT : 0 ≤ T)
    {F F' : ℝ → H}
    (h : Prim T F F') : MemLp F 2 (volume.restrict (Ioc 0 T)) := by
  have hc := h.continuousOn hT
  obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn hc).isBounded.exists_norm_le
  refine MemLp.of_bound ((hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) B ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hB _ ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩

/-- A trajectory glued to functions on `Q`. -/
private theorem glue_traj {Ω : Set (E 3)} [IsFiniteMeasure (volume.restrict Ω)] (hΩ : IsOpen Ω)
    {T : ℝ}
    (hT : 0 < T)
    {F F' Z : ℝ → HL Ω} (h : Traj (Neu Ω) 0 T F F' Z) {f₀ : E 3 → ℝ}
        (hf₀ : MemLp f₀ 2 (volume.restrict Ω))
    (e0 : ⇑(F 0) =ᵐ[volume.restrict Ω] f₀) {f : E 3 × ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (NeumannCylinder.cylinder Ω T)))
    (ef : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), slc (volume.restrict Ω) f t = F t) :
    ∃ (g L : E 3 × ℝ → ℝ) (D : Fin 3 → E 3 × ℝ → ℝ), HasWeakTimeDerivInitial Ω T f g f₀ ∧
        HasNeumannLaplacian Ω T f D L ∧
      ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ⇑(F t) =ᵐ[volume.restrict Ω] (fun x => f (x, t)) ∧
        ⇑(F' t) =ᵐ[volume.restrict Ω] (fun x => g (x, t)) ∧ ⇑(Z t) =ᵐ[volume.restrict Ω]
            fun x => - L (x, t) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨g, hg, eg⟩ := exists_glue h.du
  obtain ⟨L, hL, eL⟩ := exists_glue h.dz.neg
  have hg' : MemLp g 2 (volume.restrict (NeumannCylinder.cylinder Ω T)) :=
      by rw [Q_measure]; exact hg
  have hL' : MemLp L 2 (volume.restrict (NeumannCylinder.cylinder Ω T)) :=
      by rw [Q_measure]; exact hL
  obtain ⟨D, hD⟩ := glue_neumann (Neu_SA hΩ) (prim_L2 hT.le h.prim) h.dz (by
      simpa [yG] using h.graph) hf hL' ef eL
  refine ⟨g, L, D, glue_time hT h.prim hf hg' hf₀ ef eg e0, hD, ?_⟩
  rw [Q_measure] at hf
  filter_upwards [ef, eg, eL, slc_ae hf, slc_ae hg, slc_ae hL] with t a1 a2 a3 a4 a5 a6
  refine ⟨a1 ▸ a4, a2 ▸ a5, ?_⟩
  have h1 : Z t = -slc (volume.restrict Ω) L t := by rw [a3]; simp
  rw [h1]
  filter_upwards [Lp.coeFn_neg (slc (volume.restrict Ω) L t), a6] with x b1 b2
  rw [b1, Pi.neg_apply, b2]

end

/-! ### Truncated solutions as strong solutions -/

section

open MeasureTheory Set Filter
open scoped Topology NNReal RealInnerProductSpace ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE
open MathlibExt.Analysis.PDE.NeumannCylinder
open Domains.Biology.CancerGenomics.ChemotacticTumourControl

/-- Bounded truncated solutions are strong solutions of the original system. -/
private theorem of_HS {M : Model} (hM : M.Assumptions) {K a b Um D : ℝ} (hK : 0 ≤ K) (haJ : a ∈
    M.interval)
    (hbJ : b ∈ M.interval) (hab : a ≤ b) (hKa : |a| ≤ K) (hKb : |b| ≤ K) (hD : 0 ≤ D)
    {μ μ' zμ φ φ' zφ σ σ' zσ U₁ U₂ : ℝ → HL M.Ω} (h : HS M K a b Um μ μ' zμ φ φ' zφ σ σ' zσ U₁ U₂)
    (hbd : ∀ t ∈ Icc 0 M.T, ∀ᵐ x ∂(volume.restrict M.Ω), |μ t x| ≤ K ∧ |σ t x| ≤ K ∧ φ t x ∈
        Icc a b)
    (hl : ∀ s ∈ Icc 0 M.T, ∀ t ∈ Icc 0 M.T, ‖φ t - φ s‖ ≤ D * |t - s|)
    (hd : ∀ t ∈ Icc 0 M.T, ∃ z, (φ t, z) ∈ Neu M.Ω ∧ ‖z‖ ≤ D) {u : Control}
    (hu₁ : MemLp u.1 2 (volume.restrict M.Q)) (hu₂ : MemLp u.2 2 (volume.restrict M.Q))
    (eu : ∀ᵐ t ∂(volume.restrict (Ioc 0 M.T)), slc (volume.restrict M.Ω) u.1 t = U₁ t ∧
        slc (volume.restrict M.Ω) u.2 t = U₂ t) :
    ∃ μs φs σs : SpaceTime → ℝ, M.IsStateSolution u μs φs σs ∧
      ∀ t ∈ Icc 0 M.T, ⇑(φ t) =ᵐ[volume.restrict M.Ω] fun x => φs (x, t) := by
  have hfin := fin_dom hM
  have hΩ := domain_isOpen hM.domain
  have hT := hM.T_pos
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have hQm : (volume.restrict M.Q : Measure (E 3 × ℝ)) = (volume.restrict M.Ω).prod
      (volume.restrict (Ioc 0 M.T)) :=
    Q_measure M.Ω M.T
  obtain ⟨φs, hφc, hφs⟩ := joint_cont hM.domain hD hl hd
  -- the range of the phase
  have hrange : ∀ z ∈ closure M.Ω ×ˢ Icc 0 M.T, φs z ∈ Icc a b := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    have hct : ContinuousOn (fun x => φs (x, t)) (closure M.Ω) :=
      hφc.comp (by fun_prop) fun y hy => ⟨hy, ht⟩
    constructor
    · have := le_on_closure hΩ hct.neg (b := -a) (by
        filter_upwards [hbd t ht, hφs t ht] with y h1 h2
        rw [Pi.neg_apply, ← h2]; linarith [h1.2.2.1]) x hx
      simp only [Pi.neg_apply] at this
      linarith
    · exact le_on_closure hΩ hct (by
        filter_upwards [hbd t ht, hφs t ht] with y h1 h2
        rw [← h2]; exact h1.2.2.2) x hx
  have hQsub : M.Q ⊆ closure M.Ω ×ˢ Icc 0 M.T := prod_mono subset_closure Ioo_subset_Icc_self
  have hQmeas : MeasurableSet M.Q := hΩ.measurableSet.prod measurableSet_Ioo
  have hφm : AEStronglyMeasurable φs (volume.restrict M.Q) :=
      (hφc.mono hQsub).aestronglyMeasurable hQmeas
  have hQfin : IsFiniteMeasure (volume.restrict M.Q) := by rw [hQm]; infer_instance
  have hφ2 : MemLp φs 2 (volume.restrict M.Q) := by
    refine MemLp.of_bound hφm K ?_
    filter_upwards [self_mem_ae_restrict hQmeas] with z hz
    have := hrange z (hQsub hz)
    exact abs_le.2 ⟨by linarith [this.1, (abs_le.1 hKa).1], by linarith [this.2, (abs_le.1 hKb).2]⟩
  have eφ : ∀ᵐ t ∂(volume.restrict (Ioc 0 M.T)), slc (volume.restrict M.Ω) φs t = φ t := by
    have h1 := hφ2
    rw [hQm] at h1
    filter_upwards [slc_ae h1, ae_restrict_mem measurableSet_Ioc] with t a1 ht
    exact Lp.ext (a1.trans (hφs t ⟨ht.1.le, ht.2⟩).symm)
  obtain ⟨μs, hμs, eμ⟩ := exists_glue (prim_L2 hT.le h.sys.hμ.prim)
  obtain ⟨σs, hσs, eσ⟩ := exists_glue (prim_L2 hT.le h.sys.hσ.prim)
  obtain ⟨μt, Lμ, Dμ, tμ, nμ, aμ⟩ := glue_traj hΩ hT h.sys.hμ hM.μ₀_memH1.1 h.iμ (by
      rw [Q_measure]; exact hμs) eμ
  obtain ⟨φt, Lφ, Dφ, tφ, nφ, aφ⟩ := glue_traj hΩ hT h.sys.hφ hM.φ₀_memW0.1 h.iφ hφ2 eφ
  obtain ⟨σt, Lσ, Dσ, tσ, nσ, aσ⟩ := glue_traj hΩ hT h.sys.hσ hM.σ₀_memH1.1 h.iσ (by
      rw [Q_measure]; exact hσs) eσ
  obtain ⟨_, _, hfab⟩ := fab_props hM
  obtain ⟨⟨L, hL⟩, -⟩ := hfab a haJ b hbJ hab
  have hu₁' := hu₁
  have hu₂' := hu₂
  rw [hQm] at hu₁' hu₂'
  -- the pointwise equations on almost every slice
  have hS : ∀ᵐ t ∂(volume.restrict (Ioc 0 M.T)), ∀ᵐ x ∂(volume.restrict M.Ω),
      (M.α * μt (x, t) + φt (x, t) - Lμ (x, t) = M.P (φs (x, t)) * M.coupling (μs (x, t))
          (φs (x, t)) (σs (x, t)) -
          M.h (φs (x, t)) * u.1 (x, t) ∧
        M.β * φt (x, t) - Lφ (x, t) + deriv M.F (φs (x, t)) = μs (x, t) + M.χ * σs (x, t) ∧
        σt (x, t) - Lσ (x, t) = -M.χ * Lφ (x, t) - M.P (φs (x, t)) * M.coupling (μs (x, t))
            (φs (x, t)) (σs (x, t)) +
          u.2 (x, t)) ∧ |μs (x, t)| ≤ K ∧ |σs (x, t)| ≤ K := by
    filter_upwards [h.sys.e1, h.sys.e2, h.sys.e3, aμ, aφ, aσ, eu, slc_ae hu₁', slc_ae hu₂',
        ae_restrict_mem measurableSet_Ioc]
      with t e1 e2 e3 b1 b2 b3 b4 b5 b6 ht
    have hbt := hbd t ⟨ht.1.le, ht.2⟩
    rw [b4.1] at b5
    rw [b4.2] at b6
    filter_upwards [eqs_pt hM hK hKa hKb hL e1 e2 e3 hbt, hbt, b1.1, b1.2.1, b1.2.2, b2.1, b2.2.1,
        b2.2.2, b3.1, b3.2.1,
      b3.2.2, b5, b6] with x c0 c c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
    rw [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11] at c0
    rw [c1, c7] at c
    refine ⟨⟨by linarith [c0.1], by linarith [c0.2.1], ?_⟩, c.1, c.2.1⟩
    linarith [c0.2.2]
  -- measurability of the coefficients
  have mφ : AEStronglyMeasurable φs ((volume.restrict M.Ω).prod (volume.restrict (Ioc 0 M.T))) :=
      hQm ▸ hφm
  have mμ := hμs.aestronglyMeasurable
  have mσ := hσs.aestronglyMeasurable
  have mP : AEStronglyMeasurable (fun z => M.P (φs z)) ((volume.restrict M.Ω).prod
      (volume.restrict (Ioc 0 M.T))) :=
    hM.P_contDiff.continuous.comp_aestronglyMeasurable mφ
  have mh' : AEStronglyMeasurable (fun z => M.h (φs z)) ((volume.restrict M.Ω).prod
      (volume.restrict (Ioc 0 M.T))) :=
    hM.h_contDiff.continuous.comp_aestronglyMeasurable mφ
  have mF : AEStronglyMeasurable (fun z => deriv M.F (φs z)) ((volume.restrict M.Ω).prod
      (volume.restrict (Ioc 0 M.T))) := by
    rw [← hQm]
    have h1 : ContinuousOn (deriv M.F) M.interval :=
      (F_smooth hM).continuousOn_deriv_of_isOpen (J_open M) (by norm_num)
    have h2 : ContinuousOn (fun z => deriv M.F (φs z)) M.Q :=
      h1.comp (hφc.mono hQsub) fun z hz => J_mem M haJ hbJ (hrange z (hQsub hz))
    exact h2.aestronglyMeasurable hQmeas
  have mc : AEStronglyMeasurable (fun z => M.coupling (μs z) (φs z) (σs z))
      ((volume.restrict M.Ω).prod (volume.restrict (Ioc 0 M.T))) :=
    (mσ.add ((aestronglyMeasurable_const.sub mφ).const_mul M.χ)).sub mμ
  have q : ∀ {f : E 3 × ℝ → ℝ}, MemLp f 2 (volume.restrict (NeumannCylinder.cylinder M.Ω M.T)) →
      AEStronglyMeasurable f ((volume.restrict M.Ω).prod (volume.restrict (Ioc 0 M.T))) :=
          fun hf => by
    rw [Q_measure] at hf; exact hf.aestronglyMeasurable
  have s0 : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton 0
  have E1 := unslice (S := {0}) (e := fun z => M.α * μt z + φt z - Lμ z -
      (M.P (φs z) * M.coupling (μs z) (φs z) (σs z) - M.h (φs z) * u.1 z))
    ((((q tμ.2.1).const_mul M.α).add (q tφ.2.1)).sub (q nμ.2.1) |>.sub
        ((mP.mul mc).sub (mh'.mul hu₁'.aestronglyMeasurable))) s0 (by
      filter_upwards [hS] with t h1; filter_upwards [h1] with x h2; exact sub_eq_zero.2 h2.1.1)
  have E2 := unslice (S := {0}) (e := fun z => M.β * φt z - Lφ z + deriv M.F (φs z) - (μs z + M.χ *
      σs z))
    ((((q tφ.2.1).const_mul M.β).sub (q nφ.2.1)).add mF |>.sub (mμ.add (mσ.const_mul M.χ))) s0 (by
      filter_upwards [hS] with t h1; filter_upwards [h1] with x h2; exact sub_eq_zero.2 h2.1.2.1)
  have E3 := unslice (S := {0}) (e := fun z => σt z - Lσ z -
      (-M.χ * Lφ z - M.P (φs z) * M.coupling (μs z) (φs z) (σs z) + u.2 z))
    (((q tσ.2.1).sub (q nσ.2.1)).sub ((((q nφ.2.1).const_mul (-M.χ)).sub (mP.mul mc)).add
        hu₂'.aestronglyMeasurable)) s0 (by
      filter_upwards [hS] with t h1; filter_upwards [h1] with x h2; exact sub_eq_zero.2 h2.1.2.2)
  have B1 := unslice mμ (S := Icc (-K) K) measurableSet_Icc (by
      filter_upwards [hS] with t h1; filter_upwards [h1] with x h2; exact abs_le.1 h2.2.1)
  have B2 := unslice mσ (S := Icc (-K) K) measurableSet_Icc (by
      filter_upwards [hS] with t h1; filter_upwards [h1] with x h2; exact abs_le.1 h2.2.2)
  refine ⟨μs, φs, σs, ⟨⟨μt, φt, σt, Lμ, Lφ, Lσ, Dμ, Dφ, Dσ, tμ, tφ, tσ, nμ, nφ, nσ, ?_⟩, ?_, ?_, ?_,
      ?_⟩, hφs⟩
  · rw [hQm]
    filter_upwards [E1, E2, E3] with z h1 h2 h3
    exact ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2, sub_eq_zero.1 h3⟩
  · rw [hQm]; exact memLp_top_of_bound mμ K (B1.mono fun z hz => abs_le.2 hz)
  · rw [hQm]; exact memLp_top_of_bound mσ K (B2.mono fun z hz => abs_le.2 hz)
  · rw [closure_Q hM]; exact hφc
  · rw [closure_Q hM]; exact fun z hz => J_mem M haJ hbJ (hrange z hz)

end

/-! ### Uniqueness for the abstract system -/

section

open MeasureTheory Set Filter
open scoped Topology NNReal RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The pointwise energy inequality for the difference of two solutions. The terms with the
operator are absorbed by its nonnegativity on suitable combinations of the components. -/
private theorem diff_pt {𝒢 : Submodule ℝ (H × H)} (h𝒢 : SA 𝒢) {α β χ c C : ℝ} (hα : 0 < α)
    (hc : 0 ≤ c)
    (hC : 0 ≤ C) {m p s m' p' s' zm zp zs g₁ g₂ f : H}
    (hm : (m, zm) ∈ 𝒢) (hp : (p, zp) ∈ 𝒢) (hs : (s, zs) ∈ 𝒢)
    (e1 : α • m' + p' + zm = g₁) (e2 : β • p' + zp + f = m + χ • s) (e3 : s' + zs = χ • zp + g₂)
    (hf : -(c * ‖p‖ ^ 2) ≤ ⟪f, p⟫) (h₁ : ‖g₁‖ ≤ C * (‖m‖ + ‖p‖ + ‖s‖))
    (h₂ : ‖g₂‖ ≤ C * (‖m‖ + ‖p‖ + ‖s‖)) :
    2 * ⟪s, s'⟫ + 2 * ⟪α • m + p, α • m' + p'⟫ + (χ ^ 2 + α⁻¹) * (β * (2 * ⟪p, p'⟫)) ≤
      6 * (2 * C * (1 + α⁻¹) + (χ ^ 2 + α⁻¹) * (α⁻¹ + |χ| + c)) *
        (‖s‖ ^ 2 + ‖α • m + p‖ ^ 2 + ‖p‖ ^ 2) := by
  have hαi : 0 < α⁻¹ := inv_pos.2 hα
  obtain ⟨w, hw⟩ : ∃ w, w = α • m + p := ⟨_, rfl⟩
  have b1 := congrArg (fun v => ⟪α • m + p, v⟫) e1
  have b2 := congrArg (fun v => ⟪p, v⟫) e2
  have b3 := congrArg (fun v => ⟪s, v⟫) e3
  rw [inner_add_right] at b1
  simp only [inner_add_right, inner_smul_right] at b2 b3
  -- nonnegativity on `s - χ p` and on `2 α m + p`
  have k1 := h𝒢.nonneg _ (𝒢.sub_mem hs (𝒢.smul_mem χ hp))
  have k2 := h𝒢.nonneg _ (𝒢.add_mem (𝒢.smul_mem (2 * α) hm) hp)
  have k3 := h𝒢.nonneg _ hs
  have k4 := h𝒢.nonneg _ hp
  have y1 := h𝒢.symm _ hs _ hp
  have y2 := h𝒢.symm _ hm _ hp
  simp only [Prod.smul_mk, Prod.mk_sub_mk, Prod.mk_add_mk, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    at k1 k2 k3 k4 y1 y2
  have a5 : ⟪α • m + p, zm⟫ = α * ⟪zm, m⟫ + ⟪zm, p⟫ := by
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_comm zm m,
      real_inner_comm zm p]
  rw [a5] at b1
  rw [real_inner_comm zp p, real_inner_comm f p] at b2
  rw [real_inner_comm zs s, real_inner_comm zp s] at b3
  rw [real_inner_comm zp m] at y2
  rw [real_inner_comm zp s] at y1
  rw [y1] at k1
  rw [y2] at k2 b1
  rw [← hw] at b1 ⊢
  set D := ⟪zp, p⟫
  -- the operator terms
  have t1 : 2 * (χ * ⟪zp, s⟫) - 2 * ⟪zs, s⟫ ≤ χ ^ 2 * D := by linarith
  have t2 : -2 * (α * ⟪zm, m⟫ + ⟪zp, m⟫) ≤ α⁻¹ * D := by
    have h1 : 0 ≤ α⁻¹ * (4 * α ^ 2 * ⟪zm, m⟫ + 4 * α * ⟪zp, m⟫ + D) :=
      mul_nonneg hαi.le (by linarith)
    have h2 : α⁻¹ * (4 * α ^ 2 * ⟪zm, m⟫ + 4 * α * ⟪zp, m⟫ + D) =
        4 * (α * ⟪zm, m⟫ + ⟪zp, m⟫) + α⁻¹ * D := by field_simp
    have h3 : 0 ≤ α⁻¹ * D := mul_nonneg hαi.le k4
    linarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = χ ^ 2 + α⁻¹ := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hκD : 0 ≤ κ * D := mul_nonneg hκ0 k4
  have hκD' : κ * D = χ ^ 2 * D + α⁻¹ * D := by rw [hκ, add_mul]
  -- sizes
  obtain ⟨P, hP⟩ : ∃ P, P = ‖s‖ + ‖w‖ + ‖p‖ := ⟨_, rfl⟩
  have np := norm_nonneg p
  have ns := norm_nonneg s
  have nw := norm_nonneg w
  have nm := norm_nonneg m
  have PP : 0 ≤ P := by linarith
  have hpP : ‖p‖ ≤ P := by linarith
  have hsP : ‖s‖ ≤ P := by linarith
  have hwP : ‖w‖ ≤ P := by linarith
  have hmP : ‖m‖ ≤ α⁻¹ * P := by
    have : m = α⁻¹ • (w - p) := by
      rw [hw, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hαi]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith)) hαi.le
  have hP2 : P ^ 2 ≤ 3 * (‖s‖ ^ 2 + ‖w‖ ^ 2 + ‖p‖ ^ 2) := by
    rw [hP]
    linarith [sq_nonneg (‖s‖ - ‖w‖), sq_nonneg (‖s‖ - ‖p‖), sq_nonneg (‖w‖ - ‖p‖)]
  have hαP : 0 ≤ α⁻¹ * P := by positivity
  have hN : ‖m‖ + ‖p‖ + ‖s‖ ≤ (1 + α⁻¹) * P := by linarith
  have t6 : ⟪s, g₂⟫ ≤ C * (1 + α⁻¹) * P ^ 2 := by
    refine (real_inner_le_norm _ _).trans ?_
    refine (mul_le_mul hsP (h₂.trans (mul_le_mul_of_nonneg_left hN hC)) (norm_nonneg _) PP).trans
      (le_of_eq (by ring))
  have t7 : ⟪w, g₁⟫ ≤ C * (1 + α⁻¹) * P ^ 2 := by
    refine (real_inner_le_norm _ _).trans ?_
    refine (mul_le_mul hwP (h₁.trans (mul_le_mul_of_nonneg_left hN hC)) (norm_nonneg _) PP).trans
      (le_of_eq (by ring))
  have t8 : ⟪p, m⟫ ≤ α⁻¹ * P ^ 2 := by
    refine (real_inner_le_norm _ _).trans ((mul_le_mul hpP hmP nm PP).trans (le_of_eq (by ring)))
  have t9 : χ * ⟪p, s⟫ ≤ |χ| * P ^ 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg χ)
    exact (mul_le_mul hpP hsP ns PP).trans (le_of_eq (by ring))
  have t10 : c * ‖p‖ ^ 2 ≤ c * P ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ np hpP 2) hc
  have t11 : κ * (β * ⟪p, p'⟫) ≤ κ * ((α⁻¹ + |χ| + c) * P ^ 2 - D) :=
    mul_le_mul_of_nonneg_left (by linarith) hκ0
  have hb : 0 ≤ 2 * (2 * C * (1 + α⁻¹) + κ * (α⁻¹ + |χ| + c)) := by positivity
  have t12 := mul_le_mul_of_nonneg_left hP2 hb
  rw [← hκ]
  linarith

variable [CompleteSpace H]

/-- **Uniqueness** for the abstract system: two solutions with the same initial values agree when
the differences of their sources are bounded by the difference of the solutions. -/
private theorem sys_unique {𝒢 : Submodule ℝ (H × H)} (h𝒢 : SA 𝒢) {T α β χ c C : ℝ} (hT : 0 ≤ T)
    (hα : 0 < α) (hβ : 0 < β) {f : H → H} {Φ : H → ℝ} (hf : Pot 𝒢 f Φ c) (hC : 0 ≤ C)
    {μ₁ μ₁' zμ₁ φ₁ φ₁' zφ₁ σ₁ σ₁' zσ₁ n₁ n₂ μ₂ μ₂' zμ₂ φ₂ φ₂' zφ₂ σ₂ σ₂' zσ₂ r₁ r₂ : ℝ → H}
    (h : Sys 𝒢 0 T α β χ f μ₁ μ₁' zμ₁ φ₁ φ₁' zφ₁ σ₁ σ₁' zσ₁ n₁ n₂)
    (k : Sys 𝒢 0 T α β χ f μ₂ μ₂' zμ₂ φ₂ φ₂' zφ₂ σ₂ σ₂' zσ₂ r₁ r₂)
    (iμ : μ₁ 0 = μ₂ 0) (iφ : φ₁ 0 = φ₂ 0) (iσ : σ₁ 0 = σ₂ 0)
    (hn : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      ‖n₁ t - r₁ t‖ ≤ C * (‖μ₁ t - μ₂ t‖ + ‖φ₁ t - φ₂ t‖ + ‖σ₁ t - σ₂ t‖) ∧
      ‖n₂ t - r₂ t‖ ≤ C * (‖μ₁ t - μ₂ t‖ + ‖φ₁ t - φ₂ t‖ + ‖σ₁ t - σ₂ t‖)) {t : ℝ}
    (ht : t ∈ Icc 0 T) : μ₁ t = μ₂ t ∧ φ₁ t = φ₂ t ∧ σ₁ t = σ₂ t := by
  have hαi : 0 < α⁻¹ := inv_pos.2 hα
  have hc := hf.c_nonneg
  have pm := h.hμ.prim.sub k.hμ.prim
  have pp := h.hφ.prim.sub k.hφ.prim
  have ps := h.hσ.prim.sub k.hσ.prim
  have pw := (pm.const_smul α).add pp
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = χ ^ 2 + α⁻¹ := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hκβ : 0 < κ * β := mul_pos hκ0 hβ
  have pY := ((ps.normSq hT).add (pw.normSq hT)).add ((pp.normSq hT).const_smul (κ * β))
  obtain ⟨B, hB⟩ : ∃ B, B = 6 * (2 * C * (1 + α⁻¹) + κ * (α⁻¹ + |χ| + c)) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have g : ∀ {u z : ℝ → H}, (∀ᵐ t ∂(volume.restrict (Ioc 0 T)), yG 𝒢 0 (u t) (z t)) →
      ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), (u t, z t) ∈ 𝒢 := fun hu => by simpa [yG] using hu
  have key := pY.gronwall (b := B * (1 + (κ * β)⁻¹)) (a := 0) le_rfl (by positivity) hT (by
    filter_upwards [h.e1, k.e1, h.e2, k.e2, h.e3, k.e3, g h.hμ.graph, g k.hμ.graph, g h.hφ.graph,
      g k.hφ.graph, g h.hσ.graph, g k.hσ.graph, hn] with t a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7
    have h1 := diff_pt h𝒢 (m := μ₁ t - μ₂ t) (p := φ₁ t - φ₂ t) (s := σ₁ t - σ₂ t)
      (m' := μ₁' t - μ₂' t) (p' := φ₁' t - φ₂' t) (s' := σ₁' t - σ₂' t)
      (g₁ := n₁ t - r₁ t) (g₂ := n₂ t - r₂ t) (f := f (φ₁ t) - f (φ₂ t)) (χ := χ)
      hα hc hC (𝒢.sub_mem a4 b4) (𝒢.sub_mem a5 b5) (𝒢.sub_mem a6 b6)
      (by rw [← a1, ← b1, smul_sub]; abel)
      (by
        rw [show μ₁ t - μ₂ t + χ • (σ₁ t - σ₂ t) = (μ₁ t + χ • σ₁ t) - (μ₂ t + χ • σ₂ t) by
          rw [smul_sub]; abel, ← a2, ← b2, smul_sub]
        abel)
      (by
        rw [show χ • (zφ₁ t - zφ₂ t) + (n₂ t - r₂ t) = (χ • zφ₁ t + n₂ t) - (χ • zφ₂ t + r₂ t) by
          rw [smul_sub]; abel, ← a3, ← b3]
        abel)
      (hf.mono _ _) a7.1 a7.2
    rw [← hκ, ← hB] at h1
    simp only [smul_eq_mul, add_zero]
    have x1 := sq_nonneg ‖σ₁ t - σ₂ t‖
    have x2 := sq_nonneg ‖α • (μ₁ t - μ₂ t) + (φ₁ t - φ₂ t)‖
    have x3 := sq_nonneg ‖φ₁ t - φ₂ t‖
    set y1 := ‖σ₁ t - σ₂ t‖ ^ 2
    set y2 := ‖α • (μ₁ t - μ₂ t) + (φ₁ t - φ₂ t)‖ ^ 2
    set y3 := ‖φ₁ t - φ₂ t‖ ^ 2
    have x4 : y1 + y2 + y3 ≤ (1 + (κ * β)⁻¹) * (y1 + y2 + κ * β * y3) := by
      have h2 : (1 + (κ * β)⁻¹) * (y1 + y2 + κ * β * y3) =
          y1 + y2 + y3 + ((κ * β)⁻¹ * (y1 + y2) + κ * β * y3) := by field_simp; ring
      rw [h2]
      have : 0 ≤ (κ * β)⁻¹ * (y1 + y2) + κ * β * y3 := by positivity
      linarith
    have x5 := mul_le_mul_of_nonneg_left x4 hB0
    linarith) ht
  simp only [iμ, iφ, iσ, sub_self, smul_zero, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_mul, mul_zero, smul_eq_mul] at key
  have x1 := sq_nonneg ‖σ₁ t - σ₂ t‖
  have x2 := sq_nonneg ‖α • (μ₁ t - μ₂ t) + (φ₁ t - φ₂ t)‖
  have x3 := mul_nonneg hκβ.le (sq_nonneg ‖φ₁ t - φ₂ t‖)
  have z1 : ‖σ₁ t - σ₂ t‖ ^ 2 = 0 := by linarith
  have z2 : ‖α • (μ₁ t - μ₂ t) + (φ₁ t - φ₂ t)‖ ^ 2 = 0 := by linarith
  have z3 : κ * β * ‖φ₁ t - φ₂ t‖ ^ 2 = 0 := by linarith
  have z3' := (mul_eq_zero.1 z3).resolve_left hκβ.ne'
  have w1 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 z1)
  have w2 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 z2)
  have w3 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 z3')
  rw [w3, add_zero, smul_eq_zero_iff_right hα.ne'] at w2
  exact ⟨sub_eq_zero.1 w2, sub_eq_zero.1 w3, sub_eq_zero.1 w1⟩

end

/-! ### Changing the truncation and uniqueness of truncated solutions -/

section

open MeasureTheory Set Filter
open scoped Topology NNReal RealInnerProductSpace ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.NeumannCylinder
open Domains.Biology.CancerGenomics.ChemotacticTumourControl

/-- Inactive truncations can be changed. -/
private theorem HS.change {M : Model} (hM : M.Assumptions) {K K' a b a' b' Um : ℝ} (hK' : 0 ≤ K')
    (hKK : K' ≤ K)
    (haJ : a ∈ M.interval) (hbJ : b ∈ M.interval) (haJ' : a' ∈ M.interval) (hbJ' : b' ∈ M.interval)
        (hab' : a' ≤ b')
    (haa : a ≤ a') (hbb : b' ≤ b) (hKa : |a'| ≤ K') (hKb : |b'| ≤ K')
    {μ μ' zμ φ φ' zφ σ σ' zσ U₁ U₂ : ℝ → HL M.Ω} (h : HS M K a b Um μ μ' zμ φ φ' zφ σ σ' zσ U₁ U₂)
    (hbd : ∀ t ∈ Icc 0 M.T, ∀ᵐ x ∂(volume.restrict M.Ω), |μ t x| ≤ K' ∧ |σ t x| ≤ K' ∧ φ t x ∈
        Icc a' b') :
    HS M K' a' b' Um μ μ' zμ φ φ' zφ σ σ' zσ U₁ U₂ := by
  have hfin := fin_dom hM
  obtain ⟨BP, hBP0, hBP⟩ := bdd_of hM.P_bounded
  obtain ⟨_, _, hfab⟩ := fab_props hM
  obtain ⟨⟨L, hL⟩, -⟩ := hfab a haJ b hbJ (haa.trans (hab'.trans hbb))
  obtain ⟨⟨L', hL'⟩, -⟩ := hfab a' haJ' b' hbJ' hab'
  have hPc := hM.P_contDiff.continuous
  have hK : 0 ≤ K := hK'.trans hKK
  have e1 : ∀ᵐ t ∂(volume.restrict (Ioc 0 M.T)), nq M.P M.χ K (μ t, φ t, σ t) = nq M.P M.χ K'
      (μ t, φ t, σ t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    refine Lp.ext ?_
    filter_upwards [hbd t ⟨ht.1.le, ht.2⟩, nq_ae hBP hPc M.χ hK (μ t, φ t, σ t),
        nq_ae hBP hPc M.χ hK' (μ t, φ t, σ t)]
      with x h1 h2 h3
    have h4 : |φ t x| ≤ K' := abs_le.2 ⟨by linarith [h1.2.2.1, (abs_le.1 hKa).1], by
        linarith [h1.2.2.2, (abs_le.1 hKb).2]⟩
    rw [h2, h3, qK, qK, cl_eq h1.2.1, cl_eq h4, cl_eq h1.1, cl_eq (h1.2.1.trans hKK),
        cl_eq (h4.trans hKK), cl_eq (h1.1.trans hKK)]
  have e2 : ∀ᵐ t ∂(volume.restrict (Ioc 0 M.T)), nem (fab M a b) (φ t) = nem (fab M a' b') (φ t) :=
      by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    refine Lp.ext ?_
    filter_upwards [hbd t ⟨ht.1.le, ht.2⟩, nem_ae hL (φ t), nem_ae hL' (φ t)] with x h1 h2 h3
    rw [h2, h3, fab_eq h1.2.2, fab_eq ⟨haa.trans h1.2.2.1, h1.2.2.2.trans hbb⟩]
  refine ⟨⟨h.sys.hμ, h.sys.hφ, h.sys.hσ, h.sys.hn₁.ae_eq ?_, h.sys.hn₂.ae_eq ?_, ?_, ?_, ?_⟩, h.iμ,
      h.iφ, h.iσ, h.bU⟩
  · filter_upwards [e1] with t a1; rw [a1]
  · filter_upwards [e1] with t a1; rw [a1]
  · filter_upwards [e1, h.sys.e1] with t a1 a2; rw [a2, a1]
  · filter_upwards [e2, h.sys.e2] with t a1 a2; rw [← a2, a1]
  · filter_upwards [e1, h.sys.e3] with t a1 a2; rw [a2, a1]

/-- **Uniqueness** of the truncated solution for given controls. -/
private theorem hs_unique {M : Model} (hM : M.Assumptions) {K a b Um : ℝ} (hUm : 0 ≤ Um)
    (hK : 0 ≤ K)
    (ha : a ∈ M.interval) (hb : b ∈ M.interval) (hab : a ≤ b)
    {μ₁ μ₁' zμ₁ φ₁ φ₁' zφ₁ σ₁ σ₁' zσ₁ μ₂ μ₂' zμ₂ φ₂ φ₂' zφ₂ σ₂ σ₂' zσ₂ U₁ U₂ : ℝ → HL M.Ω}
    (h : HS M K a b Um μ₁ μ₁' zμ₁ φ₁ φ₁' zφ₁ σ₁ σ₁' zσ₁ U₁ U₂)
    (k : HS M K a b Um μ₂ μ₂' zμ₂ φ₂ φ₂' zφ₂ σ₂ σ₂' zσ₂ U₁ U₂) {t : ℝ} (ht : t ∈ Icc 0 M.T) :
    μ₁ t = μ₂ t ∧ φ₁ t = φ₂ t ∧ σ₁ t = σ₂ t := by
  have hfin := fin_dom hM
  have hΩ := domain_isOpen hM.domain
  obtain ⟨BP, hBP0, hBP⟩ := bdd_of hM.P_bounded
  obtain ⟨Bh, hBh0, hBh⟩ := bdd_of hM.h_bounded
  obtain ⟨LP, hLP⟩ := hM.P_lipschitz
  obtain ⟨Lh, hLh⟩ := hM.h_lipschitz
  obtain ⟨c, hc, hfab⟩ := fab_props hM
  obtain ⟨⟨L, hL⟩, hmono⟩ := hfab a ha b hb hab
  have hP := pot_Pot hΩ hM.domain.isBounded hL hc hmono
  obtain ⟨Cq, hCq⟩ := nq_lip (ν := volume.restrict M.Ω) hBP hLP M.χ hK
  have hq : ∀ t, ‖nq M.P M.χ K (μ₁ t, φ₁ t, σ₁ t) - nq M.P M.χ K (μ₂ t, φ₂ t, σ₂ t)‖ ≤
      Cq * (‖μ₁ t - μ₂ t‖ + ‖φ₁ t - φ₂ t‖ + ‖σ₁ t - σ₂ t‖) := fun t => by
    have h1 := hCq.dist_le_mul (μ₁ t, φ₁ t, σ₁ t) (μ₂ t, φ₂ t, σ₂ t)
    rw [dist_eq_norm, dist_eq_norm, Prod.mk_sub_mk, Prod.mk_sub_mk, Prod.norm_mk, Prod.norm_mk]
      at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ Cq.2)
    have n1 := norm_nonneg (μ₁ t - μ₂ t)
    have n2 := norm_nonneg (φ₁ t - φ₂ t)
    have n3 := norm_nonneg (σ₁ t - σ₂ t)
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  have e0 : ∀ {f g : HL M.Ω} {r : E 3 → ℝ}, ⇑f =ᵐ[volume.restrict M.Ω] r →
      ⇑g =ᵐ[volume.restrict M.Ω] r → f = g := fun h1 h2 => Lp.ext (h1.trans h2.symm)
  refine sys_unique (Neu_SA hΩ) hM.T_pos.le hM.α_pos hM.β_pos hP (C := Cq + Lh * Um)
    (by positivity) h.sys k.sys (e0 h.iμ k.iμ) (e0 h.iφ k.iφ) (e0 h.iσ k.iσ) ?_ ht
  filter_upwards [h.bU] with s hs
  have q1 := hq s
  have q2 := mh_lip hBh hLh hs.1 (φ₁ s) (φ₂ s)
  have n1 := norm_nonneg (μ₁ s - μ₂ s)
  have n3 := norm_nonneg (σ₁ s - σ₂ s)
  have p1 : 0 ≤ (Lh : ℝ) * Um * (‖μ₁ s - μ₂ s‖ + ‖σ₁ s - σ₂ s‖) := by positivity
  have p2 : 0 ≤ (Lh : ℝ) * Um * (‖μ₁ s - μ₂ s‖ + ‖φ₁ s - φ₂ s‖ + ‖σ₁ s - σ₂ s‖) := by positivity
  constructor
  · rw [sub_sub_sub_comm]
    refine (norm_sub_le _ _).trans ?_
    linarith
  · rw [sub_sub_sub_cancel_left, norm_sub_rev]
    linarith

end

/-! ### Slices of controls and of strong solutions -/

section

open MeasureTheory Set Filter
open scoped Topology NNReal RealInnerProductSpace ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.NeumannCylinder
open Domains.Biology.CancerGenomics.ChemotacticTumourControl

/-- Controls in the ball `U_R` are bounded almost everywhere by `max R 0`. -/
private theorem ball_bdd {M : Model} {R : ℝ} {u : Control} (hu : u ∈ M.controlBall R) :
    ∀ᵐ z ∂(volume.restrict M.Q), |u.1 z| ≤ max R 0 ∧ |u.2 z| ≤ max R 0 := by
  have key : ∀ {f : SpaceTime → ℝ}, MemLp f ⊤ (volume.restrict M.Q) →
      eLpNorm f ⊤ (volume.restrict M.Q) ≤ ENNReal.ofReal R →
      ∀ᵐ z ∂(volume.restrict M.Q), |f z| ≤ max R 0 := by
    intro f hf hR
    have h1 := ae_le_eLpNormEssSup (f := f) (μ := volume.restrict M.Q)
    rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at h1
    filter_upwards [h1] with z hz
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hz.trans hR)
    rw [ENNReal.toReal_ofReal'] at h2
    simpa using h2
  have h := hu.2.2.le
  filter_upwards [key hu.1 ((le_max_left _ _).trans h), key hu.2.1 ((le_max_right _ _).trans h)]
    with z a b using ⟨a, b⟩

/-- The slices of a bounded control are bounded. -/
private theorem slc_bdd {M : Model} (hM : M.Assumptions) {u : Control} {Um : ℝ}
    (hu₁ : MemLp u.1 2 (volume.restrict M.Q)) (hu₂ : MemLp u.2 2 (volume.restrict M.Q))
    (hub : ∀ᵐ z ∂(volume.restrict M.Q), |u.1 z| ≤ Um ∧ |u.2 z| ≤ Um) :
    ∀ᵐ t ∂(volume.restrict (Ioc 0 M.T)),
      (∀ᵐ x ∂(volume.restrict M.Ω), |slc (volume.restrict M.Ω) u.1 t x| ≤ Um) ∧
      ∀ᵐ x ∂(volume.restrict M.Ω), |slc (volume.restrict M.Ω) u.2 t x| ≤ Um := by
  have hfin := fin_dom hM
  have hQm : (volume.restrict M.Q : Measure (E 3 × ℝ)) = (volume.restrict M.Ω).prod
      (volume.restrict (Ioc 0 M.T)) := Q_measure M.Ω M.T
  rw [hQm] at hu₁ hu₂ hub
  filter_upwards [ae_slice hub, slc_ae hu₁, slc_ae hu₂] with t a b c
  constructor
  · filter_upwards [a, b] with x a1 b1; rw [b1]; exact a1.1
  · filter_upwards [a, c] with x a1 c1; rw [c1]; exact a1.2

/-- Two functions with the same slices agree almost everywhere on the cylinder. -/
private theorem ae_eq_of_slc {M : Model} (hM : M.Assumptions) {f g : SpaceTime → ℝ}
    (hf : MemLp f 2 (volume.restrict M.Q)) (hg : MemLp g 2 (volume.restrict M.Q))
    {F G : ℝ → HL M.Ω}
    (hF : ∀ᵐ t ∂(volume.restrict (Ioc 0 M.T)), ⇑(F t) =ᵐ[volume.restrict M.Ω] fun x => f (x, t))
    (hG : ∀ᵐ t ∂(volume.restrict (Ioc 0 M.T)), ⇑(G t) =ᵐ[volume.restrict M.Ω] fun x => g (x, t))
    (h : ∀ t ∈ Icc 0 M.T, F t = G t) : f =ᵐ[volume.restrict M.Q] g := by
  have hfin := fin_dom hM
  have hQm : (volume.restrict M.Q : Measure (E 3 × ℝ)) = (volume.restrict M.Ω).prod
      (volume.restrict (Ioc 0 M.T)) := Q_measure M.Ω M.T
  rw [hQm] at hf hg ⊢
  have h1 := unslice (hf.aestronglyMeasurable.sub hg.aestronglyMeasurable) (S := {0})
    (measurableSet_singleton 0) (by
      filter_upwards [hF, hG, ae_restrict_mem measurableSet_Ioc] with t a b ht
      rw [h t ⟨ht.1.le, ht.2⟩] at a
      filter_upwards [a, b] with x c d
      exact sub_eq_zero.2 (c.symm.trans d))
  filter_upwards [h1] with z hz using sub_eq_zero.1 hz

/-- A function whose slices are bounded by `K` has `L^∞` norm at most `K`. -/
private theorem eLpNorm_le_of_slc {M : Model} (hM : M.Assumptions) {f : SpaceTime → ℝ} {K : ℝ}
    (hf : MemLp f 2 (volume.restrict M.Q)) {F : ℝ → HL M.Ω}
    (hF : ∀ᵐ t ∂(volume.restrict (Ioc 0 M.T)), ⇑(F t) =ᵐ[volume.restrict M.Ω] fun x => f (x, t))
    (h : ∀ t ∈ Icc 0 M.T, ∀ᵐ x ∂(volume.restrict M.Ω), |F t x| ≤ K) :
    eLpNorm f ⊤ (volume.restrict M.Q) ≤ ENNReal.ofReal K := by
  have hfin := fin_dom hM
  have hQm : (volume.restrict M.Q : Measure (E 3 × ℝ)) = (volume.restrict M.Ω).prod
      (volume.restrict (Ioc 0 M.T)) := Q_measure M.Ω M.T
  rw [hQm] at hf ⊢
  have h1 := unslice hf.aestronglyMeasurable (S := Icc (-K) K) measurableSet_Icc (by
      filter_upwards [hF, ae_restrict_mem measurableSet_Ioc] with t a ht
      filter_upwards [a, h t ⟨ht.1.le, ht.2⟩] with x c d
      rw [← c]; exact abs_le.1 d)
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound (h1.mono fun z hz => abs_le.2 hz)

end

/-- **Strong well-posedness of the chemotactic tumour system with uniform separation.** Under
`Model.Assumptions` ((W1)–(W4), (S1)–(S4), (2.33)–(2.34) on a smooth bounded domain `Ω ⊂ ℝ³`),
for every `R` there are `r_*, r^*` in `(r₋, r₊)` and `K` such that every control `u` in
`U_R = {u ∈ L^∞(Q)² | ‖u‖_∞ < R}` has a strong solution `(μ, φ, σ)` of (1.2)–(1.6), unique up to
null sets of `Q`, and every strong solution satisfies `r_* ≤ φ ≤ r^*` on `Q̄` and
`‖μ‖_{L^∞(Q)}, ‖σ‖_{L^∞(Q)} ≤ K`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Theorem 2.3, (2.35)–(2.39). -/
public theorem exists_unique_stateSolution (M : Model) (hM : M.Assumptions) (R : ℝ) :
    ∃ rLow rHigh K : ℝ, rLow ∈ M.interval ∧ rHigh ∈ M.interval ∧
      ∀ u ∈ M.controlBall R,
        (∃ μ φ σ : SpaceTime → ℝ, M.IsStateSolution u μ φ σ) ∧
        (∀ μ φ σ μ' φ' σ' : SpaceTime → ℝ, M.IsStateSolution u μ φ σ →
          M.IsStateSolution u μ' φ' σ' → μ =ᵐ[volume.restrict M.Q] μ' ∧
            φ =ᵐ[volume.restrict M.Q] φ' ∧ σ =ᵐ[volume.restrict M.Q] σ') ∧
        ∀ μ φ σ : SpaceTime → ℝ, M.IsStateSolution u μ φ σ →
          (∀ z ∈ closure M.Q, rLow ≤ φ z ∧ φ z ≤ rHigh) ∧
          eLpNorm μ ⊤ (volume.restrict M.Q) ≤ ENNReal.ofReal K ∧
          eLpNorm σ ⊤ (volume.restrict M.Q) ≤ ENNReal.ofReal K := by
  have hfin := fin_dom hM
  have hΩ := domain_isOpen hM.domain
  have hT := hM.T_pos.le
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have hQm : (volume.restrict M.Q : Measure SpaceTime) = (volume.restrict M.Ω).prod
      (volume.restrict (Ioc 0 M.T)) := Q_measure M.Ω M.T
  have hQfin : IsFiniteMeasure (volume.restrict M.Q) := by rw [hQm]; infer_instance
  have hUm : 0 ≤ max R 0 := le_max_right _ _
  obtain ⟨K₀, a₁, b₁, C, D, hK₀, ha₁, hb₁, ha0, hb0, hC, hD, hφr, hun⟩ := unif hM hUm
  obtain ⟨K, hK, hKK, hKa, hKb⟩ : ∃ K, 0 ≤ K ∧ K₀ ≤ K ∧ |a₁| ≤ K ∧ |b₁| ≤ K :=
    ⟨K₀ + |a₁| + |b₁|, by positivity, by linarith [abs_nonneg a₁, abs_nonneg b₁],
      by linarith [abs_nonneg b₁], by linarith [abs_nonneg a₁]⟩
  have hab : a₁ ≤ b₁ := ha0.trans hb0
  refine ⟨a₁, b₁, K₀, ha₁, hb₁, fun u hu => ?_⟩
  have hub := ball_bdd hu
  have hu₁ := hu.1.mono_exponent (p := 2) le_top
  have hu₂ := hu.2.1.mono_exponent (p := 2) le_top
  -- every strong solution is a bounded truncated solution with parameters `K, a₁, b₁`
  have hrep : ∀ μ φ σ : SpaceTime → ℝ, M.IsStateSolution u μ φ σ →
      ∃ m m' zm p p' zp s s' zs : ℝ → HL M.Ω,
        HS M K a₁ b₁ (max R 0) m m' zm p p' zp s s' zs
          (slc (volume.restrict M.Ω) u.1) (slc (volume.restrict M.Ω) u.2) ∧
        (∀ t ∈ Icc 0 M.T, ⇑(p t) =ᵐ[volume.restrict M.Ω] fun x => φ (x, t)) ∧
        (∀ᵐ t ∂(volume.restrict (Ioc 0 M.T)), ⇑(m t) =ᵐ[volume.restrict M.Ω] fun x => μ (x, t)) ∧
        (∀ᵐ t ∂(volume.restrict (Ioc 0 M.T)), ⇑(s t) =ᵐ[volume.restrict M.Ω] fun x => σ (x, t)) ∧
        ∀ t ∈ Icc 0 M.T, ∀ᵐ x ∂(volume.restrict M.Ω), |m t x| ≤ K₀ ∧ |s t x| ≤ K₀ ∧
          p t x ∈ Icc a₁ b₁ := by
    intro μ φ σ hst
    obtain ⟨K', a, b, hK', hKK', haJ, hbJ, haa, hbb, m, m', zm, p, p', zp, s, s', zs, hHS, hp,
      hms⟩ := to_HS hM hu₁ hu₂ hub hst ha₁ hb₁ K
    obtain ⟨-, -, -, hbd⟩ := hun K' a b hK' haJ hbJ haa hbb _ _ _ _ _ _ _ _ _ _ _ hHS
    exact ⟨m, m', zm, p, p', zp, s, s', zs,
      hHS.change hM hK hKK' haJ hbJ ha₁ hb₁ hab haa hbb hKa hKb fun t ht => by
        filter_upwards [hbd t ht] with x hx using ⟨hx.1.trans hKK, hx.2.1.trans hKK, hx.2.2⟩,
      hp, hms.mono fun _ h => h.1, hms.mono fun _ h => h.2, hbd⟩
  have hL2 : ∀ {μ φ σ : SpaceTime → ℝ}, M.IsStateSolution u μ φ σ →
      MemLp μ 2 (volume.restrict M.Q) ∧ MemLp φ 2 (volume.restrict M.Q) ∧
        MemLp σ 2 (volume.restrict M.Q) := by
    rintro μ φ σ ⟨⟨_, _, _, _, _, _, _, _, _, tμ, tφ, tσ, _⟩, _⟩
    exact ⟨tμ.1, tφ.1, tσ.1⟩
  have hae : ∀ {F : ℝ → HL M.Ω} {f : SpaceTime → ℝ},
      (∀ t ∈ Icc 0 M.T, ⇑(F t) =ᵐ[volume.restrict M.Ω] fun x => f (x, t)) →
      ∀ᵐ t ∂(volume.restrict (Ioc 0 M.T)), ⇑(F t) =ᵐ[volume.restrict M.Ω] fun x => f (x, t) := by
    intro F f h
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using h t ⟨ht.1.le, ht.2⟩
  refine ⟨?_, fun μ φ σ μ' φ' σ' h h' => ?_, fun μ φ σ h => ?_⟩
  · have mu₁ := hu₁
    have mu₂ := hu₂
    rw [hQm] at mu₁ mu₂
    obtain ⟨m, m', zm, p, p', zp, s, s', zs, hHS⟩ := hs_exists hM hUm hK ha₁ hb₁ hab
      (slc_memLp mu₁) (slc_memLp mu₂) (slc_bdd hM hu₁ hu₂ hub)
    obtain ⟨-, hl, hd, hbd⟩ := hun K a₁ b₁ hK ha₁ hb₁ le_rfl le_rfl _ _ _ _ _ _ _ _ _ _ _ hHS
    obtain ⟨μ, φ, σ, hst, -⟩ := of_HS hM hK ha₁ hb₁ hab hKa hKb hD hHS
      (fun t ht => by
        filter_upwards [hbd t ht] with x hx using ⟨hx.1.trans hKK, hx.2.1.trans hKK, hx.2.2⟩)
      hl hd hu₁ hu₂ (.of_forall fun _ => ⟨rfl, rfl⟩)
    exact ⟨μ, φ, σ, hst⟩
  · obtain ⟨m, _, _, p, _, _, s, _, _, h1, hp, hm, hs, -⟩ := hrep μ φ σ h
    obtain ⟨m', _, _, p', _, _, s', _, _, h2, hp', hm', hs', -⟩ := hrep μ' φ' σ' h'
    have hq := fun t (ht : t ∈ Icc 0 M.T) => hs_unique hM hUm hK ha₁ hb₁ hab h1 h2 ht
    obtain ⟨l1, l2, l3⟩ := hL2 h
    obtain ⟨l1', l2', l3'⟩ := hL2 h'
    exact ⟨ae_eq_of_slc hM l1 l1' hm hm' fun t ht => (hq t ht).1,
      ae_eq_of_slc hM l2 l2' (hae hp) (hae hp') fun t ht => (hq t ht).2.1,
      ae_eq_of_slc hM l3 l3' hs hs' fun t ht => (hq t ht).2.2⟩
  · obtain ⟨m, _, _, p, _, _, s, _, _, -, hp, hm, hs, hbd⟩ := hrep μ φ σ h
    obtain ⟨l1, -, l3⟩ := hL2 h
    refine ⟨?_, eLpNorm_le_of_slc hM l1 hm fun t ht => (hbd t ht).mono fun _ h => h.1,
      eLpNorm_le_of_slc hM l3 hs fun t ht => (hbd t ht).mono fun _ h => h.2.1⟩
    have hφc := h.2.2.2.1
    rw [closure_Q hM] at hφc ⊢
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    have hct : ContinuousOn (fun x => φ (x, t)) (closure M.Ω) :=
      hφc.comp (by fun_prop) fun y hy => ⟨hy, ht⟩
    constructor
    · have := le_on_closure hΩ hct.neg (b := -a₁) (by
        filter_upwards [hbd t ht, hp t ht] with y h1 h2
        rw [Pi.neg_apply, ← h2]; linarith [h1.2.2.1]) x hx
      simp only [Pi.neg_apply] at this
      linarith
    · exact le_on_closure hΩ hct (by
        filter_upwards [hbd t ht, hp t ht] with y h1 h2
        rw [← h2]; exact h1.2.2.2) x hx

end WantedExt.Biology.CancerGenomics.ChemotacticTumourControlWanted
