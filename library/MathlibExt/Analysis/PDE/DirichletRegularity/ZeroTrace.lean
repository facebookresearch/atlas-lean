/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.PDE.DirichletRegularity.Frozen
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import MathlibExt.MeasureTheory.Integral.YoungConvolution
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Function.Holder
import MathlibExt.Analysis.InnerProductSpace.CeaLemma
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Variational Dirichlet problems

The test graph lives in the whole-space product of two `L²` spaces. Thus its closure
retains the integration by parts identity across the boundary. The mass term controls the
value in the global problem. For comparisons on a ball the gradient alone is coercive by
the radius-dependent Poincaré bound.
-/

open MeasureTheory Metric Set Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.InnerProductSpace.CeaLemma

noncomputable section
namespace MathlibExt.Analysis.PDE.DirichletRegularity.Dirichlet

variable {d : ℕ} {U : Set (E d)} {φ : E d → ℝ} {a c r : ℝ}

/-- Whole-space scalar value and vector gradient in the `L²` product norm. -/
public abbrev Jet (d : ℕ) := WithLp 2
  (Lp ℝ 2 (volume : Measure (E d)) × Lp (E d) 2 (volume : Measure (E d)))

/-- The graph of the gradients of smooth functions compactly supported inside `U`. -/
@[expose] public def testGraph (U : Set (E d)) : Submodule ℝ (Jet d) where
  carrier := {u | ∃ φ, IsTestFunctionOn U φ ∧ ⇑u.fst =ᵐ[volume] φ ∧
    ⇑u.snd =ᵐ[volume] gradient φ}
  zero_mem' := by
    have ht : tsupport (fun _ : E d => (0 : ℝ)) = ∅ := by
      rw [tsupport, show Function.support (fun _ : E d => (0 : ℝ)) = ∅ by ext; simp,
        closure_empty]
    refine ⟨fun _ => 0, ⟨contDiff_const, show IsCompact (tsupport _) by rw [ht]; simp,
      ht ▸ empty_subset _⟩, Lp.coeFn_zero _ _ _, ?_⟩
    rw [gradient_fun_const']
    exact Lp.coeFn_zero _ _ _
  add_mem' := by
    rintro u v ⟨f, hf, hu, hdu⟩ ⟨g, hg, hv, hdv⟩
    refine ⟨f + g, ⟨hf.1.add hg.1, hf.2.1.add hg.2.1,
      (tsupport_add _ _).trans (union_subset hf.2.2 hg.2.2)⟩,
      (Lp.coeFn_add u.fst v.fst).trans (hu.add hv), ?_⟩
    apply (Lp.coeFn_add u.snd v.snd).trans
    filter_upwards [hdu, hdv] with x hx hy
    rw [Pi.add_apply, hx, hy]
    simp only [gradient, fderiv_add (hf.1.differentiable (by simp) x)
      (hg.1.differentiable (by simp) x), map_add]
  smul_mem' := by
    rintro c u ⟨f, hf, hu, hdu⟩
    have hs : tsupport (c • f) ⊆ tsupport f := by
      apply closure_mono
      intro x hx h0
      exact hx (by rw [Pi.smul_apply, show f x = 0 from h0, smul_zero])
    refine ⟨c • f, ⟨hf.1.const_smul c, hf.2.1.of_isClosed_subset (isClosed_tsupport _) hs,
      hs.trans hf.2.2⟩, (Lp.coeFn_smul c u.fst).trans (hu.const_smul c), ?_⟩
    apply (Lp.coeFn_smul c u.snd).trans
    filter_upwards [hdu] with x hx
    rw [Pi.smul_apply, hx, gradient, gradient, fderiv_const_smul_field]
    simp

/-- The whole-space graph closure of smooth compactly supported tests in `U`. -/
@[expose] public def zeroTrace (U : Set (E d)) : Submodule ℝ (Jet d) :=
  (testGraph U).topologicalClosure

private lemma grad_mem (hφ : IsTestFunctionOn U φ) : MemLp (gradient φ) 2 volume := by
  have hc : Continuous (gradient φ) := (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp
    (hφ.1.continuous_fderiv (by simp))
  apply hc.memLp_of_hasCompactSupport
  refine HasCompactSupport.intro hφ.2.1 fun x hx => ?_
  rw [gradient, fderiv_of_notMem_tsupport ℝ hx, map_zero]

/-- Every smooth test compactly supported in `U` gives an element of the closed graph. -/
public theorem test_mem (hφ : IsTestFunctionOn U φ) : ∃ u ∈ zeroTrace U,
    ⇑u.fst =ᵐ[volume] φ ∧ ⇑u.snd =ᵐ[volume] gradient φ := by
  have hf : MemLp φ 2 volume := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
  let u : Jet d := WithLp.toLp 2 (hf.toLp φ, (grad_mem hφ).toLp (gradient φ))
  exact ⟨u, (testGraph U).le_topologicalClosure ⟨φ, hφ, hf.coeFn_toLp,
    (grad_mem hφ).coeFn_toLp⟩, hf.coeFn_toLp, (grad_mem hφ).coeFn_toLp⟩

private lemma pairing (v : E d) {u : Jet d} (hu : u ∈ testGraph U)
    {ψ : E d → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    (∫ x, ⟪v, u.snd x⟫ * ψ x) = -∫ x, u.fst x * fderiv ℝ ψ x v := by
  obtain ⟨f, hf, he, hg⟩ := hu
  have hg' (f : E d → ℝ) (h : ContDiff ℝ 1 f) : Continuous fun x => fderiv ℝ f x v :=
    (h.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi : (∫ x, f x * fderiv ℝ ψ x v) = -∫ x, fderiv ℝ f x v * ψ x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (((hg' _ (hf.1.of_le (by simp))).mul hψ.continuous).integrable_of_hasCompactSupport
        hc.mul_left)
      ((hf.1.continuous.mul (hg' _ hψ)).integrable_of_hasCompactSupport hf.2.1.mul_right)
      ((hf.1.continuous.mul hψ.continuous).integrable_of_hasCompactSupport hf.2.1.mul_right)
      (fun x _ => hf.1.differentiable (by simp) x) (fun x _ => hψ.differentiable (by simp) x)
  have eq : (∫ x, ⟪v, u.snd x⟫ * ψ x) = ∫ x, fderiv ℝ f x v * ψ x := by
    apply integral_congr_ae
    filter_upwards [hg] with x hx
    rw [hx, real_inner_comm, inner_gradient_left]
  rw [eq, ← neg_neg (∫ x, fderiv ℝ f x v * ψ x), ← hi]
  congr 1
  exact integral_congr_ae (he.symm.mul (EventuallyEq.rfl))

/-- A zero-trace jet satisfies integration by parts against every compactly supported `C¹`
test on the ambient space. -/
public theorem weak_c1 {u : Jet d} (hu : u ∈ zeroTrace U) (ψ : E d → ℝ)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (v : E d) :
    (∫ x, ⟪v, u.snd x⟫ * ψ x) = -∫ x, u.fst x * fderiv ℝ ψ x v := by
  let P := (innerSL ℝ v).compLpL 2 (volume : Measure (E d))
  have hm : MemLp ψ 2 volume := hψ.continuous.memLp_of_hasCompactSupport hc
  have hd : MemLp (fun x => fderiv ℝ ψ x v) 2 volume :=
    ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  have eq (w : Jet d) : ⟪P w.snd, hm.toLp ψ⟫ = ∫ x, ⟪v, w.snd x⟫ * ψ x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(innerSL ℝ v).coeFn_compLpL w.snd, hm.coeFn_toLp] with x hx hy
    rw [Real.inner_apply, hy]; exact congrArg (· * ψ x) hx
  have eq' (w : Jet d) : ⟪w.fst, hd.toLp _⟫ = ∫ x, w.fst x * fderiv ℝ ψ x v := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hd.coeFn_toLp] with x hx
    rw [Real.inner_apply, hx]
  rw [← eq, ← eq']
  apply closure_minimal (s := (testGraph U : Set (Jet d)))
    (t := {w | ⟪P w.snd, hm.toLp ψ⟫ = -⟪w.fst, hd.toLp _⟫}) _ _ hu
  · intro w hw
    exact (eq w).trans ((pairing v hw hψ hc).trans (congrArg Neg.neg (eq' w).symm))
  · exact isClosed_eq ((P.continuous.comp (WithLp.continuous_snd _ _ _)).inner (𝕜 := ℝ)
      continuous_const) (((WithLp.continuous_fst _ _ _).inner (𝕜 := ℝ) continuous_const).neg)

/-- A zero-trace jet has second component equal to the weak gradient of the first on the
whole space, by `weak_c1` applied to smooth compactly supported tests. -/
public theorem weak_gradient {u : Jet d} (hu : u ∈ zeroTrace U) (ψ : E d → ℝ)
    (hψ : IsTestFunctionOn univ ψ) (v : E d) :
    (∫ x, ⟪v, u.snd x⟫ * ψ x) = -∫ x, u.fst x * fderiv ℝ ψ x v :=
  weak_c1 hu ψ (hψ.1.of_le (by simp)) hψ.2.1 v

/-- Both components of a graph element vanish almost everywhere outside `U`. -/
public theorem zero_outside {u : Jet d} (hu : u ∈ zeroTrace U) :
    ∀ᵐ x, x ∉ U → u.fst x = 0 ∧ u.snd x = 0 := by
  obtain ⟨w, hw, h⟩ := mem_closure_iff_seq_limit.mp
    (show u ∈ closure (testGraph U : Set (Jet d)) from hu)
  have hc (i : ℕ) : ∀ᵐ x, x ∉ U → (w i).fst x = 0 ∧ (w i).snd x = 0 := by
    obtain ⟨f, hf, he, hg⟩ := hw i
    filter_upwards [he, hg] with x hx hy hxu
    have hs : x ∉ tsupport f := fun h => hxu (hf.2.2 h)
    rw [hx, hy, image_eq_zero_of_notMem_tsupport hs, gradient, fderiv_of_notMem_tsupport ℝ hs,
      map_zero]
    exact ⟨rfl, rfl⟩
  obtain ⟨p, _, hp⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((WithLp.continuous_fst 2 _ _).tendsto u).comp h)).exists_seq_tendsto_ae
  obtain ⟨q, _, hq⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((WithLp.continuous_snd 2 _ _).tendsto u).comp h)).exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.mpr hc, hp, hq] with x hx h1 h2 hxu
  exact ⟨tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun i => (hx (p i) hxu).1.symm),
    tendsto_nhds_unique h2 (tendsto_const_nhds.congr fun i => (hx (q i) hxu).2.symm)⟩

private lemma test_poincare (v : E d) (hv : ‖v‖ = 1) (hr : 0 < r)
    (hU : U ⊆ closedBall 0 r) {u : Jet d} (hu : u ∈ testGraph U) :
    ‖u.fst‖ ≤ 2 * r * ‖u.snd‖ := by
  obtain ⟨f, hf, he, hg⟩ := (show ∃ f, IsTestFunctionOn U f ∧ ⇑u.fst =ᵐ[volume] f ∧
    ⇑u.snd =ᵐ[volume] gradient f from hu)
  let ψ := fun x => f x * ⟪v, x⟫
  have hψ : IsTestFunctionOn univ ψ :=
    ⟨hf.1.mul (innerSL ℝ v).contDiff, hf.2.1.mul_right, subset_univ _⟩
  have hd (x : E d) : fderiv ℝ ψ x v = f x + ⟪v, x⟫ * fderiv ℝ f x v := by
    have e := ((hf.1.differentiable (by simp) x).hasFDerivAt.mul (innerSL ℝ v).hasFDerivAt)
    change fderiv ℝ (f * (innerSL ℝ v : E d → ℝ)) x v = _
    rw [e.fderiv]
    simp [hv]
  have hm : MemLp ψ 2 volume := hψ.1.continuous.memLp_of_hasCompactSupport hψ.2.1
  have hm' : MemLp (fun x => fderiv ℝ ψ x v) 2 volume :=
    ((hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hψ.2.1.fderiv_apply ℝ v)
  have h1 : Integrable (fun x => ⟪v, u.snd x⟫ * ψ x) :=
    ((innerSL ℝ v).comp_memLp u.snd).integrable_mul hm
  have h2 : Integrable (fun x => u.fst x * fderiv ℝ ψ x v) :=
    (Lp.memLp u.fst).integrable_mul hm'
  have h12 : Integrable (fun x => ⟪v, u.snd x⟫ * ψ x + u.fst x * fderiv ℝ ψ x v) := h1.add h2
  have h3 := L2.integrable_inner (𝕜 := ℝ) u.snd u.snd
  have h4 := L2.integrable_inner (𝕜 := ℝ) u.fst u.fst
  have aux : (∫ x, ⟪u.fst x, u.fst x⟫) ≤
      ∫ x, (2 * r) ^ 2 * ⟪u.snd x, u.snd x⟫ +
        2 * (⟪v, u.snd x⟫ * ψ x + u.fst x * fderiv ℝ ψ x v) := by
    apply integral_mono_ae h4 ((h3.const_mul _).add (h12.const_mul _))
    filter_upwards [he, hg] with x hx hy
    simp only [Pi.add_apply]
    rw [hx, hy, hd, Real.inner_apply, real_inner_self_eq_norm_sq, real_inner_comm,
      inner_gradient_left]
    unfold ψ
    by_cases hx' : x ∈ tsupport f
    · have hnorm := mem_closedBall_zero_iff.mp (hU (hf.2.2 hx'))
      have hD : |fderiv ℝ f x v| ≤ ‖gradient f x‖ := by
        rw [← inner_gradient_left]
        simpa only [hv, mul_one] using abs_real_inner_le_norm (gradient f x) v
      have hxv : |⟪v, x⟫| ≤ r := by
        simpa only [hv, one_mul] using (abs_real_inner_le_norm v x).trans
          (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))
      have hp := mul_le_mul hD hxv (abs_nonneg _) (norm_nonneg _)
      rw [← abs_mul] at hp
      have hb := pow_le_pow_left₀ (abs_nonneg _) hp 2
      rw [sq_abs] at hb
      nlinarith [sq_nonneg (f x + 2 * (fderiv ℝ f x v * ⟪v, x⟫))]
    · rw [image_eq_zero_of_notMem_tsupport hx']
      simp [mul_nonneg, sq_nonneg]
  rw [integral_add (h3.const_mul _) (h12.const_mul _), integral_const_mul,
    integral_const_mul, integral_add h1 h2, pairing v hu (hψ.1.of_le (by simp))
      hψ.2.1, neg_add_cancel, mul_zero,
    add_zero, ← L2.inner_def, ← L2.inner_def, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, ← mul_pow] at aux
  exact le_of_sq_le_sq aux (by positivity)

/-- For a zero-trace jet on `U` contained in the closed radius `r > 0` ball in positive
dimension, the `L²` norm of its value is at most `2 r` times that of its gradient. -/
public theorem poincare (hd : 0 < d) (hr : 0 < r) (hU : U ⊆ closedBall 0 r)
    {u : Jet d} (hu : u ∈ zeroTrace U) : ‖u.fst‖ ≤ 2 * r * ‖u.snd‖ := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let i : Fin d := ⟨0, hd⟩
  exact closure_minimal (s := (testGraph U : Set (Jet d)))
    (t := {w | ‖w.fst‖ ≤ 2 * r * ‖w.snd‖})
    (fun _ hw => test_poincare (b i) (b.orthonormal.norm_eq_one i) hr hU hw)
    (isClosed_le (WithLp.continuous_fst 2 _ _).norm
      (continuous_const.mul (WithLp.continuous_snd 2 _ _).norm)) hu

variable {A : E d → E d →L[ℝ] E d}

private def fluxMap (hA : MemLp A ∞ volume) :
    Lp (E d) 2 (volume : Measure (E d)) →L[ℝ] Lp (E d) 2 (volume : Measure (E d)) :=
  (ContinuousLinearMap.apply ℝ (E d)).flip.holderL volume ∞ 2 2 (hA.toLp A)

private lemma fluxMap_eq (hA : MemLp A ∞ volume) (u : Jet d) :
    ⇑(fluxMap hA u.snd) =ᵐ[volume] (fun x => A x (u.snd x)) := by
  have he := (ContinuousLinearMap.apply ℝ (E d)).flip.coeFn_holder (r := 2) (hA.toLp A) u.snd
  apply he.trans
  filter_upwards [hA.coeFn_toLp] with x hx
  rw [hx]; rfl

private def form (U : Set (E d)) (hA : MemLp A ∞ volume) (c : ℝ) :
    zeroTrace U →L[ℝ] zeroTrace U →L[ℝ] ℝ :=
  let V := (WithLp.fstL 2 ℝ _ _).comp (zeroTrace U).subtypeL
  let D := (WithLp.sndL 2 ℝ _ _).comp (zeroTrace U).subtypeL
  c • (innerSL ℝ).bilinearComp V V + (innerSL ℝ).bilinearComp ((fluxMap hA).comp D) D

private lemma form_lower (hA : MemLp A ∞ volume)
    (hell : ∀ᵐ x, ∀ v, a * ‖v‖ ^ 2 ≤ ⟪A x v, v⟫) (c : ℝ) (u : zeroTrace U) :
    c * ‖u.val.fst‖ ^ 2 + a * ‖u.val.snd‖ ^ 2 ≤ form U hA c u u := by
  change _ ≤ c * ⟪u.val.fst, u.val.fst⟫ + ⟪fluxMap hA u.val.snd, u.val.snd⟫
  rw [real_inner_self_eq_norm_sq]
  apply add_le_add_right
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, ← integral_const_mul]
  apply integral_mono_ae ((L2.integrable_inner _ _).const_mul _) (L2.integrable_inner _ _)
  filter_upwards [hell, fluxMap_eq hA u.val] with x hx he
  rw [he, real_inner_self_eq_norm_sq]
  exact hx _

private lemma form_coercive (hA : MemLp A ∞ volume) (ha : 0 < a)
    (hell : ∀ᵐ x, ∀ v, a * ‖v‖ ^ 2 ≤ ⟪A x v, v⟫) (hc : 0 ≤ c)
    (hbound : 0 < c ∨ (0 < d ∧ ∃ r > 0, U ⊆ closedBall 0 r)) : IsCoercive (form U hA c) := by
  rcases hbound with h | ⟨hd, r, hr, hU⟩
  · refine ⟨min c a, lt_min h ha, fun u => ?_⟩
    apply le_trans _ (form_lower hA hell c u)
    rw [mul_assoc, ← sq, ← Submodule.norm_coe, WithLp.prod_norm_sq_eq_of_L2, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  · refine ⟨a / ((2 * r) ^ 2 + 1), by positivity, fun u => ?_⟩
    apply le_trans _ (form_lower hA hell c u)
    rw [mul_assoc, ← sq, ← Submodule.norm_coe, WithLp.prod_norm_sq_eq_of_L2]
    have hp := pow_le_pow_left₀ (norm_nonneg _) (poincare hd hr hU u.property) 2
    rw [mul_pow] at hp
    apply le_add_of_nonneg_of_le (mul_nonneg hc (sq_nonneg _))
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hp ha.le]

/-- The weak equation against every zero-trace pair, with scalar and gradient loads `f`. -/
@[expose] public def Solves (U : Set (E d)) (A : E d → E d →L[ℝ] E d) (c : ℝ)
    (f u : Jet d) : Prop := u ∈ zeroTrace U ∧ ∀ v ∈ zeroTrace U,
      c * ⟪u.fst, v.fst⟫ + (∫ x, ⟪A x (u.snd x), v.snd x⟫) = ⟪f, v⟫

private lemma form_eq (hA : MemLp A ∞ volume) (c : ℝ) (u v : zeroTrace U) :
    form U hA c u v = c * ⟪u.val.fst, v.val.fst⟫ +
      (∫ x, ⟪A x (u.val.snd x), v.val.snd x⟫) := by
  change c * ⟪u.val.fst, v.val.fst⟫ + ⟪fluxMap hA u.val.snd, v.val.snd⟫ = _
  rw [L2.inner_def (fluxMap hA u.val.snd)]
  congr 1
  apply integral_congr_ae
  filter_upwards [fluxMap_eq hA u.val] with x hx
  rw [hx]

set_option maxHeartbeats 800000 in
-- The adjoint compares inner products on a subspace and the ambient product of L² spaces.
/-- An essentially bounded matrix, uniformly elliptic almost everywhere, and a positive mass
term give a continuous linear solution map for the `L²` pair of loads. -/
public theorem solution_map (U : Set (E d)) (hA : MemLp A ∞ volume) (ha : 0 < a)
    (hell : ∀ᵐ x, ∀ v, a * ‖v‖ ^ 2 ≤ ⟪A x v, v⟫) (hc : 0 < c) :
    ∃ T : Jet d →L[ℝ] Jet d, ∀ f, Solves U A c f (T f) := by
  have : CompleteSpace (zeroTrace U) := (testGraph U).isClosed_topologicalClosure.completeSpace_coe
  have hB := form_coercive (U := U) hA ha hell hc.le (Or.inl hc)
  let R := (zeroTrace U).subtypeL
  let P : Jet d →L[ℝ] zeroTrace U := ContinuousLinearMap.adjoint R
  let L := hB.continuousLinearEquivOfBilin
  let S := L.symm.toContinuousLinearMap.comp P
  refine ⟨R.comp S, fun f => ⟨(S f).property, fun v hv => ?_⟩⟩
  have h := IsCoercive.continuousLinearEquivOfBilin_apply hB (S f) ⟨v, hv⟩
  have he : L (S f) = P f := L.apply_symm_apply (P f)
  change ⟪L (S f), (⟨v, hv⟩ : zeroTrace U)⟫ = _ at h
  rw [he, form_eq] at h
  exact h.symm.trans (ContinuousLinearMap.adjoint_inner_left R ⟨v, hv⟩ f)

/-- An essentially bounded matrix field, uniformly elliptic almost everywhere, gives a unique
variational solution for each `L²` pair of loads with a nonnegative mass term. At zero mass
assume positive dimension and containment in a ball centered at zero. -/
public theorem existsUnique_solution (hA : MemLp A ∞ volume) (ha : 0 < a)
    (hell : ∀ᵐ x, ∀ v, a * ‖v‖ ^ 2 ≤ ⟪A x v, v⟫) (hc : 0 ≤ c)
    (hbound : 0 < c ∨ (0 < d ∧ ∃ r > 0, U ⊆ closedBall 0 r)) (f : Jet d) :
    ∃! u, Solves U A c f u := by
  have : CompleteSpace (zeroTrace U) := (testGraph U).isClosed_topologicalClosure.completeSpace_coe
  have hB := form_coercive hA ha hell hc hbound
  let F := (innerSL ℝ f).comp (zeroTrace U).subtypeL
  refine ⟨(variationalSolution hB F).val, ⟨(variationalSolution hB F).property, ?_⟩, ?_⟩
  · intro v hv
    have he := variationalSolution_spec hB F ⟨v, hv⟩
    rw [form_eq] at he
    exact he
  · rintro u ⟨hu, h⟩
    have he : (⟨u, hu⟩ : zeroTrace U) = variationalSolution hB F := by
      apply variationalSolution_eq_of_forall
      intro v
      rw [form_eq]
      exact h _ v.property
    exact congrArg Subtype.val he

variable {f u : Jet d}

private lemma ramp_exists {M : ℝ} (hM : 0 ≤ M) :
    ∃ (g : ℝ → ℝ) (K : NNReal), ContDiff ℝ ∞ g ∧ LipschitzWith K g ∧ Monotone g ∧
      g 0 = 0 ∧ (∀ x ≤ M, g x = 0) ∧ ∀ x > M, 0 < g x := by
  let g := fun x => Real.smoothTransition (x - M)
  have hs : ContDiff ℝ ∞ g := Real.smoothTransition.contDiff.comp
    (contDiff_id.sub contDiff_const)
  have h0 (x : ℝ) (h : x ≤ M) : g x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have hc : HasCompactSupport (deriv g) := by
    apply HasCompactSupport.intro (isCompact_Icc (a := M) (b := M + 1))
    intro x hx
    rcases not_and_or.mp hx with h | h
    · have he : g =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [gt_mem_nhds (not_le.mp h)] with y hy using h0 y hy.le
      rw [he.deriv_eq, deriv_const]
    · have he : g =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [lt_mem_nhds (not_le.mp h)] with y hy
        exact Real.smoothTransition.one_of_one_le (by linarith)
      rw [he.deriv_eq, deriv_const]
  obtain ⟨B, hb⟩ := hc.exists_bound_of_continuous (hs.continuous_deriv (by simp))
  refine ⟨g, ⟨B, (norm_nonneg _).trans (hb 0)⟩, hs,
    lipschitzWith_of_nnNorm_deriv_le (hs.differentiable (by simp)) (fun x => hb x),
    fun x y h => Real.smoothTransition.monotone (sub_le_sub h (le_refl M)),
    h0 0 hM, h0, fun x hx => Real.smoothTransition.pos_of_pos (sub_pos.mpr hx)⟩

private lemma ramp_test {g : ℝ → ℝ} (hs : ContDiff ℝ ∞ g) (h0 : g 0 = 0)
    {w : Jet d} (hw : w ∈ testGraph U) :
    ∃ z ∈ zeroTrace U, ⇑z.fst =ᵐ[volume] (g ∘ w.fst) ∧
      ⇑z.snd =ᵐ[volume] (fun x => deriv g (w.fst x) • w.snd x) := by
  obtain ⟨φ, hφ, hv, hd⟩ := hw
  have ht : IsTestFunctionOn U (g ∘ φ) := by
    refine ⟨hs.comp hφ.1, hφ.2.1.comp_left h0, (closure_mono ?_).trans hφ.2.2⟩
    intro x hx h
    exact hx (by rw [Function.comp_apply, show φ x = 0 from h, h0])
  obtain ⟨z, hz, h1, h2⟩ := test_mem ht
  refine ⟨z, hz, h1.trans (hv.symm.fun_comp g), h2.trans ?_⟩
  filter_upwards [hv, hd] with x he he'
  have h := ((hs.differentiable (by simp) (φ x)).hasDerivAt.comp_hasFDerivAt x
    (hφ.1.differentiable (by simp) x).hasFDerivAt).fderiv
  rw [he, he', gradient, h, gradient]
  simp

private lemma from_solution (hA : MemLp A ∞ volume) (hu : Solves U A c f u)
    (hf : f.snd = 0) {z : Jet d} (hz : z ∈ zeroTrace U) :
    ⟪c • u.fst - f.fst, z.fst⟫ = -⟪fluxMap hA u.snd, z.snd⟫ := by
  have h : c * ⟪u.fst, z.fst⟫ + ⟪fluxMap hA u.snd, z.snd⟫ = ⟪f, z⟫ :=
    (form_eq hA c ⟨u, hu.1⟩ ⟨z, hz⟩).trans (hu.2 z hz)
  have he : ⟪f, z⟫ = ⟪f.fst, z.fst⟫ + ⟪f.snd, z.snd⟫ := WithLp.prod_inner_apply f z
  rw [he, hf, inner_zero_left, add_zero] at h
  rw [inner_sub_left, real_inner_smul_left]
  linarith

private lemma ramp_bound (hA : MemLp A ∞ volume)
    (hell : ∀ᵐ x, ∀ v, 0 ≤ ⟪A x v, v⟫) (hu : Solves U A c f u) (hf : f.snd = 0)
    {g : ℝ → ℝ} {K : NNReal} (hs : ContDiff ℝ ∞ g) (hl : LipschitzWith K g)
    (hm : Monotone g) (h0 : g 0 = 0) : ⟪c • u.fst - f.fst, hl.compLp h0 u.fst⟫ ≤ 0 := by
  let F := c • u.fst - f.fst
  let S := {w : Jet d | ⟪F, hl.compLp h0 w.fst⟫ ≤
    ‖fluxMap hA w.snd - fluxMap hA u.snd‖ * (K * ‖w.snd‖)}
  have hcl : IsClosed S := by
    apply isClosed_le
    · exact continuous_const.inner ((hl.continuous_compLp h0).comp (WithLp.continuous_fst _ _ _))
    · exact (((fluxMap hA).continuous.comp (WithLp.continuous_snd _ _ _)).sub
        continuous_const).norm.mul (continuous_const.mul (WithLp.continuous_snd _ _ _).norm)
  have hsub : (testGraph U : Set (Jet d)) ⊆ S := by
    intro w hw
    obtain ⟨z, hz, hv, hd⟩ := ramp_test hs h0 hw
    have hnorm : ‖z.snd‖ ≤ K * ‖w.snd‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [hd] with x hx
      rw [hx, norm_smul]
      exact mul_le_mul_of_nonneg_right (norm_deriv_le_of_lipschitz hl) (norm_nonneg _)
    have hp : 0 ≤ ⟪fluxMap hA w.snd, z.snd⟫ := by
      rw [L2.inner_def]
      apply integral_nonneg_of_ae
      filter_upwards [hd, fluxMap_eq hA w, hell] with x hx he ha
      change 0 ≤ ⟪_, _⟫
      rw [hx, he, real_inner_smul_right]
      exact mul_nonneg hm.deriv_nonneg (ha _)
    change ⟪F, hl.compLp h0 w.fst⟫ ≤ _
    rw [show hl.compLp h0 w.fst = z.fst from Lp.ext ((hl.coeFn_compLp h0 w.fst).trans hv.symm)]
    calc
      _ = -⟪fluxMap hA u.snd, z.snd⟫ := from_solution hA hu hf hz
      _ ≤ ⟪fluxMap hA w.snd - fluxMap hA u.snd, z.snd⟫ := by rw [inner_sub_left]; linarith
      _ ≤ _ := (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)))
  have hp := closure_minimal hsub hcl (show u ∈ closure (testGraph U : Set (Jet d)) from hu.1)
  simpa [S, F] using hp

private lemma upper_bound (hA : MemLp A ∞ volume)
    (hell : ∀ᵐ x, ∀ v, 0 ≤ ⟪A x v, v⟫) (hc : 0 < c) (hu : Solves U A c f u)
    (hf : f.snd = 0) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ᵐ x, f.fst x ≤ c * M) :
    ∀ᵐ x, u.fst x ≤ M := by
  obtain ⟨g, K, hs, hl, hm, h0, hz, hp⟩ := ramp_exists hM
  have hi := ramp_bound hA hell hu hf hs hl hm h0
  let F := c • u.fst - f.fst
  let T := hl.compLp h0 u.fst
  have he : ∀ᵐ x, ⟪F x, T x⟫ = (c * u.fst x - f.fst x) * g (u.fst x) := by
    filter_upwards [Lp.coeFn_sub (c • u.fst) f.fst, Lp.coeFn_smul c u.fst,
      hl.coeFn_compLp h0 u.fst] with x hx hy hT
    simp only [Real.inner_apply, F, T, hx, Pi.sub_apply, hy, Pi.smul_apply, smul_eq_mul,
      hT, Function.comp_apply]
  have hpos (x : E d) (hx : f.fst x ≤ c * M) (h : M < u.fst x) :
      0 < (c * u.fst x - f.fst x) * g (u.fst x) :=
    mul_pos (sub_pos.mpr (hx.trans_lt (mul_lt_mul_of_pos_left h hc))) (hp _ h)
  have hn : 0 ≤ᵐ[volume] fun x => ⟪F x, T x⟫ := by
    filter_upwards [he, hb] with x hx hfx
    change 0 ≤ ⟪F x, T x⟫
    rw [hx]
    rcases le_or_gt (u.fst x) M with h | h
    · simp [hz _ h]
    exact (hpos _ hfx h).le
  rw [L2.inner_def] at hi
  have hz' := (integral_eq_zero_iff_of_nonneg_ae hn (L2.integrable_inner F T)).mp
    (le_antisymm hi (integral_nonneg_of_ae hn))
  filter_upwards [he, hb, hz'] with x hx hfx hzero
  exact le_of_not_gt fun h => (hpos x hfx h).ne' (hx.symm.trans hzero)

private lemma neg_solution (hu : Solves U A c f u) : Solves U A c (-f) (-u) := by
  refine ⟨(zeroTrace U).neg_mem hu.1, fun v hv => ?_⟩
  have he : (∫ x, ⟪A x ((-u).snd x), v.snd x⟫) = -∫ x, ⟪A x (u.snd x), v.snd x⟫ := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_neg u.snd] with x hx
    change ⟪A x ((-u.snd) x), v.snd x⟫ = _
    rw [hx, Pi.neg_apply, map_neg, inner_neg_left]
  rw [he, show (-u).fst = -u.fst from rfl, inner_neg_left, inner_neg_left, ← hu.2 v hv]
  ring

/-- The solution with positive mass term `c` and scalar load bounded in absolute value by
`c M`, with `M ≥ 0`, has absolute value at most `M` almost everywhere. The matrix field is
essentially bounded and its quadratic form is nonnegative almost everywhere. -/
public theorem Solves.ae_bound (hu : Solves U A c f u) (hA : MemLp A ∞ volume)
    (hell : ∀ᵐ x, ∀ v, 0 ≤ ⟪A x v, v⟫) (hc : 0 < c) (hf : f.snd = 0)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ᵐ x, |f.fst x| ≤ c * M) : ∀ᵐ x, |u.fst x| ≤ M := by
  have hp := upper_bound hA hell hc hu hf hM (hb.mono fun _ h => (abs_le.mp h).2)
  have hf' : (-f).snd = 0 := by change -f.snd = 0; rw [hf, neg_zero]
  have hm := upper_bound hA hell hc (neg_solution hu) hf' hM (by
    filter_upwards [hb, Lp.coeFn_neg f.fst] with x hx he
    change (-f.fst) x ≤ _
    rw [he, Pi.neg_apply]
    exact neg_le.mp (abs_le.mp hx).1)
  filter_upwards [hp, hm, Lp.coeFn_neg u.fst] with x hx hy he
  change (-u.fst) x ≤ _ at hy
  rw [he, Pi.neg_apply] at hy
  exact abs_le.mpr ⟨neg_le.mp hy, hx⟩

end MathlibExt.Analysis.PDE.DirichletRegularity.Dirichlet

namespace MathlibExt.Analysis.PDE.DirichletRegularity.Boundary

variable {d : ℕ} {p n v : E d} {ρ : E d → ℝ}

private lemma globalize {g : E d → ℝ} (hg : ContDiffAt ℝ 3 g 0) :
    ∃ h : E d → ℝ, ContDiff ℝ 3 h ∧ HasCompactSupport h ∧ h =ᶠ[𝓝 0] g := by
  obtain ⟨r, hr, hs⟩ := nhds_basis_closedBall.mem_iff.mp (hg.eventually (by norm_num))
  let b : ContDiffBump (0 : E d) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨fun x => b x * g x, contDiff_iff_contDiffAt.mpr ?_, b.hasCompactSupport.mul_right, ?_⟩
  · intro x
    by_cases hx : x ∈ tsupport b
    · rw [b.tsupport_eq] at hx
      have hd : ContDiffAt ℝ 3 g x := hs hx
      exact b.contDiffAt.mul hd
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      simp [hy]
  · filter_upwards [b.eventuallyEq_one] with x hx
    simp [hx]

private lemma height {F : E d × ℝ → ℝ} (hs : ContDiffAt ℝ 3 F (0, 0))
    (h0 : F (0, 0) = 0) (hv : fderiv ℝ F (0, 0) (0, 1) = 1) :
    ∃ g : E d → ℝ, ContDiff ℝ 3 g ∧ HasCompactSupport g ∧ g 0 = 0 ∧
      ∀ᶠ z : E d × ℝ in 𝓝 (0, 0), 0 < F z ↔ g z.1 < z.2 := by
  have hi : (fderiv ℝ F (0, 0) ∘L ContinuousLinearMap.inr ℝ (E d) ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℝ ℝ, ?_⟩
    apply ContinuousLinearMap.ext
    intro t
    change t = fderiv ℝ F (0, 0) (0, t)
    rw [show ((0, t) : E d × ℝ) = t • (0, 1) by simp, map_smul, hv, smul_eq_mul, mul_one]
  have hne : (3 : WithTop ℕ∞) ≠ 0 := by norm_num
  obtain ⟨g, hg, hc, he⟩ := globalize (hs.contDiffAt_implicitFunction hne hi)
  have hgz : g 0 = 0 := he.eq_of_nhds.trans (hs.implicitFunction_apply_self hne hi)
  have heq : ∀ᶠ z in 𝓝 (0 : E d), F (z, g z) = 0 := by
    filter_upwards [he, hs.eventually_apply_implicitFunction hne hi] with z hz hz'
    rw [hz, hz', h0]
  have hd : ∀ᶠ z in 𝓝 ((0, 0) : E d × ℝ), DifferentiableAt ℝ F z ∧
      0 < fderiv ℝ F z (0, 1) := by
    have hcont := (hs.continuousAt_fderiv hne).clm_apply (continuousAt_const (y := (0, 1)))
    filter_upwards [hs.eventually (by norm_num), hcont.eventually (lt_mem_nhds
      (show 0 < fderiv ℝ F (0, 0) (0, 1) by rw [hv]; exact one_pos))] with z hz hz'
    exact ⟨hz.differentiableAt hne, hz'⟩
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hd
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV
  have hsmall : ∀ᶠ z in 𝓝 (0 : E d), g z ∈ ball 0 r :=
    (hg.continuous.tendsto 0).eventually (by rw [hgz]; exact ball_mem_nhds _ hr)
  refine ⟨g, hg, hc, hgz, ?_⟩
  filter_upwards [continuousAt_fst.eventually heq, continuousAt_fst.eventually hsmall,
    continuousAt_fst.eventually hU, continuousAt_snd.eventually (ball_mem_nhds 0 hr)]
    with z hz hgz' hzU hzV
  have hd' (t : ℝ) (ht : t ∈ ball 0 r) :
      HasDerivAt (fun s => F (z.1, s)) (fderiv ℝ F (z.1, t) (0, 1)) t :=
    (hUV (show (z.1, t) ∈ U ×ˢ V from ⟨hzU, hrV ht⟩)).1.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t z.1).prodMk (hasDerivAt_id' t))
  have hmono : StrictMonoOn (fun s => F (z.1, s)) (ball 0 r) := by
    apply strictMonoOn_of_deriv_pos (convex_ball _ _)
      (fun t ht => (hd' t ht).continuousAt.continuousWithinAt)
    intro t ht
    rw [(hd' t (interior_subset ht)).deriv]
    exact (hUV (show (z.1, t) ∈ U ×ˢ V from ⟨hzU, hrV (interior_subset ht)⟩)).2
  exact hz ▸ hmono.lt_iff_lt hgz' hzV

private lemma implicit_boundary (hρ : ContDiffAt ℝ 3 ρ p) (h0 : ρ p = 0)
    (hv : fderiv ℝ ρ p v = -1) :
    ∃ g : E d → ℝ, ContDiff ℝ 3 g ∧ HasCompactSupport g ∧ g 0 = 0 ∧
      ∀ᶠ z : E d × ℝ in 𝓝 (0, 0), ρ (p + z.1 + z.2 • v) < 0 ↔ g z.1 < z.2 := by
  let W := fun z : E d × ℝ => p + z.1 + z.2 • v
  have hw : W (0, 0) = p := by simp [W]
  have he : ContDiffAt ℝ 3 ρ (W (0, 0)) := by rwa [hw]
  have hs : ContDiffAt ℝ 3 (fun z => -ρ (W z)) (0, 0) :=
    (he.comp _ (show ContDiffAt ℝ 3 W (0, 0) by unfold W; fun_prop)).neg
  have hd : fderiv ℝ (fun z => -ρ (W z)) (0, 0) (0, 1) = 1 := by
    have hW := ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((0, 0) : E d × ℝ))).const_add p).add
      (hasFDerivAt_snd.smul_const v)
    have e := ((he.differentiableAt (by norm_num)).hasFDerivAt.comp (0, 0) hW).neg
    have e' := congrArg (fun D : E d × ℝ →L[ℝ] ℝ => D (0, 1)) e.fderiv
    change fderiv ℝ (fun z => -ρ (W z)) (0, 0) (0, 1) = _ at e'
    rw [e']
    simp [hw, hv]
  obtain ⟨g, hg, hc, hgz, hf⟩ := height hs (by rw [hw, h0, neg_zero]) hd
  exact ⟨g, hg, hc, hgz, by simpa only [W, neg_pos] using hf⟩

private def horizontal (n v : E d) : E d →L[ℝ] E d :=
  ContinuousLinearMap.id ℝ _ - (innerSL ℝ n).smulRight v

private lemma horizontal_v (hn : ⟪n, v⟫ = 1) : horizontal n v v = 0 := by
  simp [horizontal, hn]

private lemma shear (hn : ⟪n, v⟫ = 1) (p : E d) {g : E d → ℝ} (hg : ContDiff ℝ 3 g) :
    ∃ e : E d ≃ₜ E d, (∀ y, e y = p + y + g (horizontal n v y) • v) ∧
      ContDiff ℝ 3 e ∧ ContDiff ℝ 3 e.symm ∧ MeasurePreserving e volume volume := by
  let P := horizontal n v
  let e : E d ≃ₜ E d :=
    { toFun := fun y => p + y + g (P y) • v
      invFun := fun x => x - p - g (P (x - p)) • v
      left_inv := by
        intro y
        dsimp only
        rw [show p + y + g (P y) • v - p = y + g (P y) • v by abel, map_add, map_smul,
          show P v = 0 from horizontal_v hn, smul_zero, add_zero, add_sub_cancel_right]
      right_inv := by
        intro x
        dsimp only
        rw [map_sub P (x - p) _, map_smul, show P v = 0 from horizontal_v hn,
          smul_zero, sub_zero]
        abel
      continuous_toFun := by have := hg.continuous; fun_prop
      continuous_invFun := by have := hg.continuous; fun_prop }
  have hs : ContDiff ℝ 3 e := by
    change ContDiff ℝ 3 (fun y => p + y + g (P y) • v)
    fun_prop
  have hi : ContDiff ℝ 3 e.symm := by
    change ContDiff ℝ 3 (fun x => x - p - g (P (x - p)) • v)
    fun_prop
  refine ⟨e, fun _ => rfl, hs, hi, e.continuous.measurable, ?_⟩
  have hdet (y : E d) : (fderiv ℝ e y).det = 1 := by
    let L := (fderiv ℝ g (P y)).comp P
    have hd := (hg.differentiable (by norm_num) (P y)).hasFDerivAt.comp y P.hasFDerivAt
    have he := ((hasFDerivAt_id (𝕜 := ℝ) y).const_add p).add (hd.smul_const v)
    have eq : (fderiv ℝ e y).toLinearMap = LinearMap.transvection L.toLinearMap v := by
      have hh : fderiv ℝ e y = ContinuousLinearMap.id ℝ _ + L.smulRight v := he.fderiv
      rw [hh]; rfl
    change (fderiv ℝ e y).toLinearMap.det = 1
    rw [eq, LinearMap.transvection.det]
    simp [L, show P v = 0 from horizontal_v hn]
  ext s hsm
  have hpre := e.continuous.measurable hsm
  have he := lintegral_abs_det_fderiv_eq_addHaar_image volume hpre
    (fun y _ => (hs.differentiable (by norm_num) y).hasFDerivAt.hasFDerivWithinAt)
    e.injective.injOn
  rw [Measure.map_apply e.continuous.measurable hsm]
  simpa only [hdet, abs_one, ENNReal.ofReal_one, lintegral_one, Measure.restrict_apply_univ,
    image_preimage_eq s e.surjective] using he

/-- A local defining function `ρ` of class `C³` at a zero `p` with nonzero gradient admits
a volume-preserving global `C³` change of variables with `C³` inverse. It sends zero to `p`
and sends the positive side of a plane to the negative side of `ρ` near zero. -/
public theorem flatten (hρ : ContDiffAt ℝ 3 ρ p) (h0 : ρ p = 0) (hne : gradient ρ p ≠ 0) :
    ∃ (n : E d) (e : E d ≃ₜ E d), n ≠ 0 ∧ e 0 = p ∧ ContDiff ℝ 3 e ∧
      ContDiff ℝ 3 e.symm ∧ MeasurePreserving e volume volume ∧
      ∀ᶠ y in 𝓝 0, ρ (e y) < 0 ↔ 0 < ⟪n, y⟫ := by
  let n := -gradient ρ p
  let v := (‖n‖ ^ 2)⁻¹ • n
  have hn : n ≠ 0 := neg_ne_zero.mpr hne
  have hnv : ⟪n, v⟫ = 1 := by
    unfold v
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
      inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))]
  have hv : fderiv ℝ ρ p v = -1 := by
    rw [← inner_gradient_left, show gradient ρ p = -n by simp [n], inner_neg_left, hnv]
  obtain ⟨g, hg, _, hg0, hiff⟩ := implicit_boundary hρ h0 hv
  obtain ⟨e, he, hs, hi, hm⟩ := shear hnv p hg
  refine ⟨n, e, hn, by simp [he, hg0], hs, hi, hm, ?_⟩
  let P := horizontal n v
  let Z := fun y => (P y, g (P y) + ⟪n, y⟫)
  have hz : Tendsto Z (𝓝 0) (𝓝 (0, 0)) := by
    have h : Continuous Z := P.continuous.prodMk ((hg.continuous.comp P.continuous).add
      (innerSL ℝ n).continuous)
    simpa [Z, hg0] using h.tendsto 0
  filter_upwards [hz.eventually hiff] with y hy
  have hey : e y = p + P y + (g (P y) + ⟪n, y⟫) • v := by
    rw [he, add_smul]
    change p + y + g (P y) • v = p + (y - ⟪n, y⟫ • v) + (g (P y) • v + ⟪n, y⟫ • v)
    abel
  rw [hey]
  exact hy.trans (lt_add_iff_pos_right (a := g (P y)))

end MathlibExt.Analysis.PDE.DirichletRegularity.Boundary

namespace MathlibExt.Analysis.PDE.DirichletRegularity.Dirichlet

open scoped Convolution Pointwise
open ContinuousLinearMap (lsmul)

variable {d : ℕ} {U K : Set (E d)} {u : Jet d}

/-- The scalar and vector components satisfy integration by parts against every smooth
compactly supported test on the whole space. -/
@[expose] public def WeakJet (u : Jet d) : Prop :=
  ∀ ψ, IsTestFunctionOn univ ψ → ∀ v : E d,
    (∫ x, ⟪v, u.snd x⟫ * ψ x) = -∫ x, u.fst x * fderiv ℝ ψ x v

section Smoothing

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {B : ℕ → ContDiffBump (0 : E d)}

private def regularize (b : ContDiffBump (0 : E d)) (f : E d → V) :=
  b.normed volume ⋆[lsmul ℝ ℝ] f

omit [CompleteSpace V] in
private lemma regularize_norm (b : ContDiffBump (0 : E d)) {f : E d → V}
    (hf : MemLp f 2 volume) : eLpNorm (regularize b f) 2 volume ≤ eLpNorm f 2 volume := by
  have hK : eLpNorm (b.normed volume) 1 volume = 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm b.continuous_normed.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm b.integrable_normed]
    simp only [Real.norm_of_nonneg (b.nonneg_normed _), ContDiffBump.integral_normed,
      ENNReal.ofReal_one]
  have hy := YoungConvolution.eLpNorm_convolution_le
    (b.continuous_normed (μ := volume)).aestronglyMeasurable hf.norm.aestronglyMeasurable
    (p := 1) (q := 2) (r := 2) le_rfl (by norm_num) (by norm_num) (by norm_num)
  norm_num only [ENNReal.ofReal_one, ENNReal.ofReal_ofNat, hK, one_mul,
    eLpNorm_norm f hf.aestronglyMeasurable] at hy
  have hcont : ContDiff ℝ ∞ (regularize b f) := b.hasCompactSupport_normed.contDiff_convolution_left
    _ b.contDiff_normed (hf.locallyIntegrable (by norm_num))
  refine (eLpNorm_mono hcont.continuous.aestronglyMeasurable ?_).trans hy
  intro x
  rw [regularize, convolution_lsmul, convolution_lsmul]
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_smul, Real.norm_of_nonneg (b.nonneg_normed _), smul_eq_mul]
  exact le_abs_self _

-- Fatou applied to the sum and the parallelogram identity give strong convergence.
-- This is the Hilbert-valued version of the argument in InteriorH2Regularity.
private lemma regularize_limit (hr : Tendsto (fun i => (B i).rOut) atTop (𝓝 0))
    (hb : ∀ i, (B i).rOut ≤ 2 * (B i).rIn) (f : Lp V 2 (volume : Measure (E d)))
    (w : ℕ → Lp V 2 (volume : Measure (E d))) (hw : ∀ i, ⇑(w i) =ᵐ[volume] regularize (B i) f) :
    Tendsto w atTop (𝓝 f) := by
  have hc (i : ℕ) : ‖w i‖ ≤ ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hw i)]
    exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top (regularize_norm _ (Lp.memLp f))
  have ht : ∀ᵐ x, Tendsto (fun i => (w i + f) x) atTop (𝓝 ((f + f) x)) := by
    have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hr
      (Eventually.of_forall hb) ((Lp.memLp f).locallyIntegrable (by norm_num))
    filter_upwards [h, ae_all_iff.mpr hw, ae_all_iff.mpr (fun i => Lp.coeFn_add (w i) f),
      Lp.coeFn_add f f] with x hx he ha hf
    rw [hf, Pi.add_apply]
    exact (hx.add tendsto_const_nhds).congr fun i => by rw [ha, Pi.add_apply, he]; rfl
  have hlim : Tendsto (fun i => eLpNorm (⇑(w i + f)) 2 volume) atTop
      (𝓝 (eLpNorm (⇑(f + f)) 2 volume)) := by
    refine tendsto_of_le_liminf_of_limsup_le
      (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun i => Lp.aestronglyMeasurable (w i + f)) _
        (Lp.aestronglyMeasurable (f + f)) ht) (limsup_le_of_le (by isBoundedDefault) ?_)
    filter_upwards with i
    rw [← ENNReal.toReal_le_toReal (Lp.memLp _).eLpNorm_ne_top (Lp.memLp _).eLpNorm_ne_top]
    change ‖w i + f‖ ≤ ‖f + f‖
    rw [← two_smul ℝ f, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), two_mul]
    exact (norm_add_le _ _).trans (add_le_add (hc i) le_rfl)
  have hplus : Tendsto (fun i => ‖w i + f‖) atTop (𝓝 (2 * ‖f‖)) := by
    have hnorm : ‖f + f‖ = 2 * ‖f‖ := by rw [← two_smul ℝ f, norm_smul]; norm_num
    rw [← hnorm]
    exact (ENNReal.tendsto_toReal (Lp.memLp (f + f)).eLpNorm_ne_top).comp hlim
  have hs : Tendsto (fun i => ‖w i - f‖ ^ 2) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => sq_nonneg _) (g := fun i => (2 * ‖f‖) ^ 2 - ‖w i + f‖ ^ 2)
    · intro i
      nlinarith [parallelogram_law_with_norm ℝ (w i) f,
        pow_le_pow_left₀ (norm_nonneg _) (hc i) 2]
    · have he := (tendsto_const_nhds (x := (2 * ‖f‖) ^ 2)).sub (hplus.pow 2)
      rw [sub_self] at he
      exact he
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hs

end Smoothing

private lemma regularize_gradient (hu : WeakJet u) (b : ContDiffBump (0 : E d)) :
    gradient (regularize b u.fst) = regularize b u.snd := by
  let k := b.normed volume
  have hk : ContDiff ℝ ∞ k := b.contDiff_normed
  have hc : HasCompactSupport k := b.hasCompactSupport_normed
  have hf := (Lp.memLp u.fst).locallyIntegrable (by norm_num)
  have hswap : regularize b u.fst = (⇑u.fst ⋆[lsmul ℝ ℝ] k) := by
    funext x
    rw [regularize, convolution_lsmul_swap, convolution_lsmul]
    simp only [k, smul_eq_mul, mul_comm (b.normed volume _) _]
  funext x
  apply ext_inner_left ℝ
  intro v
  have hψ : IsTestFunctionOn univ (fun y => k (x - y)) :=
    ⟨hk.comp (contDiff_const.sub contDiff_id), hc.comp_homeomorph (Homeomorph.subLeft x),
      subset_univ _⟩
  have hd (y : E d) : fderiv ℝ (fun z => k (x - z)) y v = -fderiv ℝ k (x - y) v := by
    have he := (hk.differentiable (by simp) (x - y)).hasFDerivAt.comp y
      ((hasFDerivAt_const (𝕜 := ℝ) x y).fun_sub (hasFDerivAt_id y))
    simpa using! congrArg (fun T : E d →L[ℝ] ℝ => T v) he.fderiv
  have he := hu _ hψ v
  simp only [hd, mul_neg, integral_neg, neg_neg] at he
  have hi : Integrable (fun y => k (x - y) • u.snd y) :=
    hc.convolutionExists_right (lsmul ℝ ℝ).flip
      ((Lp.memLp u.snd).locallyIntegrable (by norm_num)) hk.continuous x
  rw [real_inner_comm, inner_gradient_left, hswap,
    (hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hf (hk.of_le (by simp)) x).fderiv,
    convolution_precompR_apply _ hf (hc.fderiv ℝ) (hk.continuous_fderiv (by simp)),
    convolution_lsmul, regularize, convolution_lsmul_swap]
  change (∫ y, u.fst y * fderiv ℝ k (x - y) v) = ⟪v, ∫ y, k (x - y) • u.snd y⟫
  rw [← integral_inner hi, ← he]
  simp only [real_inner_smul_right, mul_comm (k _) _]

private lemma regularize_dist {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {f : E d → V} (hf : MemLp f 2 volume) (b : ContDiffBump (0 : E d))
    (x : E d) (v : V) {M : ℝ} (hM : 0 ≤ M)
    (he : ∀ᵐ y, y ∈ ball x b.rOut → dist (f y) v ≤ M) : dist (regularize b f x) v ≤ M := by
  classical
  let g := fun y => if y ∈ ball x b.rOut ∧ M < dist (f y) v then v else f y
  have hfg : f =ᵐ[volume] g := by
    filter_upwards [he] with y hy
    exact (ite_eq_right (fun h : y ∈ ball x b.rOut ∧ M < dist (f y) v => (hy h.1).not_gt h.2)).symm
  have h : regularize b f x = regularize b g x := by
    rw [regularize, regularize, convolution_lsmul_swap, convolution_lsmul_swap]
    apply integral_congr_ae
    filter_upwards [hfg] with y hy
    rw [hy]
  rw [h, regularize]
  refine dist_convolution_le hM b.support_normed_eq.subset b.nonneg_normed b.integral_normed
    (hf.aestronglyMeasurable.congr hfg) ?_
  intro y hy
  unfold g
  split
  · simpa using hM
  · rename_i hneg
    exact le_of_not_gt fun h => hneg ⟨hy, h⟩

/-- A whole-space weak jet admits smooth scalar approximants converging to its first component
almost everywhere. At each point the gradient of an approximant lies in every closed ball
containing the second component almost everywhere within the corresponding smoothing radius.
The radii are positive and tend to zero. -/
public theorem WeakJet.smooth_values (hu : WeakJet u) :
    ∃ (r : ℕ → ℝ) (f : ℕ → E d → ℝ), (∀ i, 0 < r i) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ i, ContDiff ℝ ∞ (f i)) ∧ (∀ᵐ x, Tendsto (fun i => f i x) atTop (𝓝 (u.fst x))) ∧
      ∀ i x v (M : ℝ), 0 ≤ M → (∀ᵐ y, y ∈ ball x (r i) → dist (u.snd y) v ≤ M) →
        dist (gradient (f i) x) v ≤ M := by
  obtain ⟨r, _, hr, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let b (i : ℕ) : ContDiffBump (0 : E d) := ⟨r i / 2, r i, half_pos (hr i), half_lt_self (hr i)⟩
  refine ⟨r, fun i => regularize (b i) u.fst, hr, ht, ?_, ?_, ?_⟩
  · exact fun i => (b i).hasCompactSupport_normed.contDiff_convolution_left _
      (b i).contDiff_normed ((Lp.memLp _).locallyIntegrable (by norm_num))
  · exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (φ := b) (K := 2) ht (Eventually.of_forall fun i => by
        change r i ≤ 2 * (r i / 2); linarith) ((Lp.memLp _).locallyIntegrable (by norm_num))
  · intro i x v M hM h
    rw [regularize_gradient hu]
    exact regularize_dist (Lp.memLp _) _ x v hM h

private lemma regularize_test (hK : IsCompact K) (hz : ∀ᵐ x, x ∉ K → u.fst x = 0)
    {δ : ℝ} (hs : cthickening δ K ⊆ U) {b : ContDiffBump (0 : E d)} (hb : b.rOut ≤ δ) :
    IsTestFunctionOn U (regularize b u.fst) := by
  have he : tsupport (regularize b u.fst) ⊆ cthickening δ K := by
    refine closure_minimal (Function.support_subset_iff'.mpr fun x hx => ?_) isClosed_cthickening
    rw [regularize, convolution_lsmul_swap]
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with y hy
    by_cases h : y ∈ K
    · have hk : b.normed volume (x - y) = 0 := by
        by_contra hn
        have hmem : x - y ∈ Function.support (b.normed volume) := hn
        rw [b.support_normed_eq, mem_ball_zero_iff, ← dist_eq_norm] at hmem
        exact hx (mem_cthickening_of_dist_le _ _ _ _ h (hmem.le.trans hb))
      rw [hk, zero_smul]; rfl
    · rw [hy h, smul_zero]; rfl
  exact ⟨b.hasCompactSupport_normed.contDiff_convolution_left _ b.contDiff_normed
    ((Lp.memLp u.fst).locallyIntegrable (by norm_num)),
    hK.cthickening.of_isClosed_subset (isClosed_tsupport _) he, he.trans hs⟩

/-- A whole-space weak jet whose value is zero almost everywhere outside a compact subset
of an open set `U` belongs to its zero-trace graph. -/
public theorem WeakJet.compact (hu : WeakJet u) (ho : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hz : ∀ᵐ x, x ∉ K → u.fst x = 0) : u ∈ zeroTrace U := by
  obtain ⟨δ, hδ, hs⟩ := hK.exists_cthickening_subset_open ho hKU
  obtain ⟨s, _, hpos, ht⟩ := exists_seq_strictAnti_tendsto' hδ
  let B (i : ℕ) : ContDiffBump (0 : E d) :=
    ⟨s i / 2, s i, half_pos (hpos i).1, half_lt_self (hpos i).1⟩
  have hsize (i : ℕ) : (B i).rOut ≤ 2 * (B i).rIn := by
    change s i ≤ 2 * (s i / 2); linarith
  choose w hw hv hg using fun i => test_mem (regularize_test hK hz hs
    (b := B i) (hpos i).2.le)
  have h1 := regularize_limit (B := B) ht hsize u.fst (fun i => (w i).fst) hv
  have h2 := regularize_limit (B := B) ht hsize u.snd (fun i => (w i).snd)
    (fun i => (hg i).trans (EventuallyEq.of_eq (regularize_gradient hu _)))
  have hwlim : Tendsto w atTop (𝓝 u) :=
    ((WithLp.prod_continuous_toLp 2 _ _).tendsto (u.fst, u.snd)).comp (h1.prodMk_nhds h2)
  exact (testGraph U).isClosed_topologicalClosure.mem_of_tendsto hwlim (Eventually.of_forall hw)

private def shift (u : Jet d) (z : E d) : Jet d :=
  WithLp.toLp 2 (Lp.compMeasurePreserving _ (measurePreserving_sub_right volume z) u.fst,
    Lp.compMeasurePreserving _ (measurePreserving_sub_right volume z) u.snd)

private lemma shift_continuous (u : Jet d) : Continuous (shift u) := by
  let T : E d → C(E d, E d) := fun z => ⟨(· - z), by fun_prop⟩
  have hT : Continuous T := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous fun p : E d × E d => p.2 - p.1
    fun_prop
  have hm (z : E d) : MeasurePreserving (T z) volume volume :=
    measurePreserving_sub_right volume z
  exact (WithLp.prod_continuous_toLp 2 _ _).comp
    (((continuous_const (y := u.fst)).compMeasurePreservingLp hT hm (by norm_num)).prodMk
      ((continuous_const (y := u.snd)).compMeasurePreservingLp hT hm (by norm_num)))

private lemma shift_weak (hu : WeakJet u) (z : E d) : WeakJet (shift u z) := by
  intro ψ hψ v
  let T (x : E d) := x + z
  have hφ : IsTestFunctionOn univ (ψ ∘ T) :=
    ⟨hψ.1.comp (contDiff_id.add contDiff_const), hψ.2.1.comp_homeomorph
      (Homeomorph.addRight z), subset_univ _⟩
  have he (x : E d) : fderiv ℝ (ψ ∘ T) x v = fderiv ℝ ψ (x + z) v := by
    have hd := (hψ.1.differentiable (by simp) (x + z)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).add_const z)
    exact congrArg (fun L : E d →L[ℝ] ℝ => L v) hd.fderiv
  have h := hu _ hφ v
  simp only [he, Function.comp_apply, T] at h
  rw [← integral_add_right_eq_self (fun x => ⟪v, (shift u z).snd x⟫ * ψ x) z,
    ← integral_add_right_eq_self (fun x => (shift u z).fst x * fderiv ℝ ψ x v) z]
  have h1 : ⇑(shift u z).fst =ᵐ[volume] (fun x => u.fst (x - z)) :=
    Lp.coeFn_compMeasurePreserving _ _
  have h2 : ⇑(shift u z).snd =ᵐ[volume] (fun x => u.snd (x - z)) :=
    Lp.coeFn_compMeasurePreserving _ _
  have hm := measurePreserving_add_right (volume : Measure (E d)) z
  refine Eq.trans (integral_congr_ae ?_) (h.trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [hm.quasiMeasurePreserving.ae h2] with x hx
    rw [hx, add_sub_cancel_right]
  · filter_upwards [hm.quasiMeasurePreserving.ae h1] with x hx
    rw [hx, add_sub_cancel_right]

/-- A weak jet supported in `K` belongs to the zero-trace graph of the open set `U` if
`K` is compact and translating it by all sufficiently small positive multiples of `v`
puts it inside `U`. This permits contact with a flat boundary. -/
public theorem WeakJet.inward (hu : WeakJet u) (ho : IsOpen U) (hK : IsCompact K)
    (hz : ∀ᵐ x, x ∉ K → u.fst x = 0) (v : E d)
    (hv : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ K, x + t • v ∈ U) : u ∈ zeroTrace U := by
  have h0 : shift u 0 = u := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · apply Lp.ext
      apply (Lp.coeFn_compMeasurePreserving u.fst (measurePreserving_sub_right volume 0)).trans
      filter_upwards with x using congrArg u.fst (sub_zero x)
    · apply Lp.ext
      apply (Lp.coeFn_compMeasurePreserving u.snd (measurePreserving_sub_right volume 0)).trans
      filter_upwards with x using congrArg u.snd (sub_zero x)
  have ht : Tendsto (fun t : ℝ => shift u (t • v)) (𝓝[>] 0) (𝓝 u) := by
    have hc : Continuous fun t : ℝ => shift u (t • v) := (shift_continuous u).comp (by fun_prop)
    simpa [h0] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply (testGraph U).isClosed_topologicalClosure.mem_of_tendsto ht
  filter_upwards [hv] with t h
  apply (shift_weak hu (t • v)).compact ho (hK.image (continuous_id.add continuous_const))
    (image_subset_iff.mpr h)
  have hm := measurePreserving_sub_right volume (t • v)
  have he : ⇑(shift u (t • v)).fst =ᵐ[volume] (fun x => u.fst (x - t • v)) :=
    Lp.coeFn_compMeasurePreserving _ _
  filter_upwards [hm.quasiMeasurePreserving.ae hz, he] with x hx he' hnot
  rw [he']
  exact hx (fun hy => hnot ⟨x - t • v, hy, sub_add_cancel _ _⟩)

open scoped InnerProduct

private lemma weak_of_contDiff {φ : E d → ℝ} (hφ : ContDiff ℝ 3 φ)
    (hc : HasCompactSupport φ) (hv : ⇑u.fst =ᵐ[volume] φ) (hg : ⇑u.snd =ᵐ[volume] gradient φ) :
    WeakJet u := by
  intro ψ hψ v
  have h1 := (hφ.continuous_fderiv (by norm_num)).clm_apply (continuous_const (y := v))
  have h2 := (hψ.1.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
  have hi : (∫ x, φ x * fderiv ℝ ψ x v) = -∫ x, fderiv ℝ φ x v * ψ x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((h1.mul hψ.1.continuous).integrable_of_hasCompactSupport hψ.2.1.mul_left)
      ((hφ.continuous.mul h2).integrable_of_hasCompactSupport hc.mul_right)
      ((hφ.continuous.mul hψ.1.continuous).integrable_of_hasCompactSupport hc.mul_right)
      (fun x _ => hφ.differentiable (by norm_num) x) (fun x _ => hψ.1.differentiable (by simp) x)
  have he : (∫ x, u.fst x * fderiv ℝ ψ x v) = ∫ x, φ x * fderiv ℝ ψ x v :=
    integral_congr_ae (hv.mul EventuallyEq.rfl)
  rw [he, hi, neg_neg]
  apply integral_congr_ae
  filter_upwards [hg] with x hx
  rw [hx, real_inner_comm, inner_gradient_left]

variable {e : E d ≃ₜ E d}

/-- A volume-preserving `C³` homeomorphism pulls a zero-trace graph element on a bounded
open set back to one on the preimage. Its gradient is the transpose derivative times the
pulled-back gradient almost everywhere. -/
public theorem pullback (hu : u ∈ zeroTrace U) (ho : IsOpen U) (hb : IsCompact (closure U))
    (hs : ContDiff ℝ 3 e) (hm : MeasurePreserving e volume volume) :
    ∃ w ∈ zeroTrace (e ⁻¹' U), ⇑w.fst =ᵐ[volume] (u.fst ∘ e) ∧
      ⇑w.snd =ᵐ[volume] fun y => ((fderiv ℝ e y)†) (u.snd (e y)) := by
  let H := e ⁻¹' closure U
  have hH : IsCompact H := e.isCompact_preimage.mpr hb
  let A := fun y => (fderiv ℝ e y)†
  have hA : Continuous A := ContinuousLinearMap.adjoint.continuous.comp
    (hs.continuous_fderiv (by norm_num))
  have hL : MemLp (H.indicator A) ∞ volume := by
    obtain ⟨C, hc⟩ := hH.exists_bound_of_continuousOn hA.continuousOn
    apply memLp_top_of_bound (hA.aestronglyMeasurable.indicator hH.measurableSet) |C|
    filter_upwards with y
    by_cases h : y ∈ H
    · rw [indicator_of_mem h]; exact (hc y h).trans (le_abs_self _)
    · rw [indicator_of_notMem h, norm_zero]; exact abs_nonneg _
  let T := fun w : Jet d => WithLp.toLp 2 (Lp.compMeasurePreserving e hm w.fst,
    fluxMap hL (Lp.compMeasurePreserving e hm w.snd))
  have hT : Continuous T := by
    apply (WithLp.prod_continuous_toLp 2 _ _).comp
    exact Continuous.prodMk
      ((Lp.isometry_compMeasurePreserving hm).continuous.comp (WithLp.continuous_fst _ _ _))
      ((fluxMap hL).continuous.comp
        ((Lp.isometry_compMeasurePreserving hm).continuous.comp (WithLp.continuous_snd _ _ _)))
  have hv (w : Jet d) : ⇑(T w).fst =ᵐ[volume] (w.fst ∘ e) :=
    Lp.coeFn_compMeasurePreserving _ hm
  have hg (w : Jet d) (hw : w ∈ zeroTrace U) :
      ⇑(T w).snd =ᵐ[volume] fun y => A y (w.snd (e y)) := by
    let b : Jet d := WithLp.toLp 2 (w.fst, Lp.compMeasurePreserving e hm w.snd)
    apply (fluxMap_eq hL b).trans
    have hd : ⇑b.snd =ᵐ[volume] (w.snd ∘ e) := Lp.coeFn_compMeasurePreserving _ hm
    filter_upwards [hd, hm.quasiMeasurePreserving.ae (zero_outside hw)] with y hy hz
    rw [hy, Function.comp_apply]
    by_cases h : y ∈ H
    · rw [indicator_of_mem h]
    · rw [(hz (fun h' => h (subset_closure h'))).2, map_zero, map_zero]
  refine ⟨T u, ?_, hv u, hg u hu⟩
  have hclosed := (testGraph (e ⁻¹' U)).isClosed_topologicalClosure.preimage hT
  apply closure_minimal (s := (testGraph U : Set (Jet d))) _ hclosed hu
  intro w hw
  have hg' := hg w ((testGraph U).le_topologicalClosure hw)
  obtain ⟨φ, hφ, h1, h2⟩ := hw
  have hv' : ⇑(T w).fst =ᵐ[volume] φ ∘ e := (hv w).trans (hm.quasiMeasurePreserving.ae h1)
  have hw' : WeakJet (T w) := by
    have h3 : ContDiff ℝ 3 φ := hφ.1.of_le (by simp)
    apply weak_of_contDiff (h3.comp hs)
      (hφ.2.1.comp_homeomorph e) hv'
    filter_upwards [hg', hm.quasiMeasurePreserving.ae h2] with y hy he
    rw [hy, he]
    apply ext_inner_right ℝ
    intro z
    unfold A
    rw [ContinuousLinearMap.adjoint_inner_left, inner_gradient_left, inner_gradient_left,
      fderiv_comp y (hφ.1.differentiable (by simp) _) (hs.differentiable (by norm_num) y)]
    rfl
  refine hw'.compact (e.isOpen_preimage.mpr ho) (e.isCompact_preimage.mpr hφ.2.1)
    (preimage_mono hφ.2.2) ?_
  filter_upwards [hv'] with y hy hnot
  rw [hy, Function.comp_apply, image_eq_zero_of_notMem_tsupport hnot]

/-- The diffusion matrix in volume-preserving coordinates `x = e y`, formed by conjugating
`A (e y)` by the inverse derivative and its transpose. -/
@[expose] public def chartMatrix (e : E d ≃ₜ E d) (A : E d → E d →L[ℝ] E d) (y : E d) :=
  let B := fderiv ℝ e.symm (e y)
  (B.comp (A (e y))).comp (B†)

/-- Pulling a gradient along a `C³` coordinate change with `C³` inverse and then along the
inverse recovers the gradient vector. -/
public lemma undo_chart (hs : ContDiff ℝ 3 e) (hi : ContDiff ℝ 3 e.symm) (y v : E d) :
    ((fderiv ℝ e.symm (e y))†) (((fderiv ℝ e y)†) v) = v := by
  have hid : (fderiv ℝ e y).comp (fderiv ℝ e.symm (e y)) = ContinuousLinearMap.id ℝ _ := by
    have h := fderiv_comp (e y) (hs.differentiable (by norm_num) (e.symm (e y)))
      (hi.differentiable (by norm_num) (e y))
    rw [e.symm_apply_apply, show ⇑e ∘ ⇑e.symm = id by ext; simp, fderiv_id] at h
    exact h.symm
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp, hid,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]

/-- Pull a solution with scalar load back along a volume-preserving `C³` homeomorphism
with `C³` inverse on a bounded open domain. The gradient term transforms by `chartMatrix`,
and the new scalar load is the old load minus the mass term in the new coordinates. -/
public theorem Solves.in_chart {A : E d → E d →L[ℝ] E d} {c : ℝ} {f : Jet d}
    (hu : Solves U A c f u) (hf : f.snd = 0) (ho : IsOpen U) (hb : IsCompact (closure U))
    (hs : ContDiff ℝ 3 e) (hi : ContDiff ℝ 3 e.symm) (hm : MeasurePreserving e volume volume) :
    ∃ w ∈ zeroTrace (e ⁻¹' U), ⇑w.fst =ᵐ[volume] (u.fst ∘ e) ∧
      (⇑w.snd =ᵐ[volume] fun y => ((fderiv ℝ e y)†) (u.snd (e y))) ∧
      ∀ z ∈ zeroTrace (e ⁻¹' U), (∫ y, ⟪chartMatrix e A y (w.snd y), z.snd y⟫) =
        ∫ y, (f.fst (e y) - c * w.fst y) * z.fst y := by
  obtain ⟨w, hw, hwv, hwg⟩ := pullback hu.1 ho hb hs hm
  refine ⟨w, hw, hwv, hwg, fun z hz => ?_⟩
  have hm' : MeasurePreserving e.symm volume volume := hm.symm e.toMeasurableEquiv
  have hbc : IsCompact (closure (e ⁻¹' U)) := (e.isCompact_preimage.mpr hb).of_isClosed_subset
    isClosed_closure (closure_minimal (preimage_mono subset_closure)
      (isClosed_closure.preimage e.continuous))
  obtain ⟨v, hv, hvv, hvg⟩ := pullback hz (e.isOpen_preimage.mpr ho) hbc hi hm'
  rw [show e.symm ⁻¹' (e ⁻¹' U) = U by ext; simp] at hv
  have eq := hu.2 v hv
  have e1 : ⟪f, v⟫ = ⟪f.fst, v.fst⟫ + ⟪f.snd, v.snd⟫ := WithLp.prod_inner_apply f v
  rw [e1, hf, inner_zero_left, add_zero, L2.inner_def, L2.inner_def, ← integral_const_mul,
    add_comm, ← eq_sub_iff_add_eq, ← integral_sub (L2.integrable_inner f.fst v.fst)
      ((L2.integrable_inner u.fst v.fst).const_mul c)] at eq
  refine Eq.trans ?_ (eq.trans ?_)
  · rw [← hm.integral_comp e.measurableEmbedding (fun x => ⟪A x (u.snd x), v.snd x⟫)]
    apply integral_congr_ae
    filter_upwards [hwg, hm.quasiMeasurePreserving.ae hvg] with y hy hvy
    change v.snd (e y) = ((fderiv ℝ e.symm (e y))†) (z.snd (e.symm (e y))) at hvy
    rw [e.symm_apply_apply] at hvy
    rw [hvy, hy, chartMatrix, ContinuousLinearMap.comp_apply, undo_chart hs hi,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  · rw [← hm.integral_comp e.measurableEmbedding (fun x =>
      ⟪f.fst x, v.fst x⟫ - c * ⟪u.fst x, v.fst x⟫)]
    apply integral_congr_ae
    filter_upwards [hwv, hm.quasiMeasurePreserving.ae hvv] with y hy hvy
    change v.fst (e y) = z.fst (e.symm (e y)) at hvy
    rw [hvy, e.symm_apply_apply, hy, Function.comp_apply, Real.inner_apply, Real.inner_apply]
    ring

end MathlibExt.Analysis.PDE.DirichletRegularity.Dirichlet
