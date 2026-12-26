/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.PDE.PoissonDirichlet
import MathlibExt.Analysis.Distribution.TestFunctionPartitionOfUnity
import MathlibExt.Analysis.InnerProductSpace.WeakSequentialCompactness
import MathlibExt.MeasureTheory.Integral.YoungConvolution
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Interior H² regularity for weak elliptic equations

Mollification extends the weak equation to compactly supported Sobolev tests. Testing with
the solution times a squared cutoff gives the interior energy bound. Testing with the backward
difference of a localized forward difference then bounds the differences of the weak gradient.
Weak compactness in L² identifies their limits as second weak partials with the same bound.
-/

namespace MathlibExt.Analysis.PDE.EllipticRegularityWanted

open MeasureTheory Filter Topology
open MathlibExt.Analysis.Distribution.TestFunctionPartitionOfUnityWanted
open scoped Convolution Pointwise
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Distributions
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

variable {n : ℕ} {U V : Set (E n)}

private theorem exists_cutoff {K : Set (E n)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ ζ : E n → ℝ, IsTestFunctionOn U ζ ∧ (∀ x, 0 ≤ ζ x) ∧ ∀ x ∈ K, ζ x = 1 := by
  let cover (_ : Unit) : TopologicalSpace.Opens (E n) := ⟨U, hU⟩
  have hcover : K ⊆ ⋃ i, (cover i : Set (E n)) := fun x hx => Set.mem_iUnion.2 ⟨(), hKU hx⟩
  obtain ⟨φ, hpos, hsupp, hone⟩ :=
    testFunction_partitionOfUnity hK hcover
  exact ⟨φ (), ⟨(φ ()).contDiff, (φ ()).hasCompactSupport, hsupp ()⟩, hpos (),
    fun x hx => by simpa using hone x hx⟩

private theorem restrict_partial {u g : E n → ℝ} {i : Fin n} (hw : IsWeakPartialDerivOn U i u g)
    (hVU : V ⊆ U) : IsWeakPartialDerivOn V i u g := by
  intro φ hφ
  have zeroD {x} (hx : x ∉ V) : partialDeriv i φ x = 0 := by
    have hz : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hφ.2.2 h))
    simp [partialDeriv, hz.fderiv_eq]
  have zeroφ {x} (hx : x ∉ V) : φ x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (hφ.2.2 h)
  have h := hw φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans hVU⟩
  have hzero {S : Set (E n)} (hVS : V ⊆ S) :
      (∫ x in S, u x * partialDeriv i φ x) = ∫ x, u x * partialDeriv i φ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx => by
      rw [zeroD (fun hv => hx (hVS hv)), mul_zero]
  have hzero' {S : Set (E n)} (hVS : V ⊆ S) :
      (∫ x in S, g x * φ x) = ∫ x, g x * φ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx => by
      rw [zeroφ (fun hv => hx (hVS hv)), mul_zero]
  rwa [hzero Set.Subset.rfl, hzero' Set.Subset.rfl, ← hzero hVU, ← hzero' hVU]

private noncomputable def dq (i : Fin n) (h : ℝ) (u : E n → ℝ) (x : E n) : ℝ :=
  (u (x + h • EuclideanSpace.single i 1) - u x) / h

private theorem dq_memLp (i : Fin n) (h : ℝ) {u : E n → ℝ} (hu : MemLp u 2) :
    MemLp (dq i h u) 2 := by
  let v : E n → ℝ := fun x => u (x + h • EuclideanSpace.single i 1)
  have ht : MemLp v 2 := hu.comp_measurePreserving
    (measurePreserving_add_right volume (h • EuclideanSpace.single i 1))
  have he : dq i h u = h⁻¹ • (v - u) := by
    funext x
    change (_ - _) / h = h⁻¹ * (_ - _)
    simp [v, div_eq_mul_inv, mul_comm]
  rw [he]
  exact (ht.sub hu).const_smul h⁻¹

private theorem dq_ibp (i : Fin n) (h : ℝ) {u v : E n → ℝ} (hu : MemLp u 2) (hv : MemLp v 2) :
    (∫ x, dq i h u x * v x) = -∫ x, u x * dq i (-h) v x := by
  let s : E n := h • EuclideanSpace.single i 1
  have h₁ : Integrable (fun x => u (x + s) * v x) :=
    (hu.comp_measurePreserving (measurePreserving_add_right volume s)).integrable_mul hv
  have h₂ : Integrable (fun x => u x * v (x + -s)) :=
    hu.integrable_mul (hv.comp_measurePreserving (measurePreserving_add_right volume (-s)))
  have h₀ : Integrable (fun x => u x * v x) := hu.integrable_mul hv
  have he : (∫ x, u (x + s) * v x) = ∫ x, u x * v (x + -s) := by
    simpa using integral_add_right_eq_self (fun x => u x * v (x + -s)) s
  calc
    _ = ∫ x, (u (x + s) * v x - u x * v x) / h := by
      congr 1; ext x; dsimp [dq, s]; ring
    _ = ((∫ x, u x * v (x + -s)) - ∫ x, u x * v x) / h := by
      rw [integral_div, integral_sub h₁ h₀, he]
    _ = -∫ x, (u x * v (x + -s) - u x * v x) / (-h) := by
      rw [integral_div, integral_sub h₂ h₀, div_neg, neg_neg]
    _ = _ := by
      congr 2; ext x; simp only [dq, neg_smul, s]; ring

private theorem dq_test_bound {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ B : ℝ, ∀ i h x, ‖dq i h φ x‖ ≤ B := by
  obtain ⟨B, hB⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hφ.continuous_fderiv (by simp))
  have hlip : LipschitzWith B.toNNReal φ := by
    apply lipschitzWith_of_nnNorm_fderiv_le (hφ.differentiable (by simp))
    intro x
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
    exact (hB x).trans (le_max_left _ _)
  refine ⟨B.toNNReal, fun i h x => ?_⟩
  by_cases hh : h = 0
  · simp [hh, dq]
  rw [dq, norm_div, div_le_iff₀ (norm_pos_iff.mpr hh)]
  have hd : x + h • EuclideanSpace.single i (1 : ℝ) - x = h • EuclideanSpace.single i 1 := by abel
  have hL := hlip.norm_sub_le (x + h • EuclideanSpace.single i 1) x
  rw [hd, norm_smul] at hL
  simpa only [EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one] using hL

private theorem dq_test_tendsto {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin n) (x : E n) :
    Tendsto (fun h => dq i h φ x) (𝓝[≠] 0) (𝓝 (partialDeriv i φ x)) := by
  let e : E n := EuclideanSpace.single i 1
  have hline : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have hd := ((hφ.differentiable (by simp)) (x + (0 : ℝ) • e)).hasFDerivAt.comp_hasDerivAt 0 hline
  have h := hasDerivAt_iff_tendsto_slope.mp hd
  have heq : slope (φ ∘ fun t : ℝ => x + t • e) 0 = fun t => dq i t φ x := by
    funext t
    simp [slope_def_field, Function.comp_def, e, dq]
  rw [heq] at h
  simpa [e, partialDeriv] using h

private theorem exists_subseq_bounded {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (w : ℕ → H) {R : ℝ} (hR : 0 ≤ R) (hw : ∀ m, ‖w m‖ ≤ R) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ z : H, ‖z‖ ≤ R ∧
      ∀ y, Tendsto (fun m => inner ℝ (w (σ m)) y) atTop (𝓝 (inner ℝ z y)) := by
  rcases hR.eq_or_lt with rfl | hpos
  · have hzero (m) : w m = 0 := norm_le_zero_iff.mp (hw m)
    exact ⟨id, strictMono_id, 0, by simp, fun y => by simp [hzero]⟩
  have hb (m) : ‖R⁻¹ • w m‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), ← div_eq_inv_mul]
    exact (div_le_one hpos).mpr (hw m)
  obtain ⟨σ, hσ, z, hz, hlim⟩ := WeakSequentialCompactness.exists_subseq_tendsto_inner
    (𝕜 := ℝ) (fun m => R⁻¹ • w m) hb
  refine ⟨σ, hσ, R • z, ?_, fun y => ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hpos.le]
    exact mul_le_of_le_one_right hpos.le hz
  · simpa [real_inner_smul_left, ← mul_assoc, hpos.ne'] using (hlim y).const_mul R

private theorem dq_pairing_tendsto {u φ : E n → ℝ} (hu₁ : Integrable u) (hu₂ : MemLp u 2)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (i : Fin n) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hne : ∀ m, r m ≠ 0) :
    Tendsto (fun m => ∫ x, dq i (r m) u x * φ x) atTop (𝓝 (-∫ x, u x * partialDeriv i φ x)) := by
  have hneg : Tendsto (fun m => -r m) atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using hr.neg, .of_forall fun m => neg_ne_zero.mpr (hne m)⟩
  obtain ⟨B, hB⟩ := dq_test_bound hφ hc
  have hφ₂ : MemLp φ 2 := hφ.continuous.memLp_of_hasCompactSupport hc
  simp_rw [dq_ibp i _ hu₂ hφ₂]
  apply Tendsto.neg
  refine tendsto_integral_of_dominated_convergence (fun x => ‖u x‖ * B)
    (fun m => hu₁.aestronglyMeasurable.mul (dq_memLp i (-r m) hφ₂).aestronglyMeasurable)
    (hu₁.norm.mul_const B)
    (fun m => .of_forall fun x => ?_) (.of_forall fun x => ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB i _ x) (norm_nonneg _)
  · exact tendsto_const_nhds.mul ((dq_test_tendsto hφ i x).comp hneg)

-- Only the norms on V enter the compactness argument: the differences need not be bounded in
-- L² on all of space. The L¹ and L² hypotheses on u hold for the zero extension from bounded U.
private theorem weakPartial_of_bounded_dq {u : E n → ℝ} (hu₁ : Integrable u) (hu₂ : MemLp u 2)
    (i : Fin n) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hne : ∀ m, r m ≠ 0)
    {R : ℝ} (hR : 0 ≤ R) (hbound : ∀ m, eLpNorm (dq i (r m) u) 2 (volume.restrict V) ≤
      ENNReal.ofReal R) : ∃ w : E n → ℝ, MemLp w 2 (volume.restrict V) ∧
      IsWeakPartialDerivOn V i u w ∧ eLpNorm w 2 (volume.restrict V) ≤ ENNReal.ofReal R := by
  let μ := (volume : Measure (E n)).restrict V
  have hm (m) : MemLp (dq i (r m) u) 2 μ := (dq_memLp i (r m) hu₂).restrict V
  let q (m) := (hm m).toLp _
  have hq (m) : ‖q m‖ ≤ R := by
    rw [show ‖q m‖ = _ from Lp.norm_toLp _ _]
    exact ENNReal.toReal_le_of_le_ofReal hR (hbound m)
  obtain ⟨σ, hσ, w, hw, hlim⟩ := exists_subseq_bounded q hR hq
  refine ⟨w, Lp.memLp w, ?_, ?_⟩
  · intro φ hφ
    have hφ₂ : MemLp φ 2 μ := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
    let p := hφ₂.toLp φ
    have hrepr {l : Lp ℝ 2 μ} {v : E n → ℝ} (h : ⇑l =ᵐ[μ] v) :
        inner ℝ l p = ∫ x, v x * φ x ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [h, hφ₂.coeFn_toLp] with x hx hy
      simp [p, hx, hy, mul_comm]
    have hpair (m) : inner ℝ (q m) p = ∫ x, dq i (r m) u x * φ x ∂μ :=
      hrepr (hm m).coeFn_toLp
    have hweak := hlim p
    simp only [hpair, hrepr (l := w) EventuallyEq.rfl] at hweak
    have hset (m) : (∫ x, dq i (r m) u x * φ x ∂μ) = ∫ x, dq i (r m) u x * φ x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [show φ x = 0 from image_eq_zero_of_notMem_tsupport (fun h => hx (hφ.2.2 h)), mul_zero]
    have hD : (∫ x in V, u x * partialDeriv i φ x) = ∫ x, u x * partialDeriv i φ x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        have hz := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hφ.2.2 h))
        simp [partialDeriv, hz.fderiv_eq]
    have hdist := (dq_pairing_tendsto hu₁ hu₂ hφ.1 hφ.2.1 i hr hne).comp hσ.tendsto_atTop
    simp only [hset] at hweak
    rw [hD]
    exact neg_eq_iff_eq_neg.mp (tendsto_nhds_unique hdist hweak)
  · have h := ENNReal.ofReal_le_ofReal hw
    simpa [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp w).eLpNorm_ne_top] using h

private theorem integral_mul_tendsto_L2 {μ : Measure (E n)} {F v : E n → ℝ}
    {vₘ : ℕ → E n → ℝ} (hF : MemLp F 2 μ) (hv : MemLp v 2 μ) (hm : ∀ m, MemLp (vₘ m) 2 μ)
    (hlim : Tendsto (fun m => eLpNorm (vₘ m - v) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ x, F x * vₘ m x ∂μ) atTop (𝓝 (∫ x, F x * v x ∂μ)) := by
  have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' vₘ hm v hv (fi := atTop)).mpr hlim
  have he {g : E n → ℝ} (hg : MemLp g 2 μ) :
      inner ℝ (hF.toLp F) (hg.toLp g) = ∫ x, F x * g x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hF.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    simp [hx, hy, mul_comm]
  simpa only [he] using (tendsto_const_nhds (x := hF.toLp F)).inner (𝕜 := ℝ) h

-- First extend the divergence-form identity to the graph-norm closure of smooth tests.
private theorem test_limit {F Dv : Fin n → E n → ℝ} {g v : E n → ℝ}
    (hF : ∀ i, MemLp (F i) 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U))
    (hweak : ∀ φ, IsTestFunctionOn U φ →
      (∑ i, ∫ x in U, F i x * partialDeriv i φ x) = ∫ x in U, g x * φ x)
    (hv : MemLp v 2 (volume.restrict U)) (hDv : ∀ i, MemLp (Dv i) 2 (volume.restrict U))
    {φ : ℕ → E n → ℝ} (hφ : ∀ m, IsTestFunctionOn U (φ m))
    (hvlim : Tendsto (fun m => eLpNorm (φ m - v) 2 (volume.restrict U)) atTop (𝓝 0))
    (hDlim : ∀ i, Tendsto (fun m => eLpNorm (partialDeriv i (φ m) - Dv i) 2
      (volume.restrict U)) atTop (𝓝 0)) :
    (∑ i, ∫ x in U, F i x * Dv i x) = ∫ x in U, g x * v x := by
  have h₀ := integral_mul_tendsto_L2 hg hv
    (fun m => (hφ m).1.continuous.memLp_of_hasCompactSupport (hφ m).2.1) hvlim
  have h₁ (i : Fin n) := integral_mul_tendsto_L2 (hF i) (hDv i) (fun m =>
    (((hφ m).1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hφ m).2.1.fderiv_apply ℝ (EuclideanSpace.single i 1))) (hDlim i)
  have h₂ := tendsto_finsetSum Finset.univ (fun i _ => h₁ i)
  exact tendsto_nhds_unique h₂ (h₀.congr (fun m => (hweak _ (hφ m)).symm))

private theorem cutoff_neighborhood {K : Set (E n)} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) : ∃ W : Set (E n), IsOpen W ∧ K ⊆ W ∧ IsCompact (closure W) ∧ closure W ⊆ U := by
  obtain ⟨ζ, hζ, -, h₁⟩ := exists_cutoff hK hU hKU
  refine ⟨Function.support ζ, isOpen_ne_fun hζ.1.continuous continuous_const,
    fun x hx => ?_, hζ.2.1, hζ.2.2⟩
  exact (h₁ x hx).trans_ne one_ne_zero

private theorem exists_unit_cutoff {K : Set (E n)} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) : ∃ ζ : E n → ℝ, IsTestFunctionOn U ζ ∧
      (∀ x, ζ x ∈ Set.Icc 0 1) ∧ ∀ x ∈ K, ζ x = 1 := by
  obtain ⟨W, hW, hKW, hcW, hWU⟩ := cutoff_neighborhood hK hU hKU
  obtain ⟨ζ, hζ, hrange, hs, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hW hK.isClosed hKW
  have ht : tsupport ζ = closure W := congrArg closure hs
  have hcζ : IsCompact (tsupport ζ) := ht.symm ▸ hcW
  exact ⟨ζ, ⟨hζ, hcζ, ht.subset.trans hWU⟩, fun x => hrange ⟨x, rfl⟩,
    fun x hx => (hone x).mp hx⟩

-- Differentiate the pairing against a moving test function. Only the test function is
-- differentiated pointwise; u need not have a continuous representative.
private theorem shift_pair_deriv {u φ : E n → ℝ} (hu : Integrable u) (hu₂ : MemLp u 2)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x, u x * φ (x - s • EuclideanSpace.single i 1))
      (-(∫ x, u x * partialDeriv i φ (x - t • EuclideanSpace.single i 1))) t := by
  let e : E n := EuclideanSpace.single i 1
  have hd : Continuous (partialDeriv i φ) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨B, hB⟩ := (hc.fderiv_apply ℝ e).exists_bound_of_continuous hd
  have ht (s : ℝ) : MemLp (fun x => φ (x - s • e)) 2 :=
    (hφ.continuous.memLp_of_hasCompactSupport hc).comp_measurePreserving
      (measurePreserving_sub_right volume (s • e))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (s : ℝ) x => u x * φ (x - s • e))
    (F' := fun s x => -(u x * partialDeriv i φ (x - s • e)))
    (s := Set.univ) (bound := fun x => ‖u x‖ * B) (x₀ := t) Filter.univ_mem
    (.of_forall fun s => hu.aestronglyMeasurable.mul (ht s).aestronglyMeasurable)
    (hu₂.integrable_mul (ht t))
    (hu.aestronglyMeasurable.mul
      (hd.comp (continuous_id.sub continuous_const)).aestronglyMeasurable).neg
    (.of_forall fun x s _ => by
      rw [norm_neg, norm_mul]
      exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _))
    (hu.norm.mul_const B) (.of_forall fun x s _ => by
      have hline : HasDerivAt (fun r : ℝ => x - r • e) (-e) s := by
        simpa using ((hasDerivAt_id s).smul_const e).const_sub x
      have hcomp := ((hφ.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s hline
      simpa [Function.comp_def, partialDeriv, e] using hcomp.const_mul (u x))
  simpa only [integral_neg] using h.2

private theorem forward_pairing {u g φ : E n → ℝ} (hu : Integrable u) (hu₂ : MemLp u 2)
    (hg : MemLp g 2) (i : Fin n) (hw : IsWeakPartialDerivOn U i u g)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) {h : ℝ} (hne : h ≠ 0)
    (hs : ∀ t ∈ Set.uIcc 0 h, tsupport (fun x => φ (x - t • EuclideanSpace.single i 1)) ⊆ U) :
    ‖∫ x, dq i h u x * φ x‖ ≤ (eLpNorm g 2 volume).toReal * (eLpNorm φ 2 volume).toReal := by
  let e : E n := EuclideanSpace.single i 1
  let ψ (t : ℝ) (x : E n) := φ (x - t • e)
  let F (t : ℝ) := ∫ x, u x * ψ t x
  let G (t : ℝ) := ∫ x, g x * ψ t x
  have hsmooth t : ContDiff ℝ ∞ (ψ t) := hφ.comp (contDiff_id.sub contDiff_const)
  have hcompact t : HasCompactSupport (ψ t) := hc.comp_homeomorph (Homeomorph.subRight (t • e))
  have hpartial (t x) : partialDeriv i (ψ t) x = partialDeriv i φ (x - t • e) := by
    unfold partialDeriv
    have ht := ((hφ.differentiable (by simp)) (x - t • e)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const (t • e))
    exact congrArg (fun L : E n →L[ℝ] ℝ => L e) ht.fderiv
  have hFt (t) (ht : t ∈ Set.uIcc 0 h) : HasDerivAt F (G t) t := by
    have hw' := hw (ψ t) ⟨hsmooth t, hcompact t, hs t ht⟩
    have h₁ {x} (hx : x ∉ U) : ψ t =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (fun hxs => hx (hs t ht hxs))
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      simp [partialDeriv, (h₁ hx).fderiv_eq]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [(h₁ hx).eq_of_nhds, Pi.zero_apply, mul_zero])] at hw'
    simp_rw [hpartial] at hw'
    rw [show G t = -(∫ x, u x * partialDeriv i φ (x - t • e)) by rw [hw', neg_neg]]
    exact shift_pair_deriv hu hu₂ hφ hc i t
  have hφ₂ : MemLp φ 2 := hφ.continuous.memLp_of_hasCompactSupport hc
  have hψ t : MemLp (ψ t) 2 :=
    hφ₂.comp_measurePreserving (measurePreserving_sub_right volume (t • e))
  have hb t : ‖G t‖ ≤ (eLpNorm g 2 volume).toReal * (eLpNorm φ 2 volume).toReal := by
    have he : G t = inner ℝ (hg.toLp _) ((hψ t).toLp _) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hg.coeFn_toLp, (hψ t).coeFn_toLp] with x hx hy
      simp [hx, hy, mul_comm]
    rw [he]
    have hμ := measurePreserving_sub_right volume (t • e)
    have hn := eLpNorm_comp_measurePreserving (p := 2) hφ₂.aestronglyMeasurable hμ
    simpa only [Lp.norm_toLp, show eLpNorm (ψ t) 2 volume = eLpNorm φ 2 volume from hn] using
      norm_inner_le_norm (𝕜 := ℝ) (hg.toLp g) ((hψ t).toLp _)
  have hineq := (convex_Icc (min 0 h) (max 0 h)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hFt t ht).hasDerivWithinAt) (fun t _ => hb t)
    (Set.left_mem_uIcc : (0 : ℝ) ∈ Set.uIcc 0 h) Set.right_mem_uIcc
  have hm₁ : Integrable (fun x => u (x + h • e) * φ x) :=
    (hu₂.comp_measurePreserving (measurePreserving_add_right volume (h • e))).integrable_mul hφ₂
  have hm₀ : Integrable (fun x => u x * φ x) := hu₂.integrable_mul hφ₂
  have heq : (∫ x, dq i h u x * φ x) = (F h - F 0) / h := by
    calc
      _ = ∫ x, (u (x + h • e) * φ x - u x * φ x) / h := by
        congr 1; ext x; dsimp [dq, e]; ring
      _ = (F h - F 0) / h := by
        have ha : (∫ x, u (x + h • e) * φ x) = F h := by
          simpa only [F, ψ, add_sub_cancel_right] using
            integral_add_right_eq_self (fun x => u x * φ (x - h • e)) (h • e)
        have hzero : F 0 = ∫ x, u x * φ x := by simp [F, ψ]
        rw [integral_div, integral_sub hm₁ hm₀, ha, hzero]
  rw [heq, norm_div, div_le_iff₀ (norm_pos_iff.mpr hne)]
  simpa only [sub_zero] using hineq

-- Compactly supported smooth tests determine the norm on an open set. Orthogonality to every
-- test forces the representing function to vanish almost everywhere, by the fundamental lemma.
private theorem norm_le_of_test_bound (hV : IsOpen V) {u : E n → ℝ}
    (hu : MemLp u 2 (volume.restrict V)) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ φ, IsTestFunctionOn V φ → ‖∫ x in V, u x * φ x‖ ≤
      B * (eLpNorm φ 2 (volume.restrict V)).toReal) :
    (eLpNorm u 2 (volume.restrict V)).toReal ≤ B := by
  let μ := (volume : Measure (E n)).restrict V
  let T := 𝓓((⟨V, hV⟩ : TopologicalSpace.Opens (E n)), ℝ)
  have hT (φ : T) : MemLp (φ : E n → ℝ) 2 μ :=
    φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  let L : T →ₗ[ℝ] Lp ℝ 2 μ := {
    toFun := fun φ => (hT φ).toLp _
    map_add' := fun φ ψ => MemLp.toLp_add (hT φ) (hT ψ)
    map_smul' := fun c φ => MemLp.toLp_const_smul c (hT φ) }
  have hpair (v : Lp ℝ 2 μ) (φ : T) : inner ℝ (L φ) v = ∫ x in V, v x * φ x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    have hφ : ⇑(L φ) =ᵐ[μ] φ := (hT φ).coeFn_toLp
    filter_upwards [hφ] with x hx
    simp [hx]
  have hdense : Dense (L.range : Set (Lp ℝ 2 μ)) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
    apply eq_bot_iff.mpr
    intro z hz
    rw [Submodule.mem_bot]
    have hlocal := locallyIntegrableOn_of_locallyIntegrable_restrict
      ((Lp.memLp z).locallyIntegrable (by norm_num))
    have he : ∀ᵐ x ∂volume, x ∈ V → z x = 0 := by
      apply hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero hlocal
      intro φ hφ hc hs
      let p : T := ⟨φ, hφ, hc, hs⟩
      have ho : inner ℝ (L p) z = 0 := hz (L p) ⟨p, rfl⟩
      rw [hpair] at ho
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := V) (fun x hx => by
        rw [show φ x = 0 from image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), zero_smul])]
      change (∫ x in V, z x * φ x) = 0 at ho
      simpa only [smul_eq_mul, mul_comm (φ _) _] using ho
    apply Lp.ext
    filter_upwards [(ae_restrict_iff' hV.measurableSet).mpr he, Lp.coeFn_zero ℝ 2 μ] with x hx hx₀
    exact hx.trans hx₀.symm
  let v := hu.toLp u
  have hclosed : IsClosed {z : Lp ℝ 2 μ | ‖inner ℝ z v‖ ≤ B * ‖z‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hincl : (L.range : Set (Lp ℝ 2 μ)) ⊆ {z : Lp ℝ 2 μ | ‖inner ℝ z v‖ ≤ B * ‖z‖} := by
    rintro _ ⟨p, rfl⟩
    change ‖inner ℝ (L p) v‖ ≤ B * ‖(hT p).toLp _‖
    rw [hpair, Lp.norm_toLp]
    have hv : (∫ x in V, v x * p x) = ∫ x in V, u x * p x := by
      apply integral_congr_ae
      filter_upwards [hu.coeFn_toLp] with x hx using congrArg (· * p x) hx
    rw [hv]
    exact hb _ ⟨p.contDiff, p.hasCompactSupport, p.tsupport_subset⟩
  have hv : ‖inner ℝ v v‖ ≤ B * ‖v‖ := closure_minimal hincl hclosed (hdense v)
  rw [real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _)] at hv
  change (eLpNorm u 2 μ).toReal ≤ B
  rw [← Lp.norm_toLp u hu]
  change ‖v‖ ≤ B
  nlinarith [norm_nonneg v]

private theorem forward_bound (hV : IsOpen V) {u g : E n → ℝ} (hu : Integrable u)
    (hu₂ : MemLp u 2) (hg : MemLp g 2) (i : Fin n) (hw : IsWeakPartialDerivOn U i u g)
    {h : ℝ} (hne : h ≠ 0)
    (hs : ∀ t ∈ Set.uIcc 0 h, ∀ y ∈ V, y + t • EuclideanSpace.single i 1 ∈ U) :
    (eLpNorm (dq i h u) 2 (volume.restrict V)).toReal ≤ (eLpNorm g 2 volume).toReal := by
  apply norm_le_of_test_bound hV ((dq_memLp i h hu₂).restrict V) ENNReal.toReal_nonneg
  intro φ hφ
  have hz {x} (hx : x ∉ V) : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hφ.2.2 h)
  have hind : V.indicator φ = φ := by
    funext x
    by_cases hx : x ∈ V
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx, hz hx]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hz hx, mul_zero]),
    ← eLpNorm_indicator_eq_eLpNorm_restrict hV.measurableSet.nullMeasurableSet, hind]
  refine forward_pairing hu hu₂ hg i hw hφ.1 hφ.2.1 hne fun t ht => ?_
  let s : E n := t • EuclideanSpace.single i 1
  have htr : tsupport (fun x => φ (x - s)) ⊆ (fun x => x - s) ⁻¹' tsupport φ :=
    closure_minimal (fun _ hx => subset_closure hx)
      ((isClosed_tsupport φ).preimage (continuous_id.sub continuous_const))
  intro x hx
  simpa only [s, sub_add_cancel] using hs t ht (x - s) (hφ.2.2 (htr hx))

-- Apply the two local energy estimates coordinatewise. No loss from weak extraction: the
-- second derivatives inherit the very same bound as the restricted difference quotients.
private theorem interior_estimate_of_dq_estimates (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hV : IsOpen V) (hVU : V ⊆ U) {u : E n → ℝ} {Du : Fin n → E n → ℝ}
    (hDu : ∀ i, MemLp (Du i) 2 (volume.restrict U) ∧ IsWeakPartialDerivOn U i u (Du i))
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hne : ∀ m, r m ≠ 0)
    {M : ℝ≥0∞} (hM : M ≠ ⊤) (hu : eLpNorm u 2 (volume.restrict U) ≤ M) (A B : ℝ≥0)
    (hA : ∀ i, eLpNorm (Du i) 2 (volume.restrict V) ≤ A * M)
    (hB : ∀ i j m, eLpNorm (dq j (r m) (U.indicator (Du i))) 2 (volume.restrict V) ≤ B * M) :
    ∃ D2u : Fin n → Fin n → E n → ℝ,
      (∀ i, MemLp (Du i) 2 (volume.restrict V) ∧ IsWeakPartialDerivOn V i u (Du i)) ∧
      (∀ i j, MemLp (D2u i j) 2 (volume.restrict V) ∧ IsWeakPartialDerivOn V j (Du i) (D2u i j)) ∧
      eLpNorm u 2 (volume.restrict V) + ∑ i, eLpNorm (Du i) 2 (volume.restrict V) +
        ∑ i, ∑ j, eLpNorm (D2u i j) 2 (volume.restrict V) ≤
          ((1 + n * A + n * n * B : ℝ≥0) : ℝ≥0∞) * M := by
  let : IsFiniteMeasure ((volume : Measure (E n)).restrict U) := isFiniteMeasure_restrict.mpr
    ((measure_mono (subset_closure (s := U))).trans_lt hUb.isCompact_closure.measure_lt_top).ne
  have hμ : (volume : Measure (E n)).restrict V ≤ volume.restrict U :=
    Measure.restrict_mono hVU le_rfl
  have hR : (B : ℝ≥0∞) * M ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hM
  have hex (i j : Fin n) : ∃ w : E n → ℝ, (MemLp w 2 (volume.restrict V) ∧
      IsWeakPartialDerivOn V j (Du i) w) ∧ eLpNorm w 2 (volume.restrict V) ≤ B * M := by
    have h₁ : Integrable (U.indicator (Du i)) := (integrable_indicator_iff hU.measurableSet).2
      ((hDu i).1.integrable (by norm_num))
    have h₂ : MemLp (U.indicator (Du i)) 2 :=
      (memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet).2 (hDu i).1
    obtain ⟨w, hw, hd, hb⟩ := weakPartial_of_bounded_dq (V := V) h₁ h₂ j hr hne
      (R := ((B : ℝ≥0∞) * M).toReal) ENNReal.toReal_nonneg (fun m => by
        simpa only [ENNReal.ofReal_toReal hR] using hB i j m)
    refine ⟨w, ⟨hw, fun φ hφ => ?_⟩, by simpa only [ENNReal.ofReal_toReal hR] using hb⟩
    rw [← hd φ hφ]
    apply setIntegral_congr_fun hV.measurableSet
    intro x hx
    exact congrArg (· * partialDeriv j φ x) (Set.indicator_of_mem (hVU hx) (Du i)).symm
  choose D2u hD₂ hbound using hex
  refine ⟨D2u, fun i => ⟨(hDu i).1.mono_measure hμ, restrict_partial (hDu i).2 hVU⟩, hD₂, ?_⟩
  calc
    _ ≤ M + (∑ _i : Fin n, (A : ℝ≥0∞) * M) + ∑ _i : Fin n, ∑ _j : Fin n, (B : ℝ≥0∞) * M :=
      add_le_add (add_le_add ((eLpNorm_mono_measure u hμ).trans hu)
        (Finset.sum_le_sum fun i _ => hA i))
        (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hbound i j)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_one, ENNReal.coe_natCast]
      ring

-- Localize a weak derivative before translating. Multiplication by a compact cutoff gives
-- the whole-space identity; no extension-by-zero regularity is assumed at the boundary of U.
private theorem cutoff_weakPartial {i : Fin n} {u g ζ : E n → ℝ}
    (hu : MemLp u 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U))
    (hw : IsWeakPartialDerivOn U i u g) (hζ : IsTestFunctionOn U ζ) :
    IsWeakPartialDerivOn Set.univ i (ζ * u) (ζ * g + partialDeriv i ζ * u) := by
  intro φ hφ
  let e : E n := EuclideanSpace.single i 1
  have htest : IsTestFunctionOn U (ζ * φ) :=
    ⟨hζ.1.mul hφ.1, hζ.2.1.mul_right, tsupport_mul_subset_left.trans hζ.2.2⟩
  have hw' := hw (ζ * φ) htest
  have hd (x : E n) : partialDeriv i (ζ * φ) x = ζ x * partialDeriv i φ x +
      partialDeriv i ζ x * φ x := by
    unfold partialDeriv
    rw [fderiv_mul ((hζ.1.differentiable (by simp)) x) ((hφ.1.differentiable (by simp)) x)]
    simp [mul_comm]
  have hint {v p q : E n → ℝ} (hv : MemLp v 2 (volume.restrict U)) (hp : Continuous p)
      (hq : Continuous q) (hc : HasCompactSupport p) :
      Integrable (fun x => v x * (p x * q x)) (volume.restrict U) :=
    hv.integrable_mul (show MemLp (fun x => p x * q x) 2 (volume.restrict U) from
      (hp.mul hq).memLp_of_hasCompactSupport hc.mul_right)
  have h₁ := hint hu hζ.1.continuous
    ((hφ.1.continuous_fderiv (by simp)).clm_apply (continuous_const (y := e))) hζ.2.1
  have h₂ := hint hu ((hζ.1.continuous_fderiv (by simp)).clm_apply (continuous_const (y := e)))
    hφ.1.continuous (hζ.2.1.fderiv_apply ℝ e)
  have h₃ := hint hg hζ.1.continuous hφ.1.continuous hζ.2.1
  change Integrable (fun x => u x * (ζ x * partialDeriv i φ x)) _ at h₁
  change Integrable (fun x => u x * (partialDeriv i ζ x * φ x)) _ at h₂
  simp only [hd, mul_add, integral_add h₁ h₂, Pi.mul_apply] at hw'
  have hz {x} (hx : x ∉ U) : ζ =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hζ.2.2 h))
  have locL : (∫ x in U, (ζ * u) x * partialDeriv i φ x) = ∫ x, (ζ * u) x * partialDeriv i φ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [Pi.mul_apply, show ζ x = 0 from (hz hx).eq_of_nhds, zero_mul, zero_mul]
  have locR : (∫ x in U, (ζ * g + partialDeriv i ζ * u) x * φ x) =
      ∫ x, (ζ * g + partialDeriv i ζ * u) x * φ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have h₀ : ζ x = 0 := (hz hx).eq_of_nhds
      have hd₀ : partialDeriv i ζ x = 0 := by simp [partialDeriv, (hz hx).fderiv_eq]
      simp only [Pi.add_apply, Pi.mul_apply, h₀, hd₀, zero_mul, add_zero]
  simp only [Measure.restrict_univ]
  rw [← locL, ← locR]
  have hx₁ (x : E n) : (ζ * u) x * partialDeriv i φ x = u x * (ζ x * partialDeriv i φ x) := by
    simp only [Pi.mul_apply]; ring
  have hx₂ (x : E n) : (ζ * g + partialDeriv i ζ * u) x * φ x =
      g x * (ζ x * φ x) + u x * (partialDeriv i ζ x * φ x) := by
    simp only [Pi.mul_apply, Pi.add_apply]; ring
  simp_rw [hx₁, hx₂]
  rw [integral_add h₃ h₂]
  linarith only [hw']

-- In the Caccioppoli test, X i = ζ ∂ᵢu and ℓ i = 2 ∑ⱼ aⁱʲ ∂ⱼζ + bⁱ ζ. The cross term is
-- linear in X. Completing a square in each coordinate absorbs it with a uniform loss.
private theorem absorb_caccioppoli_cross_term (X ℓ : Fin n → ℝ) {Q θ L : ℝ} (u : ℝ)
    (hθ : 0 < θ) (hQ : θ * ∑ i, X i ^ 2 ≤ Q) (hL : ∀ i, |ℓ i| ≤ L) :
    (θ / 2) * ∑ i, X i ^ 2 ≤ Q + u * ∑ i, ℓ i * X i + (n : ℝ) * (L ^ 2 / (2 * θ)) * u ^ 2 := by
  have hy (i : Fin n) : -(u * (ℓ i * X i)) ≤ θ / 2 * X i ^ 2 + L ^ 2 / (2 * θ) * u ^ 2 := by
    have hsq : ℓ i ^ 2 ≤ L ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans (hL i))).mpr (hL i)
    have hmul := mul_le_mul_of_nonneg_right hsq (sq_nonneg u)
    have he : 2 * θ * (L ^ 2 / (2 * θ) * u ^ 2) = L ^ 2 * u ^ 2 := by field_simp
    apply (le_of_mul_le_mul_left (a := 2 * θ) _ (by positivity))
    nlinarith [sq_nonneg (θ * X i + u * ℓ i)]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hy i)
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith

open ContinuousLinearMap (lsmul)

-- Young's inequality makes normalized nonnegative mollification a contraction on L².
-- Together with a.e. convergence, Fatou on the sum and the parallelogram law give strong
-- convergence. In particular this needs no pointwise maximal-function bound.
private theorem strong_of_ae_contraction {v : E n → ℝ} {w : ℕ → E n → ℝ}
    (hv : MemLp v 2) (hw : ∀ m, MemLp (w m) 2)
    (hc : ∀ m, eLpNorm (w m) 2 volume ≤ eLpNorm v 2 volume)
    (h : ∀ᵐ x ∂volume, Tendsto (fun m => w m x) atTop (𝓝 (v x))) :
    Tendsto (fun m => eLpNorm (w m - v) 2 volume) atTop (𝓝 0) := by
  have hdouble : eLpNorm (v + v) 2 volume = 2 * eLpNorm v 2 volume := by
    rw [← two_nsmul, eLpNorm_nsmul]
    norm_num
  have hadd : Tendsto (fun m => eLpNorm (w m + v) 2 volume) atTop
      (𝓝 (eLpNorm (v + v) 2 volume)) := by
    refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
    · exact Lp.eLpNorm_lim_le_liminf_eLpNorm (fun m => ((hw m).add hv).aestronglyMeasurable)
        _ (hv.add hv).aestronglyMeasurable (h.mono fun x hx => hx.add tendsto_const_nhds)
    · apply limsup_le_of_le (by isBoundedDefault)
      refine .of_forall fun m => (eLpNorm_add_le (by norm_num)).trans ?_
      rw [hdouble, two_mul]
      exact add_le_add (hc m) le_rfl
  let a := hv.toLp v
  let b m := (hw m).toLp (w m)
  have hab (m) : ‖b m‖ ≤ ‖a‖ := by
    simp only [a, b, Lp.norm_toLp]
    exact ENNReal.toReal_mono hv.eLpNorm_ne_top (hc m)
  have hnorm : Tendsto (fun m => ‖b m + a‖) atTop (𝓝 (2 * ‖a‖)) := by
    have hh := (ENNReal.tendsto_toReal (hv.add hv).eLpNorm_ne_top).comp hadd
    simp only [Function.comp_def, hdouble, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hh
    simpa only [b, a, ← MemLp.toLp_add, Lp.norm_toLp] using hh
  have hsq : Tendsto (fun m => ‖b m - a‖ ^ 2) atTop (𝓝 0) := by
    apply squeeze_zero (fun m => sq_nonneg _)
      (g := fun m => (2 * ‖a‖) ^ 2 - ‖b m + a‖ ^ 2)
    · intro m
      nlinarith [parallelogram_law_with_norm ℝ (b m) a,
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hab m)]
    · exact (sub_self ((2 * ‖a‖) ^ 2)) ▸
        (tendsto_const_nhds (x := (2 * ‖a‖) ^ 2)).sub (hnorm.pow 2)
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' w hw v hv).mp
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

private noncomputable def mollify (B : ContDiffBump (0 : E n)) (v : E n → ℝ) : E n → ℝ :=
  B.normed volume ⋆[lsmul ℝ ℝ] v

/-- **Mollification in L².** For square-integrable real functions on Euclidean space,
convolution with normalized bumps centered at zero converges in L² to the function
if the outer radii tend to zero and are at most twice the inner radii. -/
public theorem mollify_tendsto {B : ℕ → ContDiffBump (0 : E n)}
    (hr : Tendsto (fun m => (B m).rOut) atTop (𝓝 0))
    (hb : ∀ m, (B m).rOut ≤ 2 * (B m).rIn) {v : E n → ℝ} (hv : MemLp v 2) :
    Tendsto (fun m => eLpNorm (((B m).normed volume ⋆[lsmul ℝ ℝ] v) - v) 2 volume)
      atTop (𝓝 0) := by
  have hK (m) : eLpNorm ((B m).normed volume) 1 volume = 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm (B m).continuous_normed.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (B m).integrable_normed]
    simp only [Real.norm_of_nonneg ((B m).nonneg_normed _), ContDiffBump.integral_normed,
      ENNReal.ofReal_one]
  have hc (m) : eLpNorm (mollify (B m) v) 2 volume ≤ eLpNorm v 2 volume := by
    have hy := YoungConvolution.eLpNorm_convolution_le
      ((B m).continuous_normed (μ := volume)).aestronglyMeasurable hv.aestronglyMeasurable
      (p := 1) (q := 2) (r := 2) le_rfl (by norm_num) (by norm_num) (by norm_num)
    norm_num only [ENNReal.ofReal_one, ENNReal.ofReal_ofNat, hK, one_mul] at hy
    exact hy
  exact strong_of_ae_contraction hv (fun m => (hc m).trans_lt hv.eLpNorm_lt_top) hc
    (ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hr (.of_forall hb)
      (hv.locallyIntegrable (by norm_num)))

-- Test the given weak derivative directly against the reflected, translated mollifier.
private theorem partial_mollify (B : ContDiffBump (0 : E n)) {v g : E n → ℝ}
    (hv : MemLp v 2) (i : Fin n) (hw : IsWeakPartialDerivOn Set.univ i v g) :
    partialDeriv i (mollify B v) = mollify B g := by
  let K := B.normed volume
  let e : E n := EuclideanSpace.single i 1
  have hs : ContDiff ℝ ∞ K := B.contDiff_normed
  have hc : HasCompactSupport K := B.hasCompactSupport_normed
  have hswap (w : E n → ℝ) : mollify B w = w ⋆[lsmul ℝ ℝ] K := by
    funext x
    rw [mollify, convolution_lsmul_swap, convolution_lsmul]
    simp only [K, smul_eq_mul, mul_comm (B.normed volume _) _]
  funext x
  rw [hswap, partialDeriv, (hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ)
    (hv.locallyIntegrable (by norm_num)) (hs.of_le (by simp)) x).fderiv,
    convolution_precompR_apply _ (hv.locallyIntegrable (by norm_num)) (hc.fderiv ℝ)
      (hs.continuous_fderiv (by simp)) x, hswap, convolution_lsmul, convolution_lsmul]
  let ψ (y : E n) := K (x - y)
  have hψ : IsTestFunctionOn Set.univ ψ := ⟨hs.comp (contDiff_const.sub contDiff_id),
    hc.comp_homeomorph (Homeomorph.subLeft x), Set.subset_univ _⟩
  have hD (y) : partialDeriv i ψ y = -fderiv ℝ K (x - y) e := by
    have hsub := (hasFDerivAt_const (𝕜 := ℝ) x y).fun_sub (hasFDerivAt_id y)
    have hcomp := ((hs.differentiable (by simp) _).hasFDerivAt.comp y hsub).fderiv
    change fderiv ℝ (K ∘ fun z => x - z) y e = _
    simpa using
      congrArg (fun T : E n →L[ℝ] ℝ => T e) hcomp
  have hh := hw ψ hψ
  simp only [Measure.restrict_univ, hD, mul_neg, integral_neg, neg_inj] at hh
  exact hh

private theorem compact_test_approx (hU : IsOpen U) {v : E n → ℝ} {Dv : Fin n → E n → ℝ}
    (hv : MemLp v 2) (hDv : ∀ i, MemLp (Dv i) 2) (hc : HasCompactSupport v) (hs : tsupport v ⊆ U)
    (hw : ∀ i, IsWeakPartialDerivOn Set.univ i v (Dv i)) :
    ∃ φ : ℕ → E n → ℝ, (∀ m, IsTestFunctionOn U (φ m)) ∧
      Tendsto (fun m => eLpNorm (φ m - v) 2 (volume.restrict U)) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun m => eLpNorm (partialDeriv i (φ m) - Dv i) 2 (volume.restrict U))
        atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hsub⟩ := hc.isCompact.exists_cthickening_subset_open hU hs
  let r (m : ℕ) : ℝ := δ * (1 / ((m : ℝ) + 1))
  have hr m : 0 < r m := by dsimp [r]; positivity
  let B (m : ℕ) : ContDiffBump (0 : E n) := ⟨r m / 2, r m, half_pos (hr m), half_lt_self (hr m)⟩
  have hlim : Tendsto (fun m => (B m).rOut) atTop (𝓝 0) := by
    simpa [B, r] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
  have hratio m : (B m).rOut ≤ 2 * (B m).rIn := by dsimp [B]; linarith
  have hrest {q : ℕ → E n → ℝ} (hh : Tendsto (fun m => eLpNorm (q m) 2 volume) atTop (𝓝 0)) :
      Tendsto (fun m => eLpNorm (q m) 2 (volume.restrict U)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun _ => bot_le) (fun _ => eLpNorm_mono_measure _ Measure.restrict_le_self)
  refine ⟨fun m => mollify (B m) v, fun m => ?_, hrest (mollify_tendsto hlim hratio hv), ?_⟩
  · refine ⟨(B m).hasCompactSupport_normed.contDiff_convolution_left _
        (B m).contDiff_normed (hv.locallyIntegrable (by norm_num)),
      (B m).hasCompactSupport_normed.convolution _ hc, ?_⟩
    apply Set.Subset.trans _ hsub
    apply closure_minimal _ Metric.isClosed_cthickening
    intro x hx
    obtain ⟨z, hz, y, hy, rfl⟩ := support_convolution_subset (lsmul ℝ ℝ) hx
    rw [(B m).support_normed_eq, mem_ball_zero_iff] at hz
    apply Metric.mem_cthickening_of_dist_le _ y _ _ (subset_closure hy)
    rw [dist_eq_norm, add_sub_cancel_right]
    refine hz.le.trans ?_
    change δ * (1 / ((m : ℝ) + 1)) ≤ δ
    apply mul_le_of_le_one_right hδ.le
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])
  · intro i
    simp only [partial_mollify _ hv i (hw i)]
    exact hrest (mollify_tendsto hlim hratio (hDv i))

private noncomputable def flux (a : Fin n → Fin n → E n → ℝ) (Du : Fin n → E n → ℝ)
    (j : Fin n) (x : E n) : ℝ := ∑ i, a i j x * Du i x

private noncomputable def lowerOrder (b Du : Fin n → E n → ℝ) (c u : E n → ℝ) (x : E n) : ℝ :=
  (∑ i, b i x * Du i x) + c x * u x

private theorem flux_memLp {a : Fin n → Fin n → E n → ℝ} {Du : Fin n → E n → ℝ}
    {μ : Measure (E n)} (ha : ∀ i j, MemLp (a i j) ∞ μ) (hDu : ∀ i, MemLp (Du i) 2 μ)
    (j : Fin n) : MemLp (flux a Du j) 2 μ :=
  memLp_finsetSum (f := fun i => a i j * Du i) Finset.univ fun i _ => (ha i j).mul (hDu i)

private theorem lowerOrder_memLp {b Du : Fin n → E n → ℝ} {c u : E n → ℝ} {μ : Measure (E n)}
    (hb : ∀ i, MemLp (b i) ∞ μ) (hc : MemLp c ∞ μ) (hu : MemLp u 2 μ)
    (hDu : ∀ i, MemLp (Du i) 2 μ) : MemLp (lowerOrder b Du c u) 2 μ :=
  (memLp_finsetSum (f := fun i => b i * Du i) Finset.univ
    (fun i _ => (hb i).mul (hDu i))).add (hc.mul hu)

-- Keep the weak gradient from the solution itself in the flux. The smooth tests converge
-- to the prescribed rough test and precisely its prescribed weak gradient.
private theorem rough_test (hU : IsOpen U) {a : Fin n → Fin n → E n → ℝ}
    {b Du Dv : Fin n → E n → ℝ} {c u f v : E n → ℝ}
    (ha : ∀ i j, MemLp (a i j) ∞ (volume.restrict U))
    (hb : ∀ i, MemLp (b i) ∞ (volume.restrict U))
    (hc : MemLp c ∞ (volume.restrict U)) (hu : MemLp u 2 (volume.restrict U))
    (hf : MemLp f 2 (volume.restrict U)) (hDu : ∀ i, MemLp (Du i) 2 (volume.restrict U))
    (heq : ∀ φ, IsTestFunctionOn U φ →
      ∫ x in U, (∑ i, ∑ j, a i j x * Du i x * partialDeriv j φ x +
        ∑ i, b i x * Du i x * φ x + c x * u x * φ x) = ∫ x in U, f x * φ x)
    (hv : MemLp v 2) (hd : ∀ i, MemLp (Dv i) 2) (hvc : HasCompactSupport v)
    (hs : tsupport v ⊆ U) (hw : ∀ i, IsWeakPartialDerivOn Set.univ i v (Dv i)) :
    (∑ j, ∫ x in U, flux a Du j x * Dv j x) =
      ∫ x in U, (f x - lowerOrder b Du c u x) * v x := by
  obtain ⟨φ, hφ, hlim, hlimD⟩ := compact_test_approx hU hv hd hvc hs hw
  have hF := flux_memLp ha hDu
  have hl := lowerOrder_memLp hb hc hu hDu
  apply test_limit hF (hf.sub hl) _ (hv.restrict U) (fun j => (hd j).restrict U) hφ hlim hlimD
  intro ψ hψ
  have hψ₂ : MemLp ψ 2 (volume.restrict U) := hψ.1.continuous.memLp_of_hasCompactSupport hψ.2.1
  have hp j : MemLp (partialDeriv j ψ) 2 (volume.restrict U) :=
    ((hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hψ.2.1.fderiv_apply ℝ _)
  have hi j := (hF j).integrable_mul (hp j)
  have he := heq ψ hψ
  have hgroup x : (∑ i, ∑ j, a i j x * Du i x * partialDeriv j ψ x) +
      (∑ i, b i x * Du i x * ψ x) + c x * u x * ψ x =
      (∑ j, flux a Du j x * partialDeriv j ψ x) + lowerOrder b Du c u x * ψ x := by
    simp only [flux, lowerOrder, Finset.sum_mul, add_mul, add_assoc]
    rw [Finset.sum_comm]
  simp only [hgroup] at he
  rw [integral_add (f := fun x => ∑ j, flux a Du j x * partialDeriv j ψ x)
    (g := fun x => lowerOrder b Du c u x * ψ x) (integrable_finsetSum _ fun j _ => hi j)
    (hl.integrable_mul hψ₂), integral_finsetSum _ (f := fun j x => flux a Du j x *
      partialDeriv j ψ x) (fun j _ => hi j)] at he
  simp only [Pi.sub_apply, sub_mul]
  rw [integral_sub (f := fun x => f x * ψ x) (g := fun x => lowerOrder b Du c u x * ψ x)
    (hf.integrable_mul hψ₂) (hl.integrable_mul hψ₂)]
  linarith only [he]

private theorem supported_memLp {v : E n → ℝ} (hU : IsOpen U) (hv : MemLp v 2 (volume.restrict U))
    (hz : ∀ x ∉ U, v x = 0) : MemLp v 2 := by
  have hi : U.indicator v = v := by
    ext x
    by_cases hx : x ∈ U <;> simp [hx, hz]
  exact hi ▸ (memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet).2 hv

private noncomputable def cutoffGrad (ζ u : E n → ℝ) (Du : Fin n → E n → ℝ) (i : Fin n) :
    E n → ℝ := ζ * Du i + partialDeriv i ζ * u

private theorem cutoff_test_data (hU : IsOpen U) {u ζ : E n → ℝ} {Du : Fin n → E n → ℝ}
    (hζ : IsTestFunctionOn U ζ) (hu : MemLp u 2 (volume.restrict U))
    (hDu : ∀ i, MemLp (Du i) 2 (volume.restrict U) ∧ IsWeakPartialDerivOn U i u (Du i)) :
    MemLp (ζ * u) 2 ∧ ∀ i, MemLp (cutoffGrad ζ u Du i) 2 ∧
      IsWeakPartialDerivOn Set.univ i (ζ * u) (cutoffGrad ζ u Du i) := by
  have hz : MemLp ζ ∞ (volume.restrict U) := hζ.1.continuous.memLp_of_hasCompactSupport hζ.2.1
  have hzero x (hx : x ∉ U) : ζ =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun hm => hx (hζ.2.2 hm))
  refine ⟨supported_memLp hU (hz.mul hu) (fun x hx => ?_), fun i => ⟨?_, ?_⟩⟩
  · simp [show ζ x = 0 from (hzero x hx).eq_of_nhds]
  · have hd : MemLp (partialDeriv i ζ) ∞ (volume.restrict U) :=
      ((hζ.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hζ.2.1.fderiv_apply ℝ _)
    apply supported_memLp hU ((hz.mul (hDu i).1).add (hd.mul hu))
    intro x hx
    simp [partialDeriv, (hzero x hx).fderiv_eq,
      show ζ x = 0 from (hzero x hx).eq_of_nhds]
  · exact cutoff_weakPartial hu (hDu i).1 (hDu i).2 hζ

private theorem integral_square {μ : Measure (E n)} {v : E n → ℝ} (hv : MemLp v 2 μ) :
    (∫ x, v x ^ 2 ∂μ) = (eLpNorm v 2 μ).toReal ^ 2 := by
  rw [← Lp.norm_toLp v hv, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv.coeFn_toLp] with x hx
  simp [hx, sq]

private def weakEquation (U : Set (E n)) (a : Fin n → Fin n → E n → ℝ) (b Du : Fin n → E n → ℝ)
    (c f u : E n → ℝ) : Prop := ∀ φ, IsTestFunctionOn U φ →
      ∫ x in U, (∑ i, ∑ j, a i j x * Du i x * partialDeriv j φ x +
        ∑ i, b i x * Du i x * φ x + c x * u x * φ x) = ∫ x in U, f x * φ x

private theorem squared_cutoff_energy (a : Fin n → Fin n → ℝ) (d p b : Fin n → ℝ) (z c u f : ℝ) :
    (∑ j, (∑ i, a i j * d i) * (z * z * d j + (2 * z * p j) * u)) -
        (f - ((∑ i, b i * d i) + c * u)) * (z * z * u) =
      (∑ i, ∑ j, a i j * (z * d i) * (z * d j)) +
        u * (∑ i, (2 * (∑ j, a i j * p j) + b i * z) * (z * d i)) +
        c * (z * u) ^ 2 - f * (z * z * u) := by
  have h (j i : Fin n) : a i j * d i * (z * z * d j + (2 * z * p j) * u) =
      a i j * (z * d i) * (z * d j) + u * (2 * (a i j * p j) * (z * d i)) := by ring
  simp only [Finset.sum_mul, h, Finset.sum_add_distrib, add_mul, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun j i => a i j * (z * d i) * (z * d j)),
    Finset.sum_comm (f := fun j i => u * (2 * (a i j * p j) * (z * d i)))]
  have hlow : (∑ i, b i * d i) * (z * z * u) = ∑ i, u * (b i * z * (z * d i)) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  simp only [mul_add, Finset.mul_sum]
  linear_combination hlow

private theorem square_cutoff_grad {ζ w : E n → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    (Dw : Fin n → E n → ℝ) (i : Fin n) (x : E n) :
    cutoffGrad (ζ * ζ) w Dw i x = ζ x ^ 2 * Dw i x + 2 * ζ x * partialDeriv i ζ x * w x := by
  simp only [cutoffGrad, Pi.add_apply, Pi.mul_apply, partialDeriv,
    fderiv_mul ((hζ.differentiable (by simp)) x) ((hζ.differentiable (by simp)) x),
    add_apply, smul_apply, smul_eq_mul]
  ring

private theorem caccioppoli (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    {a : Fin n → Fin n → E n → ℝ} {b : Fin n → E n → ℝ} {c ζ : E n → ℝ} {θ : ℝ}
    (ha : ∀ i j, MemLp (a i j) ∞ (volume.restrict U))
    (hb : ∀ i, MemLp (b i) ∞ (volume.restrict U))
    (hc : MemLp c ∞ (volume.restrict U)) (hθ : 0 < θ)
    (hell : ∀ x ∈ U, ∀ ξ : Fin n → ℝ, θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a i j x * ξ i * ξ j)
    (hζ : IsTestFunctionOn U ζ) (hz : ∀ x, ζ x ∈ Set.Icc 0 1) (hone : ∀ x ∈ V, ζ x = 1) :
    ∃ A : ℝ≥0, ∀ u f : E n → ℝ, ∀ Du : Fin n → E n → ℝ,
      MemLp u 2 (volume.restrict U) → MemLp f 2 (volume.restrict U) →
      (∀ i, MemLp (Du i) 2 (volume.restrict U) ∧ IsWeakPartialDerivOn U i u (Du i)) →
      weakEquation U a b Du c f u → ∀ i, eLpNorm (Du i) 2 (volume.restrict V) ≤
        A * (eLpNorm f 2 (volume.restrict U) + eLpNorm u 2 (volume.restrict U)) := by
  let μ := (volume : Measure (E n)).restrict U
  let p := fun i => partialDeriv i ζ
  let l (i : Fin n) (x : E n) := 2 * (∑ j, a i j x * p j x) + b i x * ζ x
  have hp i : MemLp (p i) ∞ μ :=
    ((hζ.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hζ.2.1.fderiv_apply ℝ _)
  have hζtop : MemLp ζ ∞ μ := hζ.1.continuous.memLp_of_hasCompactSupport hζ.2.1
  have hl (i : Fin n) : MemLp (l i) ∞ μ :=
    ((memLp_finsetSum (f := fun j => a i j * p j) Finset.univ fun j _ =>
      (ha i j).mul (hp j)).const_mul 2).add ((hb i).mul hζtop)
  let L := ∑ i, lpNorm (l i) ∞ μ
  have hL : ∀ᵐ x ∂μ, ∀ i, |l i x| ≤ L := by
    filter_upwards [ae_all_iff.2 (fun i => ae_le_lpNorm_exponent_top (hl i))] with x hx i
    exact (hx i).trans (Finset.single_le_sum (fun j _ => lpNorm_nonneg) (Finset.mem_univ i))
  let K := (n : ℝ) * (L ^ 2 / (2 * θ)) + lpNorm c ∞ μ + 1
  have hK : 1 ≤ K := by
    dsimp [K]
    linarith [lpNorm_nonneg (f := c) (p := ∞) (μ := μ),
      show 0 ≤ (n : ℝ) * (L ^ 2 / (2 * θ)) by positivity]
  let A := Real.sqrt (2 * K / θ)
  refine ⟨A.toNNReal, fun u f Du hu hf hDu he k => ?_⟩
  let η := ζ * ζ
  have hη : IsTestFunctionOn U η :=
    ⟨hζ.1.mul hζ.1, hζ.2.1.mul_right, tsupport_mul_subset_left.trans hζ.2.2⟩
  let v := η * u
  let D := cutoffGrad η u Du
  obtain ⟨hv, hd⟩ := cutoff_test_data hU hη hu hDu
  let X (i : Fin n) := ζ * Du i
  have hX i : MemLp (X i) 2 μ := hζtop.mul (hDu i).1
  let R (x : E n) := (∑ j, flux a Du j x * D j x) - (f x - lowerOrder b Du c u x) * v x
  have hF := flux_memLp ha (fun i => (hDu i).1)
  have hg := hf.sub (lowerOrder_memLp hb hc hu (fun i => (hDu i).1))
  have hI (j : Fin n) : Integrable (fun x => flux a Du j x * D j x) μ :=
    (hF j).integrable_mul ((hd j).1.restrict U)
  have hS := integrable_finsetSum Finset.univ (fun j _ => hI j)
  have hG : Integrable (fun x => (f x - lowerOrder b Du c u x) * v x) μ :=
    hg.integrable_mul (hv.restrict U)
  have hR : Integrable R μ := hS.sub hG
  have hzero : ∫ x, R x ∂μ = 0 := by
    have hh := rough_test hU ha hb hc hu hf (fun i => (hDu i).1) he hv (fun i => (hd i).1)
      hη.2.1.mul_right (tsupport_mul_subset_left.trans hη.2.2) (fun i => (hd i).2)
    unfold R
    rw [integral_sub hS hG, integral_finsetSum _ (fun j _ => hI j), sub_eq_zero]
    exact hh
  have hD (j x) : D j x = ζ x * ζ x * Du j x + (2 * ζ x * p j x) * u x := by
    simpa only [D, η, p, sq] using square_cutoff_grad (w := u) hζ.1 Du j x
  have hsquare {w : E n → ℝ} (hw : MemLp w 2 μ) : Integrable (fun x => w x ^ 2) μ := by
    simpa only [sq] using (show Integrable (fun x => w x * w x) μ from hw.integrable_mul hw)
  have hbnd : (θ / 2) * (∫ x, X k x ^ 2 ∂μ) ≤
      (∫ x, R x ∂μ) + K * (∫ x, u x ^ 2 ∂μ) + ∫ x, f x ^ 2 ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add hR ((hsquare hu).const_mul K),
      ← integral_add (f := fun x => R x + K * u x ^ 2) (hR.add ((hsquare hu).const_mul K))
        (hsquare hf)]
    apply integral_mono_ae ((hsquare (hX k)).const_mul _)
      ((hR.add ((hsquare hu).const_mul _)).add (hsquare hf))
    filter_upwards [hL, ae_le_lpNorm_exponent_top hc, ae_restrict_mem hU.measurableSet]
      with x hx hcx hxU
    have h₁ := absorb_caccioppoli_cross_term (fun i => X i x) (fun i => l i x) (u x)
      hθ (hell x hxU _) hx
    have hk := Finset.single_le_sum (s := Finset.univ) (fun i _ => sq_nonneg (X i x))
      (Finset.mem_univ k)
    have halg : R x = (∑ i, ∑ j, a i j x * X i x * X j x) + u x * (∑ i, l i x * X i x) +
        c x * (ζ x * u x) ^ 2 - f x * (ζ x * ζ x * u x) := by
      change (∑ j, flux a Du j x * D j x) - _ = _
      simp only [flux, hD, v, η, lowerOrder, X, l, Pi.mul_apply]
      exact squared_cutoff_energy (fun i j => a i j x) (fun i => Du i x) (fun i => p i x)
          (fun i => b i x) (ζ x) (c x) (u x) (f x)
    have hz₂ : (ζ x) ^ 2 ≤ 1 := by
      simpa using (sq_le_sq₀ (hz x).1 zero_le_one).mpr (hz x).2
    have hzu : (ζ x * u x) ^ 2 ≤ u x ^ 2 := by
      rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) hz₂
    have hzzu : (ζ x * ζ x * u x) ^ 2 ≤ u x ^ 2 := by
      rw [mul_assoc, mul_pow]; nlinarith [mul_le_mul_of_nonneg_right hz₂ (sq_nonneg (ζ x * u x))]
    have hnegc : -c x ≤ lpNorm c ∞ μ := (neg_le_abs _).trans hcx
    change θ / 2 * X k x ^ 2 ≤ R x + K * u x ^ 2 + f x ^ 2
    rw [halg]
    dsimp only [K]
    nlinarith only [mul_le_mul_of_nonneg_left hk (half_pos hθ).le, h₁, hzu,
      mul_le_mul_of_nonneg_right hnegc (sq_nonneg (ζ x * u x)),
      mul_le_mul_of_nonneg_left hzu (lpNorm_nonneg (f := c) (p := ∞) (μ := μ)),
      sq_nonneg (f x - ζ x * ζ x * u x), hzzu, sq_nonneg (u x), sq_nonneg (f x)]
  rw [hzero, zero_add, integral_square (hX k), integral_square hu, integral_square hf] at hbnd
  let F := (eLpNorm f 2 μ).toReal
  let T := (eLpNorm u 2 μ).toReal
  have hposF : 0 ≤ F := ENNReal.toReal_nonneg
  have hposT : 0 ≤ T := ENNReal.toReal_nonneg
  have hK0 := zero_le_one.trans hK
  have hsA : A ^ 2 = 2 * K / θ := Real.sq_sqrt (by positivity)
  have hmain : (eLpNorm (X k) 2 μ).toReal ≤ A * (F + T) := by
    apply (sq_le_sq₀ ENNReal.toReal_nonneg
      (mul_nonneg (show 0 ≤ A from Real.sqrt_nonneg _) (add_nonneg hposF hposT))).mp
    rw [mul_pow, hsA, div_mul_eq_mul_div, le_div_iff₀ hθ]
    change θ / 2 * _ ≤ K * T ^ 2 + F ^ 2 at hbnd
    nlinarith only [hbnd, mul_le_mul_of_nonneg_right hK (sq_nonneg F),
      mul_nonneg (mul_nonneg (zero_le_one.trans hK) hposF) hposT]
  have hmono : eLpNorm (Du k) 2 (volume.restrict V) ≤ eLpNorm (X k) 2 μ := by
    have heq : Du k =ᵐ[volume.restrict V] X k := by
      filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
      simp [X, hone x hx]
    rw [eLpNorm_congr_ae heq]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hVU le_rfl)
  apply hmono.trans
  rw [← ENNReal.ofReal_toReal (hX k).eLpNorm_ne_top]
  have hout := ENNReal.ofReal_le_ofReal hmain
  rw [ENNReal.ofReal_mul (show 0 ≤ A from Real.sqrt_nonneg _),
    ENNReal.ofReal_add hposF hposT] at hout
  change ENNReal.ofReal _ ≤ ENNReal.ofReal A * (ENNReal.ofReal (eLpNorm f 2 μ).toReal +
    ENNReal.ofReal (eLpNorm u 2 μ).toReal) at hout
  rwa [ENNReal.ofReal_toReal hf.eLpNorm_ne_top, ENNReal.ofReal_toReal hu.eLpNorm_ne_top] at hout

private theorem dq_compact (k : Fin n) (h : ℝ) {v : E n → ℝ} (hc : HasCompactSupport v) :
    HasCompactSupport (dq k h v) := by
  let s := h • EuclideanSpace.single k (1 : ℝ)
  have ht : HasCompactSupport (fun x => v (x + s)) := hc.comp_homeomorph (Homeomorph.addRight s)
  have he : dq k h v = (fun _ => h⁻¹) * ((fun x => v (x + s)) - v) := by
    funext x; simp [dq, s, div_eq_inv_mul]
  rw [he]
  exact (ht.sub hc).mul_left

private theorem dq_smooth (k : Fin n) (h : ℝ) {φ : E n → ℝ} (hs : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (dq k h φ) :=
  ((hs.comp (contDiff_id.add contDiff_const)).sub hs).div_const h

private theorem partial_dq (i k : Fin n) (h : ℝ) {φ : E n → ℝ} (hs : ContDiff ℝ ∞ φ) :
    partialDeriv i (dq k h φ) = dq k h (partialDeriv i φ) := by
  let s := h • EuclideanSpace.single k (1 : ℝ)
  funext x
  have h₁ := (hs.differentiable (by simp) (x + s)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).add_const s)
  have h₂ := (h₁.sub (hs.differentiable (by simp) x).hasFDerivAt).const_mul h⁻¹
  have he := congrArg (fun T : E n →L[ℝ] ℝ => T (EuclideanSpace.single i 1)) h₂.fderiv
  have hdq : dq k h φ = fun y => h⁻¹ * (φ (y + s) - φ y) := by
    funext y; simp [dq, s, div_eq_inv_mul]
  rw [partialDeriv, hdq]
  simpa [dq, partialDeriv, Function.comp_def, s, div_eq_mul_inv, mul_comm] using he

private theorem dq_weakPartial {u g : E n → ℝ} (hu : MemLp u 2) (hg : MemLp g 2)
    (i k : Fin n) (h : ℝ) (hw : IsWeakPartialDerivOn Set.univ i u g) :
    IsWeakPartialDerivOn Set.univ i (dq k h u) (dq k h g) := by
  intro φ hφ
  have htest : IsTestFunctionOn Set.univ (dq k (-h) φ) :=
    ⟨dq_smooth _ _ hφ.1, dq_compact _ _ hφ.2.1, Set.subset_univ _⟩
  have he := hw _ htest
  simp only [Measure.restrict_univ, partial_dq _ _ _ hφ.1] at he
  have hd : MemLp (partialDeriv i φ) 2 :=
    ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hφ.2.1.fderiv_apply ℝ _)
  simp only [Measure.restrict_univ, dq_ibp k h hu hd, dq_ibp k h hg
    (hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1), neg_neg]
  linarith only [he]

-- The sign here comes from moving the backward difference onto the flux; there is no
-- derivative of f, b, or c on the right-hand side.
private theorem differenced_weak_equation (hU : IsOpen U) {a : Fin n → Fin n → E n → ℝ}
    {b Du Dv : Fin n → E n → ℝ} {c u f v : E n → ℝ}
    (ha : ∀ i j, MemLp (a i j) ∞ (volume.restrict U))
    (hb : ∀ i, MemLp (b i) ∞ (volume.restrict U))
    (hc : MemLp c ∞ (volume.restrict U)) (hu : MemLp u 2 (volume.restrict U))
    (hf : MemLp f 2 (volume.restrict U)) (hDu : ∀ i, MemLp (Du i) 2 (volume.restrict U))
    (he : weakEquation U a b Du c f u) (hv : MemLp v 2) (hd : ∀ i, MemLp (Dv i) 2)
    (hvc : HasCompactSupport v) (hw : ∀ i, IsWeakPartialDerivOn Set.univ i v (Dv i))
    (k : Fin n) (h : ℝ) (hs : tsupport (dq k (-h) v) ⊆ U) :
    (∑ j, ∫ x, dq k h (U.indicator (flux a Du j)) x * Dv j x) =
      -∫ x in U, (f x - lowerOrder b Du c u x) * dq k (-h) v x := by
  have hh := rough_test hU ha hb hc hu hf hDu he (dq_memLp k (-h) hv)
    (fun i => dq_memLp k (-h) (hd i)) (dq_compact k (-h) hvc) hs
    (fun i => dq_weakPartial hv (hd i) i k (-h) (hw i))
  have hterm (j) : (∫ x, dq k h (U.indicator (flux a Du j)) x * Dv j x) =
      -∫ x in U, flux a Du j x * dq k (-h) (Dv j) x := by
    have hF := (memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet).2
      (flux_memLp ha hDu j)
    rw [dq_ibp k h hF (hd j), ← integral_indicator hU.measurableSet]
    congr 2
    ext x
    by_cases hx : x ∈ U <;> simp [hx]
  simp only [hterm, Finset.sum_neg_distrib, hh]

private theorem uniform_shifts {K W : Set (E n)} (hc : IsCompact K) (ho : IsOpen W) (hs : K ⊆ W) :
    ∃ δ > (0 : ℝ), ∀ x ∈ K, ∀ k : Fin n, ∀ t : ℝ, |t| ≤ δ →
      x + t • EuclideanSpace.single k 1 ∈ W := by
  obtain ⟨δ, hδ, hin⟩ := hc.exists_cthickening_subset_open ho hs
  refine ⟨δ, hδ, fun x hx k t ht => hin (Metric.mem_cthickening_of_dist_le _ x _ _ hx ?_)⟩
  simpa [dist_eq_norm, norm_smul, EuclideanSpace.single, PiLp.norm_single] using ht

private theorem dq_support {v : E n → ℝ} (k : Fin n) (h : ℝ) :
    tsupport (dq k h v) ⊆ Metric.cthickening |h| (tsupport v) := by
  apply closure_minimal _ Metric.isClosed_cthickening
  intro x hx
  by_cases hv : x ∈ tsupport v
  · exact Metric.mem_cthickening_of_dist_le _ x _ _ hv (by simp)
  · let y := x + h • EuclideanSpace.single k (1 : ℝ)
    have hy : y ∈ tsupport v := by
      by_contra hy
      exact hx (by simp [dq, image_eq_zero_of_notMem_tsupport hv,
        show v (x + h • EuclideanSpace.single k 1) = 0 from image_eq_zero_of_notMem_tsupport hy])
    apply Metric.mem_cthickening_of_dist_le _ y _ _ hy
    simp [y, dist_eq_norm, norm_smul, EuclideanSpace.single, PiLp.norm_single]

private theorem cutoffGrad_eq_on {W : Set (E n)} (hW : IsOpen W) {ζ u : E n → ℝ}
    (hone : ∀ x ∈ W, ζ x = 1) (Du : Fin n → E n → ℝ) (i : Fin n) {x : E n} (hx : x ∈ W) :
    cutoffGrad ζ u Du i x = Du i x := by
  have he : ζ =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [hW.mem_nhds hx] with y hy using hone y hy
  simp [cutoffGrad, partialDeriv, he.fderiv_eq, hone x hx]

-- Local C¹ bounds suffice. Extend each coefficient by a smooth cutoff which is one on
-- a neighborhood of the entire translation segment, not just at its initial point.
private theorem local_coefficient_dq {K : Set (E n)} (hK : IsCompact K) (hU : IsOpen U)
    (hs : K ⊆ U) {a : Fin n → Fin n → E n → ℝ} (ha : ∀ i j, ContDiffOn ℝ 1 (a i j) U) :
    ∃ δ > (0 : ℝ), ∃ B : ℝ, ∀ x ∈ K, ∀ k i j : Fin n, ∀ h : ℝ, |h| ≤ δ →
      |dq k h (a i j) x| ≤ B := by
  obtain ⟨W, hW, hKW, hcW, hWU⟩ := cutoff_neighborhood hK hU hs
  obtain ⟨ζ, hζ, -, hone⟩ := exists_cutoff hcW hU hWU
  obtain ⟨δ, hδ, hshift⟩ := uniform_shifts hK hW hKW
  let A (i j : Fin n) := ζ * a i j
  have hA (i j) : ContDiff ℝ 1 (A i j) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact ((hζ.1.of_le (by simp)).contDiffAt).mul ((ha i j).contDiffAt (hU.mem_nhds hx))
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have hz := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hζ.2.2 h))
      filter_upwards [hz] with y hy
      simp [A, hy]
  have hAc (i j) : HasCompactSupport (A i j) := hζ.2.1.mul_right
  choose B hB using fun i j => ((hAc i j).fderiv ℝ).exists_bound_of_continuous
    ((hA i j).continuous_fderiv (by simp))
  let L := fun i j => (B i j).toNNReal
  have hLip (i j) : LipschitzWith (L i j) (A i j) := by
    apply lipschitzWith_of_nnNorm_fderiv_le (hA i j).differentiable_one
    intro x
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact (hB i j x).trans (B i j).le_coe_toNNReal
  refine ⟨δ, hδ, ∑ i, ∑ j, (L i j : ℝ), fun x hx k i j h hh => ?_⟩
  have hij : (L i j : ℝ) ≤ ∑ i, ∑ j, (L i j : ℝ) :=
    (Finset.single_le_sum (fun t _ => (L i t).coe_nonneg) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun t _ => Finset.sum_nonneg fun s _ => (L t s).coe_nonneg)
        (Finset.mem_univ i))
  apply le_trans _ hij
  by_cases hz : h = 0
  · simp [hz, dq]
  have hL := (hLip i j).norm_sub_le (x + h • EuclideanSpace.single k 1) x
  simp only [A, Pi.mul_apply, hone _ (subset_closure (hKW hx)),
    hone _ (subset_closure (hshift x hx k h hh)), one_mul, add_sub_cancel_left,
    norm_smul, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one] at hL
  rw [dq, abs_div, div_le_iff₀ (abs_pos.mpr hz)]
  simpa only [Real.norm_eq_abs] using hL

private theorem local_forward_bound {W T : Set (E n)} (hW : IsOpen W) (hT : IsOpen T)
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hTU : T ⊆ U) {u g : E n → ℝ}
    (hu : MemLp u 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict T))
    (i : Fin n) (hw : IsWeakPartialDerivOn U i u g) {h : ℝ} (hne : h ≠ 0)
    (hs : ∀ t ∈ Set.uIcc 0 h, ∀ x ∈ W, x + t • EuclideanSpace.single i 1 ∈ T) :
    (eLpNorm (dq i h (U.indicator u)) 2 (volume.restrict W)).toReal ≤
      (eLpNorm g 2 (volume.restrict T)).toReal := by
  let : IsFiniteMeasure ((volume : Measure (E n)).restrict U) := isFiniteMeasure_restrict.mpr
    ((measure_mono (subset_closure (s := U))).trans_lt hUb.isCompact_closure.measure_lt_top).ne
  have hu₁ := (integrable_indicator_iff hU.measurableSet).2 (hu.integrable (by norm_num))
  have hu₂ := (memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet).2 hu
  have hg₂ := (memLp_indicator_iff_restrict hT.measurableSet.nullMeasurableSet).2 hg
  have hweak : IsWeakPartialDerivOn T i (U.indicator u) (T.indicator g) := by
    intro φ hφ
    have hleft : (∫ x in T, U.indicator u x * partialDeriv i φ x) =
        ∫ x in T, u x * partialDeriv i φ x := setIntegral_congr_fun hT.measurableSet
      (fun x hx => by rw [Set.indicator_of_mem (hTU hx)])
    have hright : (∫ x in T, T.indicator g x * φ x) = ∫ x in T, g x * φ x :=
      setIntegral_congr_fun hT.measurableSet (fun x hx => by rw [Set.indicator_of_mem hx])
    rw [hleft, hright]
    exact restrict_partial hw hTU φ hφ
  simpa only [eLpNorm_indicator_eq_eLpNorm_restrict hT.measurableSet.nullMeasurableSet] using
    forward_bound hW hu₁ hu₂ hg₂ i hweak hne hs

-- Smooth tests approximate the square-cutoff difference of a rough solution, together with
-- its explicitly specified gradient. All translations of u needed here stay inside the
-- neighborhood on which χ = 1; the zero extension of u itself need not belong to H¹.
private theorem difference_test_data (hU : IsOpen U) {ζ : E n → ℝ} (hζ : IsTestFunctionOn U ζ) :
    ∃ δ > (0 : ℝ), ∀ (u : E n → ℝ) (Du : Fin n → E n → ℝ), MemLp u 2 (volume.restrict U) →
      (∀ i, MemLp (Du i) 2 (volume.restrict U) ∧ IsWeakPartialDerivOn U i u (Du i)) →
      ∀ k : Fin n, ∀ h : ℝ, |h| ≤ δ →
        let w := dq k h (U.indicator u)
        let v := (ζ * ζ) * w
        let D := cutoffGrad (ζ * ζ) w (fun i => dq k h (U.indicator (Du i)))
        MemLp v 2 ∧ HasCompactSupport v ∧
          ∀ j, MemLp (D j) 2 ∧ IsWeakPartialDerivOn Set.univ j v (D j) := by
  obtain ⟨W, hW, hKW, hcW, hWU⟩ := cutoff_neighborhood hζ.2.1 hU hζ.2.2
  obtain ⟨χ, hχ, -, hone⟩ := exists_cutoff hcW hU hWU
  obtain ⟨δ, hδ, hshift⟩ := uniform_shifts hζ.2.1 hW hKW
  have hWχ : ∀ x ∈ W, χ x = 1 := fun x hx => hone x (subset_closure hx)
  have hη : IsTestFunctionOn Set.univ (ζ * ζ) :=
    ⟨hζ.1.mul hζ.1, hζ.2.1.mul_right, Set.subset_univ _⟩
  refine ⟨δ, hδ, fun u Du hu hDu k h hh => ?_⟩
  let s := h • EuclideanSpace.single k (1 : ℝ)
  have hsh x (hx : x ∈ tsupport ζ) : x + s ∈ W := hshift x hx k h hh
  obtain ⟨hbar, hDbar⟩ := cutoff_test_data hU hχ hu hDu
  let w := dq k h (U.indicator u)
  let q := dq k h (χ * u)
  let Dq := fun j => dq k h (cutoffGrad χ u Du j)
  let d := fun j => dq k h (U.indicator (Du j))
  have hdq j : MemLp (Dq j) 2 (volume.restrict Set.univ) ∧
      IsWeakPartialDerivOn Set.univ j q (Dq j) :=
    ⟨by simpa [Dq] using dq_memLp k h (hDbar j).1,
      dq_weakPartial hbar (hDbar j).1 j k h (hDbar j).2⟩
  have hq := dq_memLp k h hbar
  obtain ⟨hv, hgrad⟩ := cutoff_test_data isOpen_univ hη (by simpa using hq) hdq
  have hWU' : W ⊆ U := subset_closure.trans hWU
  have hlocal x (hx : x ∈ tsupport ζ) : q x = w x ∧ ∀ j, Dq j x = d j x := by
    have h₀ := hKW hx
    have h₁ := hsh x hx
    have hval y (hy : y ∈ W) : (χ * u) y = U.indicator u y := by simp [hWχ y hy, hWU' hy]
    have hder j y (hy : y ∈ W) : cutoffGrad χ u Du j y = U.indicator (Du j) y := by
      rw [Set.indicator_of_mem (hWU' hy), cutoffGrad_eq_on hW hWχ Du j hy]
    constructor
    · change ((χ * u) (x + s) - (χ * u) x) / h = _
      rw [hval x h₀, hval (x + s) h₁]; rfl
    · intro j
      change (cutoffGrad χ u Du j (x + s) - cutoffGrad χ u Du j x) / h = _
      rw [hder j x h₀, hder j (x + s) h₁]; rfl
  have he : (ζ * ζ) * q = (ζ * ζ) * w := by
    ext x
    by_cases hx : x ∈ tsupport ζ
    · simp only [Pi.mul_apply, (hlocal x hx).1]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hde j : cutoffGrad (ζ * ζ) q Dq j = cutoffGrad (ζ * ζ) w d j := by
    ext x
    rw [square_cutoff_grad hζ.1, square_cutoff_grad hζ.1]
    by_cases hx : x ∈ tsupport ζ
    · rw [(hlocal x hx).1, (hlocal x hx).2]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [he] at hv hgrad
  exact ⟨hv, hη.2.1.mul_right, fun j => hde j ▸ hgrad j⟩

-- The error in the translated flux is Hⱼ = ∑ᵢ (Dʰaⁱʲ) ∂ᵢu. On the cutoff support
-- Y controls both the original gradient and w = Dʰu. The constant below is uniform in h.
private theorem differenced_coercivity (a : Fin n → Fin n → ℝ) (d p H : Fin n → ℝ)
    {z w Y A P J θ : ℝ} (hz : |z| ≤ 1) (hw : |w| ≤ Y) (hA : ∀ i j, |a i j| ≤ A)
    (hP : ∀ i, |p i| ≤ P) (hJ : ∀ i, |H i| ≤ J * Y) (hA₀ : 0 ≤ A) (hP₀ : 0 ≤ P)
    (hJ₀ : 0 ≤ J) (hθ : 0 < θ)
    (hell : θ * ∑ i, (z * d i) ^ 2 ≤ ∑ i, ∑ j, a i j * (z * d i) * (z * d j)) :
    θ / 2 * ∑ i, (z * d i) ^ 2 ≤
      (∑ j, ((∑ i, a i j * d i) + H j) * (z * z * d j + 2 * z * p j * w)) +
        ((n : ℝ) * ((2 * n * A * P + J) ^ 2 / (2 * θ)) + 2 * n * J * P) * Y ^ 2 := by
  let X i := z * d i
  let t i := 2 * ∑ j, a i j * p j
  let l i := t i * w + z * H i
  have hY : 0 ≤ Y := (abs_nonneg w).trans hw
  have ht (i) : |t i| ≤ 2 * n * A * P := by
    have hsum := Finset.abs_sum_le_sum_abs (fun j => a i j * p j) Finset.univ
    have hle : (∑ j, |a i j * p j|) ≤ ∑ _j : Fin n, A * P := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]; exact mul_le_mul (hA i j) (hP j) (abs_nonneg _) hA₀
    change |2 * ∑ j, a i j * p j| ≤ _
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
    linarith
  have hl (i) : |l i| ≤ (2 * n * A * P + J) * Y := by
    change |t i * w + z * H i| ≤ _
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (t i), abs_mul z, add_mul]
    exact add_le_add (mul_le_mul (ht i) hw (abs_nonneg _) (by positivity))
      ((mul_le_mul hz (hJ i) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hrest (j) : -(H j * (2 * z * p j * w)) ≤ 2 * J * P * Y ^ 2 := by
    apply (neg_le_abs _).trans
    simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ (J * Y) * (2 * 1 * P * Y) := by
        exact mul_le_mul (hJ j)
          (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hz (by norm_num)) (hP j)
            (abs_nonneg _) (by norm_num)) hw (abs_nonneg _) (by positivity))
          (by positivity) (mul_nonneg hJ₀ hY)
      _ = _ := by ring
  have hE := absorb_caccioppoli_cross_term (fun i => X i) l 1 hθ hell hl
  have hR := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hrest j)
  simp only [Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hR
  have hbase := squared_cutoff_energy a d p 0 z 0 w 0
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, sub_zero] at hbase
  have hsplit j : ((∑ i, a i j * d i) + H j) * (z * z * d j + 2 * z * p j * w) =
      (∑ i, a i j * d i) * (z * z * d j + 2 * z * p j * w) +
        z * H j * X j + H j * (2 * z * p j * w) := by dsimp [X]; ring
  have hl' i : l i * X i = w * (t i * X i) + z * H i * X i := by dsimp [l]; ring
  simp only [hl', Finset.sum_add_distrib, ← Finset.mul_sum, one_mul, one_pow, mul_one] at hE
  simp only [hsplit, Finset.sum_add_distrib]
  change (∑ j, (∑ i, a i j * d i) * _) = (∑ i, ∑ j, a i j * X i * X j) +
    w * (∑ i, t i * X i) at hbase
  rw [hbase]
  dsimp only [X] at hE ⊢
  have hscale : ((2 * n * A * P + J) * Y) ^ 2 / (2 * θ) =
      ((2 * n * A * P + J) ^ 2 / (2 * θ)) * Y ^ 2 := by ring
  rw [hscale] at hE
  linarith only [hE, hR]

private theorem lpNorm_pair {μ : Measure (E n)} {g v : E n → ℝ} (hg : MemLp g 2 μ)
    (hv : MemLp v 2 μ) : |∫ x, g x * v x ∂μ| ≤ lpNorm g 2 μ * lpNorm v 2 μ := by
  have he : inner ℝ (hg.toLp g) (hv.toLp v) = ∫ x, g x * v x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp, hv.coeFn_toLp] with x hx hy
    simp [hx, hy, mul_comm]
  simpa only [he, Real.norm_eq_abs, Lp.norm_toLp, toReal_eLpNorm] using
    norm_inner_le_norm (𝕜 := ℝ) (hg.toLp g) (hv.toLp v)

private theorem lpNorm_product {μ : Measure (E n)} {a v : E n → ℝ} (ha : MemLp a ∞ μ)
    (hv : MemLp v 2 μ) : lpNorm (a * v) 2 μ ≤ lpNorm a ∞ μ * lpNorm v 2 μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono (ENNReal.mul_ne_top ha.eLpNorm_ne_top hv.eLpNorm_ne_top)
  exact eLpNorm_smul_le_mul_eLpNorm ha.aestronglyMeasurable hv.aestronglyMeasurable

private theorem local_load_norm {μ : Measure (E n)} {b Du : Fin n → E n → ℝ} {c u f : E n → ℝ}
    (hb : ∀ i, MemLp (b i) ∞ μ) (hc : MemLp c ∞ μ) (hu : MemLp u 2 μ) (hf : MemLp f 2 μ)
    (hDu : ∀ i, MemLp (Du i) 2 μ) {A M : ℝ} (hfM : lpNorm f 2 μ ≤ M) (huM : lpNorm u 2 μ ≤ M)
    (hdM : ∀ i, lpNorm (Du i) 2 μ ≤ A * M) :
    lpNorm (f - lowerOrder b Du c u) 2 μ ≤
      (1 + (∑ i, lpNorm (b i) ∞ μ) * A + lpNorm c ∞ μ) * M := by
  let B i := b i * Du i
  have hB i : MemLp (B i) 2 μ := (hb i).mul (hDu i)
  have hL : lowerOrder b Du c u = (∑ i, B i) + c * u := by ext x; simp [lowerOrder, B]
  have hS := lpNorm_sum_le (s := Finset.univ) (fun i _ => hB i) (by norm_num)
  have hBd : ∀ i, lpNorm (B i) 2 μ ≤ lpNorm (b i) ∞ μ * (A * M) := fun i =>
    (lpNorm_product (hb i) (hDu i)).trans (mul_le_mul_of_nonneg_left (hdM i) lpNorm_nonneg)
  have hs := hS.trans (Finset.sum_le_sum (fun i _ => hBd i))
  rw [← Finset.sum_mul] at hs
  have hcu := (lpNorm_product hc hu).trans (mul_le_mul_of_nonneg_left huM lpNorm_nonneg)
  rw [hL]
  refine (lpNorm_sub_le hf (by norm_num)).trans ?_
  have hl := (lpNorm_add_le' (hc.mul hu : MemLp (c * u) 2 μ) (g := c * u)
    (f := ∑ i, B i) (by norm_num)).trans (add_le_add hs hcu)
  nlinarith only [hl, hfM]

private theorem sum_squares_integral {μ : Measure (E n)} {X : Fin n → E n → ℝ}
    (hX : ∀ i, MemLp (X i) 2 μ) :
    (∫ x, ∑ i, X i x ^ 2 ∂μ) = ∑ i, lpNorm (X i) 2 μ ^ 2 := by
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => integral_square (hX i)
  · intro i _
    simp only [sq]; exact (hX i).integrable_mul (hX i)

private theorem energy_absorption {θ G P K Y M : ℝ} (hθ : 0 < θ) (hG : 0 ≤ G) (hP : 0 ≤ P)
    (hK : 0 ≤ K) (hY : 0 ≤ Y) (hM : 0 ≤ M) (x : Fin n → ℝ) (k : Fin n)
    (hen : θ / 2 * ∑ j, x j ^ 2 ≤ G * M * (x k + 2 * P * (Y * M)) + K * (Y * M) ^ 2) :
    ∀ i, x i ≤ Real.sqrt ((4 / θ) * (G ^ 2 / θ + 2 * G * P * Y + K * Y ^ 2)) * M := by
  intro i
  let L := G ^ 2 / θ + 2 * G * P * Y + K * Y ^ 2
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hi j := Finset.single_le_sum (s := Finset.univ) (fun t _ => sq_nonneg (x t))
    (Finset.mem_univ j)
  have hsq : (x i) ^ 2 ≤ ((4 / θ) * L) * M ^ 2 := by
    have haux := sq_nonneg (θ * x k / 2 - G * M)
    have hab : G * M * x k ≤ θ / 4 * x k ^ 2 + (G ^ 2 / θ) * M ^ 2 := by
      apply le_of_mul_le_mul_left (a := θ) _ hθ
      have hd : θ * (G ^ 2 / θ) = G ^ 2 := by field_simp
      nlinarith only [haux, congrArg (· * M ^ 2) hd]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hθ]
    dsimp [L]
    nlinarith only [hen, hab, mul_le_mul_of_nonneg_left (hi i) hθ.le,
      mul_le_mul_of_nonneg_left (hi k) hθ.le]
  have h0 : 0 ≤ (4 / θ) * L := by positivity
  have h' : (x i) ^ 2 ≤ (Real.sqrt ((4 / θ) * L) * M) ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt h0]
  have hnon := mul_nonneg (Real.sqrt_nonneg ((4 / θ) * L)) hM
  change x i ≤ Real.sqrt ((4 / θ) * L) * M
  by_cases hx : 0 ≤ x i
  · exact (sq_le_sq₀ hx hnon).mp h'
  · exact (le_of_not_ge hx).trans hnon

private theorem flux_dq_at {a : Fin n → Fin n → E n → ℝ} {Du : Fin n → E n → ℝ}
    (j k : Fin n) (h : ℝ) {x : E n} (hx : x ∈ U) (hs : x + h • EuclideanSpace.single k 1 ∈ U) :
    dq k h (U.indicator (flux a Du j)) x =
      (∑ i, a i j (x + h • EuclideanSpace.single k 1) * dq k h (U.indicator (Du i)) x) +
      ∑ i, dq k h (a i j) x * Du i x := by
  simp only [dq, Set.indicator_of_mem hx, Set.indicator_of_mem hs, flux, ← Finset.sum_sub_distrib,
    Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem same_integral {O : Set (E n)} (hO : O ⊆ U) {v : E n → ℝ} (hz : ∀ x ∉ O, v x = 0) :
    (∫ x in U, v x) = ∫ x in O, v x := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hz x (fun ho => hx (hO ho))),
    setIntegral_eq_integral_of_forall_compl_eq_zero hz]

private theorem lpNorm_restrict_le {W T : Set (E n)} (hWT : W ⊆ T) {v : E n → ℝ}
    (hv : MemLp v 2 (volume.restrict T)) : lpNorm v 2 (volume.restrict W) ≤
    lpNorm v 2 (volume.restrict T) := ENNReal.toReal_mono hv.eLpNorm_ne_top
      (eLpNorm_mono_measure _ (Measure.restrict_mono hWT le_rfl))

private theorem dq_step {W : Set (E n)} {a : Fin n → Fin n → E n → ℝ} {Du : Fin n → E n → ℝ}
    {u g ζ : E n → ℝ} (hW : IsOpen W) (hWU : W ⊆ U) (hV : IsOpen V) (hVW : V ⊆ W)
    (hζ : IsTestFunctionOn W ζ) (hz : ∀ x, ζ x ∈ Set.Icc 0 1) (hone : ∀ x ∈ V, ζ x = 1)
    (k : Fin n) {h : ℝ} (hne : h ≠ 0) {A P J θ : ℝ} (hA : 0 ≤ A) (hP : 0 ≤ P)
    (hJ : 0 ≤ J) (hθ : 0 < θ) (hA' : ∀ i j x, x ∈ U → |a i j x| ≤ A)
    (hp : ∀ i x, |partialDeriv i ζ x| ≤ P) (hJ' : ∀ x ∈ tsupport ζ, ∀ i j, |dq k h (a i j) x| ≤ J)
    (hshift : ∀ x ∈ tsupport ζ, x + h • EuclideanSpace.single k 1 ∈ U)
    (hell : ∀ x ∈ U, ∀ ξ : Fin n → ℝ, θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a i j x * ξ i * ξ j)
    (hu : MemLp (U.indicator u) 2) (hd : ∀ i, MemLp (U.indicator (Du i)) 2)
    (hdW : ∀ i, MemLp (Du i) 2 (volume.restrict W)) (hg : MemLp g 2 (volume.restrict W))
    (hF : ∀ j, MemLp (U.indicator (flux a Du j)) 2)
    (S G M : ℝ) (hS : 0 ≤ S) (hG : 0 ≤ G) (hM : 0 ≤ M)
    (hDw : ∀ i, lpNorm (Du i) 2 (volume.restrict W) ≤ S * M)
    (hwB : lpNorm (dq k h (U.indicator u)) 2 (volume.restrict W) ≤ S * M)
    (hgB : lpNorm g 2 (volume.restrict W) ≤ G * M)
    (hdata : let w := dq k h (U.indicator u); let v := (ζ * ζ) * w
      let D := cutoffGrad (ζ * ζ) w (fun i => dq k h (U.indicator (Du i)))
      MemLp v 2 ∧ HasCompactSupport v ∧ tsupport (dq k (-h) v) ⊆ W ∧
        (∀ i, MemLp (D i) 2 ∧ IsWeakPartialDerivOn Set.univ i v (D i)) ∧
        (∑ j, ∫ x, dq k h (U.indicator (flux a Du j)) x * D j x) = -∫ x in U, g x * dq k (-h) v x) :
    ∀ i, lpNorm (dq k h (U.indicator (Du i))) 2 (volume.restrict V) ≤
      let K := (n : ℝ) * ((2 * n * A * P + J) ^ 2 / (2 * θ)) + 2 * n * J * P
      let Y := (1 + (n : ℝ)) * S
      Real.sqrt ((4 / θ) * (G ^ 2 / θ + 2 * G * P * Y + K * Y ^ 2)) * M := by
  let μ := (volume : Measure (E n)).restrict W
  let w := dq k h (U.indicator u)
  let v := (ζ * ζ) * w
  let d i := dq k h (U.indicator (Du i))
  let D := cutoffGrad (ζ * ζ) w d
  let X i := ζ * d i
  let F j := dq k h (U.indicator (flux a Du j))
  let Z (x : E n) := |w x| + ∑ i, |Du i x|
  let K := (n : ℝ) * ((2 * n * A * P + J) ^ 2 / (2 * θ)) + 2 * n * J * P
  let Y := (1 + (n : ℝ)) * S
  obtain ⟨hv, hvc, hvs, hD, he⟩ := hdata
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hζm : MemLp ζ ∞ μ := hζ.1.continuous.memLp_of_hasCompactSupport hζ.2.1
  have hX i : MemLp (X i) 2 μ := hζm.mul ((dq_memLp k h (hd i)).restrict W)
  have hw : MemLp w 2 μ := (dq_memLp k h hu).restrict W
  have hAbs i : MemLp (fun x => |Du i x|) 2 μ := (hdW i).norm
  have hSum := memLp_finsetSum Finset.univ (fun i _ => hAbs i)
  have hZ : MemLp Z 2 μ := hw.norm.add hSum
  have hZB : lpNorm Z 2 μ ≤ Y * M := by
    have hsum : lpNorm (∑ i, (fun x => |Du i x|)) 2 μ ≤ ∑ i, lpNorm (Du i) 2 μ :=
      (lpNorm_sum_le (s := Finset.univ) (fun i _ => hAbs i) (by norm_num)).trans_eq
        (Finset.sum_congr rfl (fun i _ => lpNorm_fun_abs (hdW i).aestronglyMeasurable 2))
    have hb := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hDw i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
    have hfun : Z = (fun x => |w x|) + ∑ i, (fun x => |Du i x|) := by ext x; simp [Z]
    rw [hfun]
    refine (lpNorm_add_le (f := fun x => |w x|) hw.norm (by norm_num)).trans ?_
    rw [lpNorm_fun_abs hw.aestronglyMeasurable]; dsimp only [Y]; nlinarith only [hwB, hsum, hb]
  have hD0 j x (hx : x ∉ W) : D j x = 0 := by
    rw [show D j x = _ from square_cutoff_grad (w := w) hζ.1 d j x]
    simp [show ζ x = 0 from image_eq_zero_of_notMem_tsupport (fun h => hx (hζ.2.2 h))]
  have hFw j : MemLp (F j) 2 μ := (dq_memLp k h (hF j)).restrict W
  have h' (j) : (∫ x in W, F j x * D j x) = ∫ x, F j x * D j x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hD0 j x hx, mul_zero]
  have hR : (∫ x, ∑ j, F j x * D j x ∂μ) = -∫ x, g x * dq k (-h) v x ∂μ := by
    rw [integral_finsetSum Finset.univ (f := fun j x => F j x * D j x)
      (fun j _ => (hFw j).integrable_mul ((hD j).1.restrict W))]
    change (∑ j, ∫ x in W, F j x * D j x) = _
    simp only [h']
    refine he.trans (congrArg Neg.neg (same_integral (v := fun x => g x * dq k (-h) v x)
      hWU fun x hx => ?_))
    rw [show dq k (-h) v x = 0 from image_eq_zero_of_notMem_tsupport (fun h => hx (hvs h)),
      mul_zero]
  have hzsq : ∀ᵐ x ∂μ, θ / 2 * (∑ i, X i x ^ 2) ≤ (∑ j, F j x * D j x) + K * Z x ^ 2 := by
    filter_upwards [ae_restrict_mem hW.measurableSet] with x hx
    by_cases hs : x ∈ tsupport ζ
    · let aa i j := a i j (x + h • EuclideanSpace.single k 1)
      let H j := ∑ i, dq k h (a i j) x * Du i x
      have hH j : |H j| ≤ J * Z x := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          _ ≤ ∑ i, J * |Du i x| := Finset.sum_le_sum fun i _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hJ' x hs i j) (abs_nonneg _)
          _ ≤ J * Z x := by
            rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left
              (le_add_of_nonneg_left (abs_nonneg _)) hJ
      have hwZ : |w x| ≤ Z x := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg _)
      have hF' j : F j x = (∑ i, aa i j * d i x) + H j := flux_dq_at j k h (hWU hx) (hshift x hs)
      simp only [hF', show ∀ j, D j x = _ from fun j => square_cutoff_grad (w := w) hζ.1 d j x]
      simpa only [X, Pi.mul_apply, K, sq] using differenced_coercivity (z := ζ x) aa
        (fun i => d i x)
        (fun i => partialDeriv i ζ x) H
        (by simpa [abs_of_nonneg (hz x).1] using (hz x).2) hwZ
        (fun i j => hA' i j _ (hshift x hs)) (fun i => hp i x) hH hA hP hJ hθ
        (hell _ (hshift x hs) _)
    · have hz0 := image_eq_zero_of_notMem_tsupport hs
      have hDj j : D j x = 0 := by simp [D, square_cutoff_grad hζ.1, hz0]
      simp [X, hz0, hDj, mul_nonneg hK (sq_nonneg (Z x))]
  have hE : θ / 2 * (∑ i, lpNorm (X i) 2 μ ^ 2) ≤
      (-(∫ x, g x * dq k (-h) v x ∂μ)) + K * lpNorm Z 2 μ ^ 2 := by
    have hint := integral_mono_ae (μ := μ) (f := fun x => θ / 2 * (∑ i, X i x ^ 2))
      (g := fun x => (∑ j, F j x * D j x) + K * Z x ^ 2)
    have hxs (i) : Integrable (fun x => X i x ^ 2) μ := by
      simp only [sq]; exact (hX i).integrable_mul (hX i)
    have hzs : Integrable (fun x => Z x ^ 2) μ := by simp only [sq]; exact hZ.integrable_mul hZ
    have hr j : Integrable (fun x => F j x * D j x) μ :=
      (hFw j).integrable_mul ((hD j).1.restrict W)
    have HH := hint ((integrable_finsetSum _ (fun i _ => hxs i)).const_mul _)
      ((integrable_finsetSum _ (fun j _ => hr j)).add (hzs.const_mul K)) hzsq
    rw [integral_add (integrable_finsetSum _ (fun j _ => hr j)) (hzs.const_mul K),
      integral_const_mul, integral_const_mul, hR, sum_squares_integral hX, integral_square hZ] at HH
    simpa only [toReal_eLpNorm] using HH
  have hDom : lpNorm (D k) 2 μ ≤ lpNorm (X k) 2 μ + 2 * P * lpNorm Z 2 μ := by
    let B (x : E n) := |X k x| + (2 * P) * Z x
    have hB : MemLp B 2 μ := (hX k).norm.add (hZ.const_mul _)
    have hh : lpNorm (D k) 2 μ ≤ lpNorm B 2 μ := by
      apply lpNorm_mono_real hB
      intro x
      rw [show D k x = _ from square_cutoff_grad (w := w) hζ.1 d k x, Real.norm_eq_abs]
      apply (abs_add_le _ _).trans
      have hz1 : |ζ x| ≤ 1 := by simpa [abs_of_nonneg (hz x).1] using (hz x).2
      have hwZ : |w x| ≤ Z x := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg _)
      change _ ≤ |ζ x * d k x| + _
      apply add_le_add
      · rw [sq, mul_assoc, abs_mul (ζ x)]; exact mul_le_of_le_one_left (abs_nonneg _) hz1
      · simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        calc
          _ ≤ 2 * 1 * P * Z x := mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left hz1 (by norm_num)) (hp k x)
              (abs_nonneg _) (by norm_num)) hwZ (abs_nonneg _) (by positivity)
          _ = _ := by ring
    refine hh.trans ?_
    have hl := lpNorm_add_le (g := (2 * P) • Z) (hX k).norm (by norm_num : (1:ℝ≥0∞) ≤ 2)
    rw [lpNorm_norm (hX k).aestronglyMeasurable, lpNorm_const_smul, coe_nnNorm,
      Real.norm_of_nonneg (mul_nonneg (by norm_num) hP)] at hl
    exact hl
  have hback : lpNorm (dq k (-h) v) 2 μ ≤ lpNorm (D k) 2 μ := by
    have h₁ : Integrable v := (integrableOn_iff_integrable_of_support_subset
      (subset_tsupport v)).mp ((hv.locallyIntegrable (by norm_num)).integrableOn_isCompact hvc)
    have hh := forward_bound hW h₁ hv (hD k).1 k (hD k).2 (neg_ne_zero.mpr hne)
      (fun _ _ _ _ => Set.mem_univ _)
    have hi : W.indicator (D k) = D k := by
      ext x; by_cases hx : x ∈ W <;> simp [hx, hD0]
    refine hh.trans_eq ?_
    change (eLpNorm (D k) 2 volume).toReal = (eLpNorm (D k) 2 (volume.restrict W)).toReal
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hW.measurableSet.nullMeasurableSet, hi]
  have hpair := (neg_le_abs _).trans (lpNorm_pair hg ((dq_memLp k (-h) hv).restrict W))
  have hqb := (hback.trans hDom).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hZB (mul_nonneg (by norm_num) hP)))
  have hB := hE.trans (add_le_add
    (hpair.trans (mul_le_mul hgB hqb lpNorm_nonneg (mul_nonneg hG hM)))
    (mul_le_mul_of_nonneg_left ((sq_le_sq₀ lpNorm_nonneg (mul_nonneg hY hM)).mpr hZB) hK))
  intro i
  have heq : d i =ᵐ[volume.restrict V] X i := by
    filter_upwards [ae_restrict_mem hV.measurableSet] with x hx; simp [X, hone x hx]
  change (eLpNorm (d i) 2 (volume.restrict V)).toReal ≤ _
  rw [eLpNorm_congr_ae heq]
  exact (lpNorm_restrict_le hVW (hX i)).trans
    (energy_absorption hθ hG hP hK hY hM (fun j => lpNorm (X j) 2 μ) k hB i)

private theorem interior {U V : Set (E n)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (a : Fin n → Fin n → E n → ℝ) (b : Fin n → E n → ℝ) (c : E n → ℝ)
    (haC : ∀ i j, ContDiffOn ℝ 1 (a i j) U) (haB : ∀ i j, ∃ M, ∀ x ∈ U, |a i j x| ≤ M)
    (hb : ∀ i, MemLp (b i) ∞ (volume.restrict U)) (hc : MemLp c ∞ (volume.restrict U))
    {θ : ℝ} (hθ : 0 < θ)
    (hell : ∀ x ∈ U, ∀ ξ : Fin n → ℝ, θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a i j x * ξ i * ξ j)
    (hV : IsOpen V) (hVc : IsCompact (closure V)) (hVU : closure V ⊆ U) :
    ∃ C : ℝ, ∀ u f : E n → ℝ, MemLp f 2 (volume.restrict U) → IsWeakSolutionOn U a b c f u →
      ∃ Du : Fin n → E n → ℝ, ∃ D2u : Fin n → Fin n → E n → ℝ,
        (∀ i, MemLp (Du i) 2 (volume.restrict V) ∧ IsWeakPartialDerivOn V i u (Du i)) ∧
        (∀ i j, MemLp (D2u i j) 2 (volume.restrict V) ∧
          IsWeakPartialDerivOn V j (Du i) (D2u i j)) ∧
        eLpNorm u 2 (volume.restrict V) + ∑ i, eLpNorm (Du i) 2 (volume.restrict V) +
            ∑ i, ∑ j, eLpNorm (D2u i j) 2 (volume.restrict V) ≤
          ENNReal.ofReal C *
            (eLpNorm f 2 (volume.restrict U) + eLpNorm u 2 (volume.restrict U)) := by
  obtain ⟨W, hW, hVW, hWc, hWU⟩ := cutoff_neighborhood hVc hU hVU
  obtain ⟨T, hT, hWT, hTc, hTU⟩ := cutoff_neighborhood hWc hU hWU
  obtain ⟨ζ, hζ, hz, hone⟩ := exists_unit_cutoff hVc hW hVW
  obtain ⟨χ, hχ, hχz, hχone⟩ := exists_unit_cutoff hTc hU hTU
  have hVW' : V ⊆ W := subset_closure.trans hVW
  have hWT' : W ⊆ T := subset_closure.trans hWT
  have hTU' : T ⊆ U := subset_closure.trans hTU
  have hWU' := hWT'.trans hTU'
  have hVU' := hVW'.trans hWU'
  choose m hm using haB
  let A := ∑ i, ∑ j, |m i j|
  have hA₀ : 0 ≤ A := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hA i j x (hx : x ∈ U) : |a i j x| ≤ A := (hm i j x hx).trans ((le_abs_self _).trans
    ((Finset.single_le_sum (fun t _ => abs_nonneg (m i t)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun t _ => Finset.sum_nonneg fun s _ => abs_nonneg (m t s))
        (Finset.mem_univ i))))
  have ha i j : MemLp (a i j) ∞ (volume.restrict U) := memLp_top_of_bound
    ((haC i j).continuousOn.aestronglyMeasurable hU.measurableSet) A
    ((ae_restrict_mem hU.measurableSet).mono (fun x hx => hA i j x hx))
  obtain ⟨S, hS⟩ := caccioppoli hU hT hTU' ha hb hc hθ hell hχ hχz
    (fun x hx => hχone x (subset_closure hx))
  have hζU : IsTestFunctionOn U ζ := ⟨hζ.1, hζ.2.1, hζ.2.2.trans hWU'⟩
  obtain ⟨δ₁, hδ₁, htest⟩ := difference_test_data hU hζU
  obtain ⟨δ₂, hδ₂, J', hJ'⟩ := local_coefficient_dq hζ.2.1 hU hζU.2.2 haC
  obtain ⟨δ₃, hδ₃, hth⟩ := hζ.2.1.isCompact.exists_cthickening_subset_open hW hζ.2.2
  obtain ⟨δ₄, hδ₄, hshift⟩ := uniform_shifts hWc hT hWT
  let δ := min (min δ₁ δ₂) (min δ₃ δ₄)
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄)
  let r (m : ℕ) := δ * (1 / ((m : ℝ) + 1))
  have hr m : 0 < r m := by dsimp [r]; positivity
  have hrle m : |r m| ≤ δ := by
    rw [abs_of_pos (hr m)]
    apply mul_le_of_le_one_right hδ.le
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hlim : Tendsto r atTop (𝓝 0) := by
    simpa [r] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
  let μ := (volume : Measure (E n)).restrict W
  have hmU : μ ≤ volume.restrict U := Measure.restrict_mono hWU' le_rfl
  let G := 1 + (∑ i, lpNorm (b i) ∞ μ) * S + lpNorm c ∞ μ
  let J := |J'|
  choose p hp using fun i : Fin n =>
    (hζ.2.1.fderiv_apply ℝ (EuclideanSpace.single i 1)).exists_bound_of_continuous
      ((hζ.1.continuous_fderiv (by simp)).clm_apply continuous_const)
  let P := ∑ i, |p i|
  have hP : ∀ i x, |partialDeriv i ζ x| ≤ P := fun i x => (hp i x).trans ((le_abs_self _).trans
    (Finset.single_le_sum (fun j _ => abs_nonneg (p j)) (Finset.mem_univ i)))
  let K := (n : ℝ) * ((2 * n * A * P + J) ^ 2 / (2 * θ)) + 2 * n * J * P
  let Y := (1 + (n : ℝ)) * S
  let B := Real.sqrt ((4 / θ) * (G ^ 2 / θ + 2 * G * P * Y + K * Y ^ 2))
  refine ⟨((1 + n * S + n * n * B.toNNReal : ℝ≥0) : ℝ), fun u f hf ⟨hu, Du, hDu, he⟩ => ?_⟩
  let M := eLpNorm f 2 (volume.restrict U) + eLpNorm u 2 (volume.restrict U)
  have hM : M ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hu.eLpNorm_ne_top⟩
  have hD := hS u f Du hu hf hDu he
  have hDT i : lpNorm (Du i) 2 (volume.restrict T) ≤ S * M.toReal := by
    change (eLpNorm (Du i) 2 (volume.restrict T)).toReal ≤ _
    simpa using ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hM) (hD i)
  have hDW i := (lpNorm_restrict_le hWT' ((hDu i).1.mono_measure
    (Measure.restrict_mono hTU' le_rfl))).trans (hDT i)
  have hfM : lpNorm f 2 μ ≤ M.toReal := (lpNorm_restrict_le hWU' hf).trans
    (ENNReal.toReal_mono hM (le_add_right le_rfl))
  have huM : lpNorm u 2 μ ≤ M.toReal := (lpNorm_restrict_le hWU' hu).trans
    (ENNReal.toReal_mono hM (le_add_left le_rfl))
  have hDw i := (hDu i).1.mono_measure hmU
  have hbW i := (hb i).mono_measure hmU
  have hG := local_load_norm hbW (hc.mono_measure hmU) (hu.mono_measure hmU)
    (hf.mono_measure hmU) hDw hfM huM hDW
  have hi {v : E n → ℝ} (hv : MemLp v 2 (volume.restrict U)) : MemLp (U.indicator v) 2 :=
    (memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet).2 hv
  have hB k m : ∀ i, lpNorm (dq k (r m) (U.indicator (Du i))) 2 (volume.restrict V) ≤
      B * M.toReal := by
    obtain ⟨hv, hcompact, hgrad⟩ := htest u Du hu hDu k (r m)
      ((hrle m).trans ((min_le_left _ _).trans (min_le_left _ _)))
    let w := dq k (r m) (U.indicator u)
    let v := (ζ * ζ) * w
    have hvc : tsupport v ⊆ tsupport ζ := tsupport_mul_subset_left.trans tsupport_mul_subset_left
    have hsmall : |r m| ≤ δ₃ := (hrle m).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hvs : tsupport (dq k (-(r m)) v) ⊆ W := by
      refine (dq_support k _).trans ((Metric.cthickening_subset_of_subset _ hvc).trans ?_)
      rw [abs_neg]; exact (Metric.cthickening_mono hsmall _).trans hth
    have hsb : ∀ t ∈ Set.uIcc 0 (r m), ∀ x ∈ W, x + t • EuclideanSpace.single k 1 ∈ T := by
      rw [Set.uIcc_of_le (hr m).le]
      intro t ht x hx
      apply hshift x (subset_closure hx) k t
      rw [abs_of_nonneg ht.1]
      exact ht.2.trans ((le_abs_self _).trans ((hrle m).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
    have hwB := (local_forward_bound hW hT hU hUb hTU' hu ((hDu k).1.mono_measure
      (Measure.restrict_mono hTU' le_rfl)) k (hDu k).2 (hr m).ne' hsb).trans (hDT k)
    exact dq_step hW hWU' hV hVW' hζ hz (fun x hx => hone x (subset_closure hx)) k (hr m).ne'
      hA₀ (Finset.sum_nonneg fun i _ => abs_nonneg (p i)) (abs_nonneg J') hθ hA hP
      (fun x hx i j => (hJ' x hx k i j _ ((hrle m).trans ((min_le_left _ _).trans
        (min_le_right _ _)))).trans (le_abs_self _))
      (fun x hx => hTU' (hsb _ Set.right_mem_uIcc x (hζ.2.2 hx))) hell (hi hu)
      (fun i => hi (hDu i).1) hDw ((hf.mono_measure hmU).sub
        (lowerOrder_memLp hbW (hc.mono_measure hmU) (hu.mono_measure hmU) hDw))
      (fun j => hi (flux_memLp ha (fun i => (hDu i).1) j)) S G M.toReal S.coe_nonneg
      (add_nonneg (add_nonneg zero_le_one (mul_nonneg
        (Finset.sum_nonneg fun i _ => lpNorm_nonneg) S.coe_nonneg)) lpNorm_nonneg)
      ENNReal.toReal_nonneg hDW hwB hG
      ⟨hv, hcompact, hvs, hgrad, differenced_weak_equation hU ha hb hc hu hf
        (fun i => (hDu i).1) he hv (fun j => (hgrad j).1) hcompact
        (fun j => (hgrad j).2) k _ (hvs.trans hWU')⟩
  obtain ⟨D2, hD1, hD2, hest⟩ := interior_estimate_of_dq_estimates hU hUb hV hVU' hDu hlim
    (fun m => (hr m).ne') hM (le_add_left le_rfl) S B.toNNReal
    (fun i => (eLpNorm_mono_measure _ (Measure.restrict_mono (hVW'.trans hWT') le_rfl)).trans
      (hD i))
    (fun i j m => by
      have hh := ENNReal.ofReal_le_ofReal (hB j m i)
      rw [ofReal_lpNorm ((dq_memLp j _ (hi (hDu i).1)).restrict V),
        ENNReal.ofReal_mul (show 0 ≤ B from Real.sqrt_nonneg _), ENNReal.ofReal_toReal hM] at hh
      exact hh)
  exact ⟨Du, D2, hD1, hD2, by simpa only [ENNReal.ofReal_coe_nnreal] using hest⟩

/-- **Interior `H²` regularity.** Let `U ⊆ ℝⁿ` be bounded and open, and let the coefficients
satisfy `aⁱʲ ∈ C¹(U)` and bounded on `U`, `bⁱ, c ∈ L^∞(U)`, and uniform ellipticity
`θ |ξ|² ≤ ∑ aⁱʲ(x) ξᵢ ξⱼ` on `U` with `θ > 0`. For every open `V` with `closure V` compact and
contained in `U` (`V ⊂⊂ U`) there is a constant `C` such that every weak solution `u ∈ H¹(U)` of
`L u = f` with `f ∈ L²(U)` has weak derivatives up to order two on `V` in `L²(V)`, and
`‖u‖_{L²(V)} + ∑ᵢ ‖∂ᵢ u‖_{L²(V)} + ∑ᵢⱼ ‖∂ⱼ ∂ᵢ u‖_{L²(V)} ≤ C (‖f‖_{L²(U)} + ‖u‖_{L²(U)})`.

This is Theorem 6.3.1 of P. Howard, MATH 612 slides *Interior H² regularity* (Texas A&M, 2020),
the interior `H²`-regularity theorem of §6.3.1 of Evans, *Partial Differential Equations*,
2nd ed. (cited through the slides). Here `C` is chosen before `u` and `f`, so it depends only on
`U`, `V` and the coefficients, as in the source. The left side is a norm equivalent to the
`H²(V)` norm, and `u ∈ H²_loc(U)` is the conclusion for all such `V`. Ellipticity is assumed at
every point of `U` rather than almost everywhere, which is equivalent for continuous
coefficients. The estimate is derived here without assuming symmetry of the matrix `a`. -/
public theorem interior_H2_regularity {n : ℕ} {U V : Set (E n)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (a : Fin n → Fin n → E n → ℝ) (b : Fin n → E n → ℝ)
    (c : E n → ℝ)
    (ha_C1 : ∀ i j, ContDiffOn ℝ 1 (a i j) U) (ha_bdd : ∀ i j, ∃ M, ∀ x ∈ U, |a i j x| ≤ M)
    (hb : ∀ i, MemLp (b i) ∞ (volume.restrict U)) (hc : MemLp c ∞ (volume.restrict U))
    {θ : ℝ} (hθ : 0 < θ)
    (hell : ∀ x ∈ U, ∀ ξ : Fin n → ℝ, θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a i j x * ξ i * ξ j)
    (hV : IsOpen V) (hVc : IsCompact (closure V)) (hVU : closure V ⊆ U) :
    ∃ C : ℝ, ∀ u f : E n → ℝ, MemLp f 2 (volume.restrict U) → IsWeakSolutionOn U a b c f u →
      ∃ Du : Fin n → E n → ℝ, ∃ D2u : Fin n → Fin n → E n → ℝ,
        (∀ i, MemLp (Du i) 2 (volume.restrict V) ∧ IsWeakPartialDerivOn V i u (Du i)) ∧
        (∀ i j, MemLp (D2u i j) 2 (volume.restrict V) ∧
          IsWeakPartialDerivOn V j (Du i) (D2u i j)) ∧
        eLpNorm u 2 (volume.restrict V) + ∑ i, eLpNorm (Du i) 2 (volume.restrict V) +
            ∑ i, ∑ j, eLpNorm (D2u i j) 2 (volume.restrict V) ≤
          ENNReal.ofReal C * (eLpNorm f 2 (volume.restrict U) + eLpNorm u 2 (volume.restrict U)) :=
  interior hU hUb a b c ha_C1 ha_bdd hb hc hθ hell hV hVc hVU

end MathlibExt.Analysis.PDE.EllipticRegularityWanted
