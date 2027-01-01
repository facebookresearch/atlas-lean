/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.InwardCover
import MathlibExt.Analysis.PDE.InteriorH2Regularity
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Smooth approximation up to the boundary

On a smooth bounded domain, the value and all first weak partial derivatives in L² can
be approximated simultaneously in L² by restrictions of smooth compactly supported functions
and their classical partial derivatives. Translations into the domain allow mollification
without differentiating the zero extension across the boundary.
-/

open Set Filter Topology Metric MeasureTheory
open ContinuousLinearMap (lsmul)
open scoped Convolution ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted

namespace MathlibExt.Analysis.PDE.NeumannCylinder.IsSmoothBoundedDomain

variable {n : ℕ} {U : Set (E n)}

/-- A smooth bounded domain in Euclidean space is open, by applying
`isOpen_lt` to its defining function and the zero function. -/
public theorem isOpen (hU : IsSmoothBoundedDomain U) : IsOpen U := by
  obtain ⟨ρ, hρ, rfl, _⟩ := hU.exists_definingFunction
  exact isOpen_lt hρ.continuous continuous_const

private noncomputable def smooth (U : Set (E n)) (B : ContDiffBump (0 : E n))
    (w : E n) (u : E n → ℝ) (x : E n) : ℝ :=
  (B.normed volume ⋆[lsmul ℝ ℝ] U.indicator u) (x + B.rOut • w)

variable {u g : E n → ℝ} {B : ContDiffBump (0 : E n)}

private theorem smooth_test (hU : IsSmoothBoundedDomain U)
    (hu : MemLp u 2 (volume.restrict U)) (B : ContDiffBump (0 : E n)) (w : E n) :
    IsTestFunctionOn univ (smooth U B w u) := by
  have h := (memLp_indicator_iff_restrict hU.isOpen.measurableSet.nullMeasurableSet).mpr hu
  have hc : HasCompactSupport (U.indicator u) :=
    hU.isBounded.isCompact_closure.of_isClosed_subset (isClosed_tsupport _)
      (closure_mono support_indicator_subset)
  have hk := B.hasCompactSupport_normed (μ := volume)
  exact ⟨(hk.contDiff_convolution_left (lsmul ℝ ℝ) B.contDiff_normed
    (h.locallyIntegrable (by norm_num))).comp (contDiff_id.add contDiff_const),
    (hk.convolution (lsmul ℝ ℝ) hc).comp_homeomorph (Homeomorph.addRight _), subset_univ _⟩

private theorem smooth_tendsto (hU : IsSmoothBoundedDomain U)
    (hu : MemLp u 2 (volume.restrict U)) {b : ℕ → ContDiffBump (0 : E n)}
    (hr : Tendsto (fun j => (b j).rOut) atTop (𝓝 0)) (hb : ∀ j, (b j).rOut ≤ 2 * (b j).rIn)
    (w : E n) :
    Tendsto (fun j => eLpNorm (smooth U (b j) w u - u) 2 (volume.restrict U)) atTop (𝓝 0) := by
  have h := (memLp_indicator_iff_restrict hU.isOpen.measurableSet.nullMeasurableSet).mpr hu
  let f (j : ℕ) := (b j).normed volume ⋆[lsmul ℝ ℝ] U.indicator u
  have hf (j) : MemLp (f j) 2 := by
    have H := smooth_test hU hu (b j) 0
    simpa [show smooth U (b j) 0 u = f j by ext; simp [smooth, f]] using
      H.1.continuous.memLp_of_hasCompactSupport
        (μ := volume) (p := 2) H.2.1
  have hf' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf _ h).mpr (mollify_tendsto hr hb h)
  let a (t : ℝ) : C(E n, E n) := ⟨fun x => x + t • w, by fun_prop⟩
  have ha : Continuous a := ContinuousMap.continuous_of_continuous_uncurry a (by
    change Continuous (fun p : ℝ × E n => p.2 + p.1 • w)
    fun_prop)
  have mp (t : ℝ) : MeasurePreserving (a t) volume volume :=
    measurePreserving_add_right volume _
  have hall := hf'.compMeasurePreservingLp ((ha.tendsto 0).comp hr)
    (fun j => mp (b j).rOut) (mp 0) (by norm_num)
  have h0 : Lp.compMeasurePreserving (a 0) (mp 0) (h.toLp _) = h.toLp _ := by
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving _ (mp 0)).trans
      (EventuallyEq.of_eq (by ext x; simp [a]))
  rw [h0] at hall
  have hlim := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun j => smooth U (b j) w u) (fun j => (hf j).comp_measurePreserving (mp (b j).rOut))
    _ h).mp hall
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) (fun j => ?_)
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (eLpNorm_mono_measure _ Measure.restrict_le_self)
  filter_upwards [ae_restrict_mem hU.isOpen.measurableSet] with x hx
  simp [hx]

private theorem smooth_partial (hU : IsSmoothBoundedDomain U)
    (hu : MemLp u 2 (volume.restrict U)) (i : Fin n) (hw : IsWeakPartialDerivOn U i u g)
    {x w : E n} (hin : ∀ v ∈ closedBall w 1, x + B.rOut • v ∈ U) :
    partialDeriv i (smooth U B w u) x = smooth U B w g x := by
  let K := B.normed volume
  let y := x + B.rOut • w
  let e : E n := EuclideanSpace.single i 1
  have hs : ContDiff ℝ ∞ K := B.contDiff_normed
  have hc : HasCompactSupport K := B.hasCompactSupport_normed
  have hswap (z : E n → ℝ) :
      smooth U B w z = (U.indicator z ⋆[lsmul ℝ ℝ] K) ∘ (fun a => a + B.rOut • w) := by
    ext a
    rw [smooth, Function.comp_apply, convolution_lsmul_swap, convolution_lsmul]
    simp only [K, smul_eq_mul, mul_comm (B.normed volume _) _]
  let ψ (a : E n) := K (y - a)
  have hψ : IsTestFunctionOn U ψ := by
    refine ⟨hs.comp (contDiff_const.sub contDiff_id),
      hc.comp_homeomorph (Homeomorph.subLeft y), ?_⟩
    intro a ha
    have hm : y - a ∈ tsupport K := tsupport_comp_subset_preimage K
      (continuous_const.sub continuous_id) ha
    rw [show K = B.normed volume from rfl, B.tsupport_normed_eq, mem_closedBall_zero_iff] at hm
    have hp := B.rOut_pos
    have ha' : w - B.rOut⁻¹ • (y - a) ∈ closedBall w 1 := by
      rw [mem_closedBall, dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul,
        Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hp, mul_one]
      exact hm
    have he : x + B.rOut • (w - B.rOut⁻¹ • (y - a)) = a := by
      rw [smul_sub, smul_inv_smul₀ hp.ne']
      unfold y
      abel
    exact he ▸ hin _ ha'
  have hD (a) : partialDeriv i ψ a = -fderiv ℝ K (y - a) e := by
    have hsub := (hasFDerivAt_const (𝕜 := ℝ) y a).fun_sub (hasFDerivAt_id a)
    have he := ((hs.differentiable (by simp) _).hasFDerivAt.comp a hsub).fderiv
    change fderiv ℝ (K ∘ fun z => y - z) a e = _
    simpa using congrArg (fun T : E n →L[ℝ] ℝ => T e) he
  have h := (memLp_indicator_iff_restrict hU.isOpen.measurableSet.nullMeasurableSet).mpr hu
  have hl := h.locallyIntegrable (by norm_num)
  have ht := (hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hl (hs.of_le (by simp)) y).comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).add_const (B.rOut • w))
  simp only [id_eq] at ht
  rw [hswap, partialDeriv, ht.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, convolution_precompR_apply _ hl (hc.fderiv ℝ)
      (hs.continuous_fderiv (by simp)) y, hswap, Function.comp_apply,
    convolution_lsmul, convolution_lsmul]
  have hh := hw ψ hψ
  simp only [hD, mul_neg, integral_neg, neg_inj] at hh
  simp only [smul_eq_mul]
  rw [← integral_indicator hU.isOpen.measurableSet,
    ← integral_indicator hU.isOpen.measurableSet] at hh
  simp only [indicator_mul_left] at hh
  exact hh

private theorem patched_tendsto {ι : Type} [Fintype ι] (φ : ι → E n → ℝ)
    (hφ : ∀ i, MemLp (φ i) ∞ (volume.restrict U)) {f : ι → ℕ → E n → ℝ}
    (hf : ∀ i, Tendsto (fun k => eLpNorm (f i k) 2 (volume.restrict U)) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (∑ i, φ i * f i k) 2 (volume.restrict U)) atTop (𝓝 0) := by
  have hh (i) : Tendsto
      (fun k => eLpNorm (φ i) ∞ (volume.restrict U) * eLpNorm (f i k) 2 (volume.restrict U))
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (hf i) (Or.inr (hφ i).eLpNorm_ne_top)
  have ht := tendsto_finsetSum Finset.univ (fun i _ => hh i)
  simp only [Finset.sum_const_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) (fun k => (eLpNorm_sum_le (by norm_num)).trans ?_)
  exact Finset.sum_le_sum fun i _ =>
    eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos (φ := φ i) (f := f i k) 2 (by norm_num)

/-- **Smooth approximation on a smooth bounded domain.** For a real L² function `u` on a
smooth bounded domain `U ⊆ ℝⁿ` with first weak partials `gᵢ ∈ L²(U)`, there is a sequence
of smooth compactly supported functions on ℝⁿ converging to `u` in L² on `U`, whose
classical partial derivatives converge to the respective `gᵢ` in L² on `U`. -/
public theorem exists_smooth_approximation (hU : IsSmoothBoundedDomain U)
    (hu : MemLp u 2 (volume.restrict U)) {G : Fin n → E n → ℝ}
    (hG : ∀ i, MemLp (G i) 2 (volume.restrict U) ∧ IsWeakPartialDerivOn U i u (G i)) :
    ∃ f : ℕ → E n → ℝ, (∀ k, IsTestFunctionOn univ (f k)) ∧
      Tendsto (fun k => eLpNorm (f k - u) 2 (volume.restrict U)) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun k => eLpNorm (partialDeriv i (f k) - G i) 2 (volume.restrict U))
        atTop (𝓝 0) := by
  obtain ⟨ι, _, W, w, d, φ, hd, _, _, hφ, _, hone, hin⟩ := hU.exists_inward_cover
  let r (k : ℕ) := d * (1 / ((k : ℝ) + 1))
  have hr k : 0 < r k := by unfold r; positivity
  let b (k : ℕ) : ContDiffBump (0 : E n) :=
    ⟨r k / 2, r k, half_pos (hr k), half_lt_self (hr k)⟩
  have hr' (k) : (b k).rOut ∈ Ioc (0 : ℝ) d := by
    refine ⟨hr k, mul_le_of_le_one_right hd.le ?_⟩
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hlim : Tendsto (fun k => (b k).rOut) atTop (𝓝 0) := by
    simpa [b, r] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul d
  have hb k : (b k).rOut ≤ 2 * (b k).rIn := by dsimp [b]; linarith
  let S (v : E n → ℝ) (j : ι) (k : ℕ) := smooth U (b k) (w j) v
  let f (k : ℕ) := ∑ j, φ j * S u j k
  let err (v : E n → ℝ) (j : ι) (k : ℕ) := S v j k - v
  have conv {v : E n → ℝ} (hv : MemLp v 2 (volume.restrict U)) (j : ι) :
      Tendsto (fun k => eLpNorm (err v j k) 2 (volume.restrict U)) atTop (𝓝 0) :=
    smooth_tendsto hU hv hlim hb (w j)
  have hc (j k) : ContDiff ℝ ∞ (S u j k) := (smooth_test hU hu (b k) (w j)).1
  have hφ' j : MemLp (φ j) ∞ (volume.restrict U) :=
    (hφ j).1.continuous.memLp_of_hasCompactSupport (hφ j).2.1
  refine ⟨f, fun k => ?_, ?_, fun i => ?_⟩
  · refine ⟨?_, ?_, subset_univ _⟩
    · unfold f
      simp_rw [show (∑ j, φ j * S u j k) = fun x => ∑ j, (φ j * S u j k) x by
        ext; simp]
      exact ContDiff.sum fun j _ => (hφ j).1.mul (hc j k)
    · suffices ∀ s : Finset ι, HasCompactSupport (∑ j ∈ s, φ j * S u j k) from this _
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp [hasCompactSupport_def]
      | @insert j s hj ih =>
        rw [Finset.sum_insert hj]
        exact (hφ j).2.1.mul_right.add ih
  · refine (patched_tendsto φ hφ' (conv hu)).congr' (.of_forall fun k => eLpNorm_congr_ae ?_)
    filter_upwards [ae_restrict_mem hU.isOpen.measurableSet] with x hx
    simp only [Finset.sum_apply, Pi.mul_apply, err, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hone x (subset_closure hx), one_mul, f]
  · have hD (j) : MemLp (partialDeriv i (φ j)) ∞ (volume.restrict U) := by
      have hd' := ((hφ j).1.continuous_fderiv (by simp)).clm_apply
        (continuous_const (y := EuclideanSpace.single i (1 : ℝ)))
      exact hd'.memLp_of_hasCompactSupport (((hφ j).2.1.fderiv ℝ).comp_left
        (g := fun L : E n →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) rfl)
    have ht := (patched_tendsto φ hφ' (conv (hG i).1)).add
      (patched_tendsto _ hD (conv hu))
    rw [zero_add] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => bot_le) (fun k => ?_)
    refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (eLpNorm_add_le (by norm_num))
    filter_upwards [ae_restrict_mem hU.isOpen.measurableSet] with x hx
    have hdφ j := (hφ j).1.differentiable (by simp) x
    have hdS j := (hc j k).differentiable (by simp) x
    have hz : ∑ j, partialDeriv i (φ j) x = 0 := by
      have he : (∑ j, φ j) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        filter_upwards [hU.isOpen.mem_nhds hx] with a ha
        simpa only [Finset.sum_apply] using hone a (subset_closure ha)
      have hd0 := he.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_sum (fun j _ => hdφ j), fderiv_const_apply] at hd0
      simpa [partialDeriv, sum_apply] using
        congrArg (fun L : E n →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hd0
    have hprod (j) : partialDeriv i (φ j * S u j k) x =
        φ j x * S (G i) j k x + partialDeriv i (φ j) x * S u j k x := by
      have he : φ j x * partialDeriv i (S u j k) x = φ j x * S (G i) j k x := by
        by_cases hj : φ j x = 0
        · simp [hj]
        have hxj := (hφ j).2.2 (subset_tsupport _ hj)
        exact congrArg (φ j x * ·)
          (smooth_partial hU hu i (hG i).2 (hin j x ⟨hxj, hx⟩ _ (hr' k)))
      rw [← he]
      simp only [partialDeriv, fderiv_mul (hdφ j) (hdS j), add_apply,
        smul_apply, smul_eq_mul, mul_comm (S u j k x)]
    have hdf : partialDeriv i (f k) x = ∑ j, partialDeriv i (φ j * S u j k) x := by
      simp only [partialDeriv, f, fderiv_sum (fun j _ => (hdφ j).mul (hdS j)),
        sum_apply]
    simp only [Pi.sub_apply, hdf, hprod, Pi.add_apply, Finset.sum_apply, Pi.mul_apply, err,
      mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      hone x (subset_closure hx), hz, one_mul, zero_mul]
    ring

end MathlibExt.Analysis.PDE.NeumannCylinder.IsSmoothBoundedDomain
