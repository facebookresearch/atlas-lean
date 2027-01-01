/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.CahnHilliardEarlyStates
public import MathlibExt.MeasureTheory.L2Slices
public import MathlibExt.Analysis.WeakPrimitive
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Time increments of the tumour fields in `L²`

Apply the one-dimensional weak fundamental theorem after pairing with a spatial test.
The fundamental lemma in space then identifies the increment of the entire slice.
-/

namespace Domains.Biology.CancerGenomics.CahnHilliardEarlyStates

open MeasureTheory L2Slices Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open WantedExt.Biology.Epidemiology.SISRecruitmentFreeBoundaryWanted (IsWeakDeriv1D)

variable {n : ℕ} {Ω : Set (E n)} {u g : ℝ → E n → ℝ} {T s t : ℝ}

local notation "ν" => volume.restrict Ω
local notation "τ" => volume.restrict (Ioo 0 T)
local notation "H" => Lp ℝ 2 ν

/-- By `Measure.prod_restrict` and `Measure.volume_eq_prod`, `MemL2Q` gives square
integrability with respect to the product of the time and space restrictions. -/
public theorem MemL2Q.prod (hu : MemL2Q Ω T u) :
    MemLp (Function.uncurry u) 2 (Measure.prod τ ν) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact hu

/-- Every `IsL2Continuous` field gives a continuous path of `L²(Ω)` classes on `[0,T]`. -/
public theorem IsL2Continuous.continuousOn_pack (hu : IsL2Continuous Ω T u) :
    ContinuousOn (fun t => pack ν (u t)) (Icc 0 T) := by
  intro t ht
  obtain ⟨h, hl⟩ := hu t ht
  change Tendsto (fun s => pack ν (u s)) (𝓝[Icc 0 T] t) (𝓝 (pack ν (u t)))
  rw [pack_eq h, Lp.tendsto_Lp_iff_tendsto_eLpNorm]
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hu' := (hu s hs).1
  rw [pack_eq hu']
  exact eLpNorm_congr_ae (hu'.coeFn_toLp.symm.sub (EventuallyEq.refl _ _))

/-- On an open set, a real `L²` class orthogonal to every smooth compactly supported
spatial test is zero. -/
public lemma eq_zero_of_inner_test (ho : IsOpen Ω) {w : H}
    (h : ∀ ζ, IsTestFunctionOn Ω ζ → ⟪pack ν ζ, w⟫ = 0) : w = 0 := by
  have hw := ((Lp.memLp w).locallyIntegrable (by norm_num)).locallyIntegrableOn Ω
  have hz : ∀ᵐ x ∂ν, x ∈ Ω → w x = 0 := by
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero hw
    intro ζ hζ hc hs
    have hm : MemLp ζ 2 ν := hζ.continuous.memLp_of_hasCompactSupport hc
    rw [show (fun x => ζ x • w x) = fun x => ζ x * w x from rfl,
      ← inner_pack hm (Lp.memLp w), pack_eq (Lp.memLp w), Lp.toLp_coeFn]
    exact h ζ ⟨hζ, hc, hs⟩
  apply Lp.ext
  filter_upwards [hz, ae_restrict_mem ho.measurableSet, Lp.coeFn_zero ℝ 2 ν] with x hx hΩ h0
  exact (hx hΩ).trans h0.symm

private lemma test_time (hu : IsL2Continuous Ω T u) (hg : MemL2Q Ω T g)
    (hw : ∀ θ, IsTimeTest T θ → ∀ ζ, IsTestFunctionOn Ω ζ →
      ∫ t in Ioo 0 T, deriv θ t * ∫ x in Ω, u t x * ζ x =
        -∫ t in Ioo 0 T, θ t * ∫ x in Ω, g t x * ζ x)
    {ζ : E n → ℝ} (hζ : IsTestFunctionOn Ω ζ) :
    IsWeakDeriv1D T (fun t => ⟪pack ν ζ, pack ν (u t)⟫) (fun t => ⟪pack ν ζ, pack ν (g t)⟫) := by
  intro θ hθ hc hs
  have hm : MemLp ζ 2 ν := hζ.1.continuous.memLp_of_hasCompactSupport hζ.2.1
  refine Eq.trans ?_ ((hw θ ⟨hθ, hc, hs⟩ ζ hζ).trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [real_inner_comm, inner_pack (hu t (Ioo_subset_Icc_self ht)).1 hm, mul_comm]
  · congr 1
    apply integral_congr_ae
    filter_upwards [ae_mem hg.prod] with t ht
    rw [real_inner_comm, inner_pack ht hm, mul_comm]

/-- For a field continuous in `L²` on `[0,T]` with an `L²` weak time derivative, on an
open set with `T > 0`, there is a square-integrable `L²`-valued path whose integrals give
all increments of the field, including at both endpoints. -/
public theorem HasL2TimeDeriv.exists_path (hg : HasL2TimeDeriv Ω T u) (ho : IsOpen Ω)
    (hT : 0 < T) (hu : IsL2Continuous Ω T u) :
    ∃ v : ℝ → H, MemLp v 2 τ ∧ ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      pack ν (u t) - pack ν (u s) = ∫ r in s..t, v r := by
  obtain ⟨g, hg, hw⟩ := hg
  let v r := pack ν (g r)
  have hv : MemLp v 2 τ := mem_pack hg.prod
  refine ⟨v, hv, fun s hs t ht => sub_eq_zero.mp (eq_zero_of_inner_test ho ?_)⟩
  intro ζ hζ
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr
    (hv.integrable (by norm_num))
  have hv' : IntervalIntegrable v volume s t := hi.mono_set (by
    rw [uIcc_of_le hT.le]; exact uIcc_subset_Icc hs ht)
  have h := MathlibExt.Analysis.WeakPrimitive.sub_eq_integral hT
    (continuousOn_const.inner hu.continuousOn_pack)
    ((hv.const_inner (𝕜 := ℝ) (pack ν ζ)).integrable (by norm_num))
    (test_time hu hg hw hζ) hs ht
  rw [inner_sub_right, inner_sub_right, h, sub_eq_zero]
  exact (innerSL ℝ (pack ν ζ)).intervalIntegral_comp_comm hv'

private lemma norm_integral_le {v : ℝ → H} (hv : MemLp v 2 τ)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ‖∫ r in s..t, v r‖ ≤ (eLpNorm v 2 τ).toReal * Real.sqrt |t - s| := by
  have hm : volume.restrict (uIoc s t) ≤ τ := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact Measure.restrict_mono (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)) le_rfl
  have hv' := (hv.mono_measure hm).aestronglyMeasurable
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  rw [integral_norm_eq_lintegral_eNorm hv', ← eLpNorm_one_eq_lintegral_eNorm hv']
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2) hv'
  rw [Measure.restrict_apply_univ, Real.volume_uIoc,
    show (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = 1 / 2 by norm_num] at h
  have hn := h.trans (mul_le_mul_of_nonneg_right (eLpNorm_mono_measure v hm) bot_le)
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top hv.eLpNorm_ne_top (by finiteness)) hn
  rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (abs_nonneg _),
    ← Real.sqrt_eq_rpow] at he

/-- On an open set and `[0,T]` with `T > 0`, a field continuous in `L²` with an `L²`
weak time derivative has an `L²` modulus bounded by a constant times `√|t-s|`. -/
public theorem HasL2TimeDeriv.modulus (hg : HasL2TimeDeriv Ω T u) (ho : IsOpen Ω)
    (hT : 0 < T) (hu : IsL2Continuous Ω T u) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T,
      (eLpNorm (u t - u s) 2 ν).toReal ≤ D * Real.sqrt |t - s| := by
  obtain ⟨v, hv, h⟩ := hg.exists_path ho hT hu
  refine ⟨(eLpNorm v 2 τ).toReal, ENNReal.toReal_nonneg, fun t ht s hs => ?_⟩
  have hts := h s hs t ht
  have hu₁ := (hu t ht).1
  have hu₂ := (hu s hs).1
  rw [pack_eq hu₁, pack_eq hu₂, ← MemLp.toLp_sub] at hts
  rw [← Lp.norm_toLp _ (hu₁.sub hu₂), hts]
  exact norm_integral_le hv hs ht

end Domains.Biology.CancerGenomics.CahnHilliardEarlyStates
