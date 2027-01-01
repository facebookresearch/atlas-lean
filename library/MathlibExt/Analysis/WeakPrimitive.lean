/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FunctionSpaces.SobolevInterval1D
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.Linarith

/-! # Integrating a weak derivative on an interval

Every test of integral zero is the derivative of a test on the same interval. Thus the
weak derivative determines the function almost everywhere up to a constant.
-/

namespace MathlibExt.Analysis.WeakPrimitive

open MeasureTheory Set Filter
open scoped ContDiff
open WantedExt.Biology.Epidemiology.SISRecruitmentFreeBoundaryWanted (IsWeakDeriv1D)

variable {T : ℝ} {u g : ℝ → ℝ}

private lemma primitive_test (hT : 0 < T) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioo 0 T) (hi : ∫ x, f x = 0) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ tsupport F ⊆ Ioo 0 T ∧ deriv F = f := by
  let K := insert (T / 2) (tsupport f)
  have hK : IsCompact K := hc.insert _
  have hKT : K ⊆ Ioo 0 T := insert_subset (by constructor <;> linarith) hs
  obtain ⟨a, ha⟩ := hK.exists_isLeast (insert_nonempty _ _)
  obtain ⟨b, hb⟩ := hK.exists_isGreatest (insert_nonempty _ _)
  have ha₀ := (hKT ha.1).1
  have hbT := (hKT hb.1).2
  let F t := ∫ x in 0..t, f x
  have hD (t : ℝ) : HasDerivAt F (f t) t :=
    (hf.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hd : deriv F = f := funext fun t => (hD t).deriv
  have hsub : tsupport F ⊆ Icc a b := by
    apply closure_minimal _ isClosed_Icc
    intro t ht
    have hne : (∫ x in 0..t, f x) ≠ 0 := ht
    constructor
    · by_contra! h
      apply hne
      have he : EqOn f 0 (uIcc 0 t) := by
        intro x hx
        have hx' : x < a := hx.2.trans_lt (max_lt ha₀ h)
        exact image_eq_zero_of_notMem_tsupport fun hx =>
          hx'.not_ge (ha.2 (mem_insert_of_mem _ hx))
      rw [intervalIntegral.integral_congr he]
      simp
    · by_contra! h
      apply hne
      rw [intervalIntegral.integral_eq_integral_of_support_subset, hi]
      intro x hx
      have hx' := subset_tsupport f hx
      exact ⟨(hs hx').1, (hb.2 (mem_insert_of_mem _ hx')).trans h.le⟩
  refine ⟨F, contDiff_infty_iff_deriv.mpr ⟨fun t => (hD t).differentiableAt, ?_⟩,
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsub, ?_, hd⟩
  · rwa [hd]
  · exact hsub.trans (Icc_subset_Ioo ha₀ hbT)

private lemma test_mul (hu : IntegrableOn u (Ioo 0 T)) (hg : Continuous g) :
    IntegrableOn (fun t => u t * g t) (Ioo 0 T) :=
  hu.mul_continuousOn_of_subset hg.continuousOn measurableSet_Ioo isCompact_Icc Ioo_subset_Icc_self

private lemma ae_const (hT : 0 < T) (hu : IntegrableOn u (Ioo 0 T))
    (hz : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Ioo 0 T →
      (∫ x, f x) = 0 → ∫ x in Ioo 0 T, u x * f x = 0) :
    ∃ c : ℝ, u =ᵐ[volume.restrict (Ioo 0 T)] fun _ => c := by
  let b : ContDiffBump (T / 2) := ⟨T / 6, T / 3, by positivity, by linarith⟩
  let B := b.normed volume
  have hb : ContDiff ℝ ∞ B := b.contDiff_normed
  have hs : tsupport B ⊆ Ioo 0 T := by
    rw [show tsupport B = _ from b.tsupport_normed_eq]
    intro x hx
    change dist x (T / 2) ≤ T / 3 at hx
    rw [Real.dist_eq, abs_le] at hx
    constructor <;> linarith [hx.1, hx.2]
  let c := ∫ x in Ioo 0 T, u x * B x
  have huc : IntegrableOn (fun x => u x - c) (Ioo 0 T) := hu.sub (integrable_const c)
  suffices H : ∀ᵐ x ∂volume.restrict (Ioo 0 T), x ∈ Ioo 0 T → u x - c = 0 by
    exact ⟨c, (H.and (ae_restrict_mem measurableSet_Ioo)).mono fun _ h =>
      sub_eq_zero.mp (h.1 h.2)⟩
  apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (huc.integrable.locallyIntegrable.locallyIntegrableOn _)
  intro f hf hc hfT
  let k := ∫ x, f x
  let q x := f x - k * B x
  have hq : tsupport q ⊆ tsupport f ∪ tsupport B :=
    (tsupport_sub f (fun x => k * B x)).trans (union_subset_union_right _ tsupport_mul_subset_right)
  have hq0 : (∫ x, q x) = 0 := by
    dsimp only [q, B]
    rw [integral_sub (hf.continuous.integrable_of_hasCompactSupport hc)
      (b.integrable_normed.const_mul _), integral_const_mul, b.integral_normed, mul_one, sub_self]
  have e := hz q (hf.sub (contDiff_const.mul hb))
    ((hc.union b.hasCompactSupport_normed).of_isClosed_subset (isClosed_tsupport _) hq)
    (hq.trans (union_subset hfT hs)) hq0
  have hfi := hf.continuous.integrable_of_hasCompactSupport hc (μ := volume)
  have hk : (∫ x in Ioo 0 T, f x) = k := setIntegral_eq_integral_of_forall_compl_eq_zero
    fun _ hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hfT h))
  have hu' := test_mul hu hf.continuous
  simp only [q, mul_sub, mul_left_comm (u _) k, integral_sub hu'
    ((test_mul hu hb.continuous).integrable.const_mul k), integral_const_mul] at e
  simp only [smul_eq_mul, mul_sub, mul_comm (f _) (u _),
    integral_sub hu' (hfi.restrict.mul_const c), integral_mul_const, hk]
  exact e

/-- On `(0,T)` with `0 < T`, an integrable real function with integrable weak derivative
`g` agrees almost everywhere with a constant plus the integral of `g` from zero. -/
public theorem ae_primitive (hT : 0 < T) (hu : IntegrableOn u (Ioo 0 T))
    (hg : IntegrableOn g (Ioo 0 T)) (hw : IsWeakDeriv1D T u g) :
    ∃ c : ℝ, u =ᵐ[volume.restrict (Ioo 0 T)] fun t => c + ∫ r in 0..t, g r := by
  let P t := ∫ r in 0..t, g r
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hg
  have hp : AbsolutelyContinuousOnInterval P 0 T :=
    hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hpc := hp.continuousOn
  rw [uIcc_of_le hT.le] at hpc
  have hpi : IntegrableOn P (Ioo 0 T) :=
    (hpc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hd : deriv P =ᵐ[volume.restrict (Ioo 0 T)] g := by
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [hi.ae_hasDerivAt_integral] with x hx h
    exact (hx (by rw [uIcc_of_le hT.le]; exact Ioo_subset_Icc_self h) 0 left_mem_uIcc).deriv
  suffices ∃ c : ℝ, (u - P) =ᵐ[volume.restrict (Ioo 0 T)] fun _ => c by
    obtain ⟨c, hc⟩ := this
    exact ⟨c, hc.mono fun _ h => sub_eq_iff_eq_add.mp h⟩
  apply ae_const hT (hu.sub hpi)
  intro f hf hc hs hm
  obtain ⟨F, hF, hFc, hFT, rfl⟩ := primitive_test hT hf hc hs hm
  have hF0 (x : ℝ) (hx : x ∉ Ioo 0 T) : F x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (hFT h)
  have hparts := hp.integral_mul_deriv_eq_deriv_mul
    (hF.of_le (by decide)).contDiffOn.absolutelyContinuousOnInterval
  have he : (∫ t in Ioo 0 T, deriv P t * F t) = ∫ t in Ioo 0 T, g t * F t :=
    integral_congr_ae (hd.mul (EventuallyEq.refl _ F))
  simp only [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo,
    hF0 0 (by simp), hF0 T (by simp), mul_zero, sub_self, zero_sub, he] at hparts
  simp only [Pi.sub_apply, sub_mul, integral_sub (test_mul hu hf.continuous)
    (test_mul hpi hf.continuous), hw F hF hFc hFT, hparts, sub_self]

/-- For a continuous real function on `[0,T]`, `T > 0`, the integral of its integrable
weak derivative on `(0,T)` recovers every increment, including at the endpoints. -/
public theorem sub_eq_integral (hT : 0 < T) (hu : ContinuousOn u (Icc 0 T))
    (hg : IntegrableOn g (Ioo 0 T)) (hw : IsWeakDeriv1D T u g)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) : u t - u s = ∫ r in s..t, g r := by
  obtain ⟨c, hc⟩ := ae_primitive hT
    ((hu.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self) hg hw
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hg
  have hp := (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).continuousOn
  rw [uIcc_of_le hT.le] at hp
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hc
  have he := Measure.eqOn_Icc_of_ae_eq (μ := volume) hT.ne hc hu (continuousOn_const.add hp)
  rw [he ht, he hs, add_sub_add_left_eq_sub]
  have hi' := hi.mono_set (show uIcc 0 s ⊆ uIcc 0 T by
    rw [uIcc_of_le hs.1, uIcc_of_le hT.le]; exact Icc_subset_Icc_right hs.2)
  have hi'' := hi.mono_set (show uIcc s t ⊆ uIcc 0 T by
    rw [uIcc_of_le hT.le]; exact uIcc_subset_Icc hs ht)
  exact sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals hi' hi'').symm

end MathlibExt.Analysis.WeakPrimitive
