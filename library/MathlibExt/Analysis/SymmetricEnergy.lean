/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.GraphApproximation
public import MathlibExt.Analysis.EnergyPrimitive
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! # The energy identity for symmetric pairs along a path

Approximate the symmetric relation by bounded maps on the ambient Hilbert space. The
derivative of the path belongs almost everywhere to the closed span of its values on
the good set. Convergence against this span suffices for dominated convergence.
-/

namespace MathlibExt.Analysis.SymmetricEnergy

open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {X Y A : ℝ → E} {T : ℝ} {s : Set ℝ}
local notation "τ" => volume.restrict (Ioo 0 T)

private lemma velocity_mem (hT : 0 < T) (hc : ContinuousOn X (Icc 0 T))
    (hd : ∀ᵐ t ∂τ, HasDerivAt X (Y t) t) (hs : ∀ᵐ t ∂τ, t ∈ s) :
    ∀ᵐ t ∂τ, Y t ∈ (Submodule.span ℝ (range fun t : s => X t)).topologicalClosure := by
  let K := (Submodule.span ℝ (range fun t : s => X t)).topologicalClosure
  let : CompleteSpace K := completeSpace_coe_iff_isComplete.mpr
    (Submodule.isClosed_topologicalClosure _).isComplete
  let P := K.starProjection
  have hp : P ∘ X =ᵐ[τ] X := by
    filter_upwards [hs] with t ht
    exact Submodule.starProjection_eq_self_iff.mpr (Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨⟨t, ht⟩, rfl⟩))
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hp
  have he := Measure.eqOn_Icc_of_ae_eq (μ := volume) hT.ne hp (P.continuous.comp_continuousOn hc) hc
  filter_upwards [hd, ae_restrict_mem measurableSet_Ioo] with t ht hm
  have hder : HasDerivAt (P ∘ X) (P (Y t)) t := P.hasFDerivAt.comp_hasDerivAt t ht
  have eq : X =ᶠ[𝓝 t] P ∘ X := eventuallyEq_of_mem (Icc_mem_nhds hm.1 hm.2)
    fun _ h => (he h).symm
  exact Submodule.starProjection_eq_self_iff.mp ((hder.congr_of_eventuallyEq eq).unique ht)

omit [CompleteSpace E] in
private lemma pass_integral (hX : ContinuousOn X (Icc 0 T)) (hy : MemLp Y 2 τ) (ha : MemLp A 2 τ)
    {B : ℕ → E →L[ℝ] E} (hb : ∀ᵐ t ∂τ, ∀ j, ‖B j (X t)‖ ≤ ‖A t‖)
    (hl : ∀ᵐ t ∂τ, Tendsto (fun j => ⟪B j (X t), Y t⟫) atTop (𝓝 ⟪A t, Y t⟫))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Tendsto (fun j => ∫ r in Ioo 0 t, 2 * ⟪B j (X r), Y r⟫) atTop
      (𝓝 (∫ r in Ioo 0 t, 2 * ⟪A r, Y r⟫)) := by
  have hm : volume.restrict (Ioo 0 t) ≤ τ :=
    Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl
  have hu := (hX.mono Ioo_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioo
  refine tendsto_integral_of_dominated_convergence (fun r => 2 * (‖A r‖ * ‖Y r‖))
    (fun j => AEStronglyMeasurable.mono_measure (aestronglyMeasurable_const.mul
      (((B j).continuous.comp_aestronglyMeasurable hu).inner hy.aestronglyMeasurable)) hm)
    (((ha.norm.integrable_mul hy.norm).const_mul _).mono_measure hm) (fun j => ?_) ?_
  · filter_upwards [ae_mono hm hb] with r hr
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hr j) (norm_nonneg _))) zero_le_two
  · filter_upwards [ae_mono hm hl] with r hr using hr.const_mul _

private lemma energy_offset (hT : 0 < T) (hc : ContinuousOn X (Icc 0 T))
    (hy : MemLp Y 2 τ) (ha : MemLp A 2 τ)
    (hx : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, X t - X s = ∫ r in s..t, Y r)
    (hs : ∀ᵐ t ∂τ, t ∈ s) (he : ∀ t ∈ s, ∀ r ∈ s, ⟪A t, X r⟫ = ⟪A r, X t⟫) :
    ∃ c : ℝ, ∀ᵐ t ∂τ, ⟪A t, X t⟫ = (∫ r in Ioo 0 t, 2 * ⟪A r, Y r⟫) + c := by
  obtain ⟨B, hsym, hb, hl⟩ := symmetric_approximation (f := fun t : s => X t)
    (g := fun t : s => A t) (fun i k => he _ i.2 _ k.2)
  have hi := hy.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hm := velocity_mem hT hc (derivative_of_increments hT hi hx) hs
  have hd {r : ℝ} (hr : r ∈ Icc 0 T) := pass_integral hc hy ha (B := B)
    (hs.mono fun t ht j => hb j ⟨t, ht⟩) ((hs.and hm).mono fun t ht => hl ⟨t, ht.1⟩ _ ht.2) hr
  let c t := ⟪A t, X t⟫ - ∫ r in Ioo 0 t, 2 * ⟪A r, Y r⟫
  have htend : ∀ᵐ t ∂τ, Tendsto (fun j => ⟪B j (X 0), X 0⟫) atTop (𝓝 (c t)) := by
    filter_upwards [hs, ae_restrict_mem measurableSet_Ioo] with t ht ht'
    have ht0 := Ioo_subset_Icc_self ht'
    have h := hl ⟨t, ht⟩ (X t) (Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨⟨t, ht⟩, rfl⟩))
    refine (h.sub (hd ht0)).congr fun j => ?_
    rw [← bounded_energy hT hc hi hx (B j) (hsym j) ht0]
    exact sub_sub_cancel _ _
  let : (ae τ).NeBot := ae_neBot.mpr (by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, sub_zero]
    exact (ENNReal.ofReal_pos.mpr hT).ne')
  obtain ⟨t, ht⟩ := htend.exists
  refine ⟨c t, htend.mono fun r hr => ?_⟩
  exact sub_eq_iff_eq_add'.mp (show c r = c t from tendsto_nhds_unique hr ht)

/-- Let `X` be a continuous real Hilbert-space path on `[0,T]`, `T > 0`, with increments
given by integrating a square-integrable `Y`. Suppose `A` is square-integrable on `(0,T)`
and the pairs `(X t,A t)` are symmetric on a set `s` of full measure there. The energy
`⟪A,X⟫` has an absolutely continuous representative on `[0,T]` with derivative `2⟪A,Y⟫`
almost everywhere in `(0,T)`. -/
public theorem energy_identity (hT : 0 < T) (hc : ContinuousOn X (Icc 0 T))
    (hy : MemLp Y 2 τ) (ha : MemLp A 2 τ)
    (hx : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, X t - X s = ∫ r in s..t, Y r)
    (hs : ∀ᵐ t ∂τ, t ∈ s) (he : ∀ t ∈ s, ∀ r ∈ s, ⟪A t, X r⟫ = ⟪A r, X t⟫) :
    ∃ a : ℝ → ℝ, AbsolutelyContinuousOnInterval a 0 T ∧
      ∀ᵐ t ∂τ, a t = ⟪A t, X t⟫ ∧ HasDerivAt a (2 * ⟪A t, Y t⟫) t := by
  obtain ⟨c, h⟩ := energy_offset hT hc hy ha hx hs he
  let g r := 2 * ⟪A r, Y r⟫
  have hi : IntegrableOn g (Ioo 0 T) := by
    apply Integrable.const_mul
    apply (ha.norm.integrable_mul hy.norm).mono'
      (ha.aestronglyMeasurable.inner hy.aestronglyMeasurable)
    exact Eventually.of_forall fun _ => abs_real_inner_le_norm _ _
  have hj := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hi
  have hconst : ContDiffOn ℝ 1 (fun _ : ℝ => c) (uIcc 0 T) := contDiffOn_const
  refine ⟨fun t => (∫ r in 0..t, g r) + c,
    (hj.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).add
      hconst.absolutelyContinuousOnInterval, ?_⟩
  filter_upwards [h, ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hj.ae_hasDerivAt_integral]
    with t ht ht' hder
  constructor
  · rw [intervalIntegral.integral_of_le ht'.1.le, integral_Ioc_eq_integral_Ioo]
    exact ht.symm
  · have hm : t ∈ uIcc 0 T := by rw [uIcc_of_le hT.le]; exact Ioo_subset_Icc_self ht'
    exact (hder hm 0 left_mem_uIcc).add_const c

end MathlibExt.Analysis.SymmetricEnergy
