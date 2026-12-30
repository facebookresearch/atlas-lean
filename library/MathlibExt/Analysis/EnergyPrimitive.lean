/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.Linarith

/-! # Energy of a primitive under a bounded symmetric operator -/

namespace MathlibExt.Analysis.SymmetricEnergy

open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {X Y : ℝ → E} {T : ℝ}
local notation "τ" => volume.restrict (Ioo 0 T)

/-- On `[0,T]`, `T > 0`, a real Hilbert-space path whose increments are given by integrating
`Y ∈ L¹(0,T)` has derivative `Y` almost everywhere in the open interval. -/
public lemma derivative_of_increments (hT : 0 < T) (hy : IntegrableOn Y (Ioo 0 T))
    (hx : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, X t - X s = ∫ r in s..t, Y r) :
    ∀ᵐ t ∂τ, HasDerivAt X (Y t) t := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hy
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [hi.ae_hasDerivAt_integral] with t ht ht'
  have hm : t ∈ uIcc 0 T := by rw [uIcc_of_le hT.le]; exact Ioo_subset_Icc_self ht'
  refine ((ht hm 0 left_mem_uIcc).add_const (X 0)).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht'.1 ht'.2] with s hs
  exact sub_eq_iff_eq_add.mp (hx 0 (left_mem_Icc.mpr hT.le) s hs)

private lemma abs_cont_of_bound {f g : ℝ → ℝ} (hg : AbsolutelyContinuousOnInterval g 0 T)
    (he : ∀ s ∈ uIcc 0 T, ∀ t ∈ uIcc 0 T, dist (f s) (f t) ≤ dist (g s) (g t)) :
    AbsolutelyContinuousOnInterval f 0 T := by
  rw [absolutelyContinuousOnInterval_iff] at hg ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hg ε hε
  refine ⟨δ, hδ, fun u hu hlen => lt_of_le_of_lt (Finset.sum_le_sum fun i hi => ?_) (h u hu hlen)⟩
  exact he _ (hu.1 i hi).1 _ (hu.1 i hi).2

omit [CompleteSpace E] in
private lemma energy_lipschitz (B : E →L[ℝ] E) (hs : ∀ x y, ⟪B x, y⟫ = ⟪B y, x⟫)
    {x y : E} {M : ℝ} (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) :
    |⟪B x, x⟫ - ⟪B y, y⟫| ≤ (2 * ‖B‖ * M) * ‖x - y‖ := by
  have he : ⟪B x, x⟫ - ⟪B y, y⟫ = ⟪B (x + y), x - y⟫ := by
    rw [map_add, inner_add_left, inner_sub_right, inner_sub_right, hs x y]
    ring
  rw [he]
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine (B.le_opNorm _).trans ?_
  rw [mul_comm 2, mul_assoc, two_mul]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hx hy)) (norm_nonneg _)

omit [CompleteSpace E] in
private lemma energy_ac (hT : 0 < T) (hX : ContinuousOn X (Icc 0 T))
    (hy : IntegrableOn Y (Ioo 0 T))
    (hx : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, X t - X s = ∫ r in s..t, Y r)
    (B : E →L[ℝ] E) (hs : ∀ x y, ⟪B x, y⟫ = ⟪B y, x⟫) :
    AbsolutelyContinuousOnInterval (fun t => ⟪B (X t), X t⟫) 0 T := by
  obtain ⟨M, hm⟩ := isCompact_Icc.exists_bound_of_continuousOn hX
  have hM := (norm_nonneg _).trans (hm 0 (left_mem_Icc.mpr hT.le))
  let c := 2 * ‖B‖ * M
  have hc : 0 ≤ c := by unfold c; positivity
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hy
  have hj := hi.norm.const_mul c
  refine abs_cont_of_bound (hj.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc) ?_
  rw [uIcc_of_le hT.le]
  intro s hs' t ht
  have hu {r : ℝ} (hr : r ∈ Icc 0 T) : uIcc 0 r ⊆ uIcc 0 T := by
    rw [uIcc_of_le hr.1, uIcc_of_le hT.le]; exact Icc_subset_Icc_right hr.2
  rw [Real.dist_eq, Real.dist_eq, intervalIntegral.integral_interval_sub_left
    (hj.mono_set (hu hs')) (hj.mono_set (hu ht)), intervalIntegral.integral_const_mul,
    abs_mul, abs_of_nonneg hc]
  refine (energy_lipschitz B hs (hm _ hs') (hm _ ht)).trans ?_
  rw [hx t ht s hs']
  exact mul_le_mul_of_nonneg_left intervalIntegral.norm_integral_le_abs_integral_norm hc

/-- For `T > 0` let a continuous real Hilbert-space path `X` on `[0,T]` have increments
given by integrating `Y ∈ L¹(0,T)`. For each bounded symmetric operator `B`, the increment
of `⟪B X,X⟫` from zero to any `t ∈ [0,T]` is the integral of `2⟪B X,Y⟫`. -/
public theorem bounded_energy (hT : 0 < T) (hX : ContinuousOn X (Icc 0 T))
    (hy : IntegrableOn Y (Ioo 0 T))
    (hx : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, X t - X s = ∫ r in s..t, Y r)
    (B : E →L[ℝ] E) (hs : ∀ x y, ⟪B x, y⟫ = ⟪B y, x⟫)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ⟪B (X t), X t⟫ - ⟪B (X 0), X 0⟫ = ∫ r in Ioo 0 t, 2 * ⟪B (X r), Y r⟫ := by
  have ha := (energy_ac hT hX hy hx B hs).mono (show uIcc 0 t ⊆ uIcc 0 T by
    rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht.2)
  rw [← ha.integral_deriv_eq_sub, intervalIntegral.integral_of_le ht.1,
    integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  have hd := ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl)
    (derivative_of_increments hT hy hx)
  filter_upwards [hd] with r hr
  have hb : HasDerivAt (fun x => B (X x)) (B (Y r)) r :=
    B.hasFDerivAt.comp_hasDerivAt r hr
  rw [(hb.inner ℝ hr).deriv, hs (Y r) (X r), two_mul]

end MathlibExt.Analysis.SymmetricEnergy
