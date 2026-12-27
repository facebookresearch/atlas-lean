/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-!
# Electrostatic shielding in a conductor

## 1. A strict barrier

At an interior maximum of a potential perturbed by a positive multiple of the squared
norm, all three pure second derivatives of the original potential would be negative.
Their sum is the Laplacian, so harmonicity rules this out.

## 2. The electric field

Apply the boundary bound to both signs of the potential. It is locally constant throughout
the open cavity, even if there is more than one component.

## References

* [R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
  Volume II (Section 5-10)][feynman2010lecturesII].
-/

open InnerProductSpace Set Filter Topology
open scoped RealInnerProductSpace

namespace WantedExt.Physics

private lemma second_nonpos {g d : ℝ → ℝ} {q : ℝ} (hm : IsLocalMax g 0)
    (hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (d t) t) (hq : HasDerivAt d q 0) : q ≤ 0 := by
  by_contra! hq'
  have hzero := hm.hasDerivAt_eq_zero hd.self_of_nhds
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < d t := by
    filter_upwards [hq.tendsto_slope_zero_right.eventually (lt_mem_nhds hq'),
      self_mem_nhdsWithin] with t ht ht'
    have ht0 : 0 < t := ht'
    simp only [zero_add, hzero, sub_zero, smul_eq_mul] at ht
    exact pos_of_mul_pos_right ht (inv_nonneg.mpr ht0.le)
  have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < d t ∧ HasDerivAt g (d t) t ∧ g t ≤ g 0 :=
    hpos.and ((hd.and hm).filter_mono nhdsWithin_le_nhds)
  obtain ⟨b, hb, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hall
  have hder (t : ℝ) (ht : t ∈ Icc 0 b) : HasDerivAt g (d t) t := by
    rcases ht.1.eq_or_lt with rfl | hlt
    · exact hd.self_of_nhds
    · exact (h ⟨hlt, ht.2⟩).2.1
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope g d (show 0 < b from hb)
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => hder t (Ioo_subset_Icc_self ht))
  have hn : d c ≤ 0 := by
    rw [he]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h ⟨hb, le_rfl⟩).2.2)
      (sub_nonneg.mpr (show 0 < b from hb).le)
  exact (h ⟨hc.1, hc.2.le⟩).1.not_ge hn

private abbrev Space := EuclideanSpace ℝ (Fin 3)

private lemma no_max {φ : Space → ℝ} {x : Space} (hφ : HarmonicAt φ x) {a : ℝ} (ha : 0 < a)
    (hm : IsLocalMax (fun y => φ y + a * ‖y‖ ^ 2) x) : False := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have neg (i : Fin 3) : iteratedFDeriv ℝ 2 φ x ![e i, e i] < 0 := by
    let r (t : ℝ) := x + t • e i
    have hr (t : ℝ) : HasDerivAt r (e i) t := by
      simpa [r] using (((hasDerivAt_id' t).smul_const (e i)).const_add x)
    have h0 : r 0 = x := by simp [r]
    let g (t : ℝ) := φ (r t) + a * ‖r t‖ ^ 2
    let d (t : ℝ) := fderiv ℝ φ (r t) (e i) + a * (2 * ⟪r t, e i⟫_ℝ)
    have hmax : IsLocalMax g 0 := by
      rw [← h0] at hm
      exact hm.comp_continuous (hr 0).continuousAt
    have hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (d t) t := by
      have hlim : Tendsto r (𝓝 0) (𝓝 x) := h0 ▸ (hr 0).continuousAt.tendsto
      filter_upwards [hlim.eventually (hφ.1.eventually (by norm_num))] with t ht
      exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hr t)).add
        ((hr t).norm_sq.const_mul a)
    have hf : DifferentiableAt ℝ (fderiv ℝ φ) (r 0) := by
      rw [h0]
      exact (hφ.1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hc := hasDerivAt_const (0 : ℝ) (e i)
    have hq := ((hf.hasFDerivAt.comp_hasDerivAt 0 (hr 0)).clm_apply hc).add
      ((((hr 0).inner ℝ hc).const_mul 2).const_mul a)
    have h := second_nonpos hmax hd hq
    simp only [Function.comp_apply, h0, map_zero, add_zero, inner_zero_right,
      zero_add, real_inner_self_eq_norm_sq, e.norm_eq_one, one_pow, mul_one] at h
    rw [iteratedFDeriv_two_apply]
    change fderiv ℝ (fderiv ℝ φ) x (e i) (e i) < 0
    linarith
  have h := hφ.2.eq_of_nhds
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis φ e] at h
  exact (Finset.sum_neg (fun i _ => neg i) Finset.univ_nonempty).ne h

private lemma boundary_bound {U : Set Space} (hU : IsOpen U) (hne : U.Nonempty)
    (hb : Bornology.IsBounded U) {φ : Space → ℝ} (hc : ContinuousOn φ (closure U))
    (hφ : HarmonicOnNhd φ U) {V : ℝ} (hV : ∀ x ∈ frontier U, φ x ≤ V)
    (x : Space) (hx : x ∈ closure U) : φ x ≤ V := by
  have hk := hb.isCompact_closure
  obtain ⟨B, hB⟩ := hk.bddAbove_image (continuous_norm.pow 2).continuousOn
  have bound (a : ℝ) (ha : 0 < a) : φ x ≤ V + a * B := by
    have hcont : ContinuousOn (fun y => φ y + a * ‖y‖ ^ 2) (closure U) :=
      hc.add (continuousOn_const.mul (continuous_norm.pow 2).continuousOn)
    obtain ⟨y, hy, hm⟩ := hk.exists_isMaxOn hne.closure hcont
    have hw : y ∈ frontier U := by
      rw [hU.frontier_eq]
      exact ⟨hy, fun h => no_max (hφ y h) ha
        (hm.isLocalMax (mem_of_superset (hU.mem_nhds h) subset_closure))⟩
    exact (le_add_of_nonneg_right (mul_nonneg ha.le (sq_nonneg ‖x‖))).trans
      ((hm hx).trans (add_le_add (hV y hw) (mul_le_mul_of_nonneg_left
        (hB (mem_image_of_mem _ hy)) ha.le)))
  have ht : Tendsto (fun a : ℝ => V + a * B) (𝓝[>] 0) (𝓝 (V + 0 * B)) :=
    (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).continuousWithinAt
  simpa using ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun a ha => bound a ha)

/-- Let `U ⊆ ℝ³`, with the Euclidean structure, be a nonempty bounded open set (the cavity), and let
`φ` be continuous on the closure of `U` and harmonic on `U` (`HarmonicOnNhd φ U`, so there is no
charge in the cavity). If `φ = V` is constant on the boundary `frontier U` (the inner surface of a
conductor in electrostatic equilibrium is an equipotential), then `φ = V` on the whole closure of
`U`, and the field `E = -∇φ`, with `∇φ = gradient φ`, vanishes on `U`.

No connectedness of `U` and no regularity of its boundary is needed; the conductor's outer surface
and any external charges enter only through the constant `V`.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Basic Books, 2010, Section 5-10. -/
public theorem electricField_vanishes_in_emptyCavity (U : Set (EuclideanSpace ℝ (Fin 3)))
    (hU : IsOpen U) (hne : U.Nonempty) (hb : Bornology.IsBounded U)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (hc : ContinuousOn φ (closure U))
    (hφ : HarmonicOnNhd φ U) (V : ℝ) (hV : ∀ x ∈ frontier U, φ x = V) :
    (∀ x ∈ closure U, φ x = V) ∧ ∀ x ∈ U, -gradient φ x = 0 := by
  have he (x : Space) (hx : x ∈ closure U) : φ x = V := by
    apply le_antisymm (boundary_bound hU hne hb hc hφ (fun y hy => (hV y hy).le) x hx)
    exact neg_le_neg_iff.mp (boundary_bound hU hne hb hc.neg hφ.neg
      (fun y hy => (congrArg Neg.neg (hV y hy)).le) x hx)
  refine ⟨he, fun x hx => ?_⟩
  have h : φ =ᶠ[𝓝 x] Function.const Space V :=
    (eventually_mem_set.mpr (hU.mem_nhds hx)).mono fun y hy => he y (subset_closure hy)
  rw [h.gradient_eq, gradient_const, neg_zero]

end WantedExt.Physics
