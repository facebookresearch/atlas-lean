/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.FiniteIroning
public import MathlibExt.GameTheory.MechanismDesign.ContinuousIroning
import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! # Equality in the ironing inequality holds exactly under pooling

The ironing inequality says that a monotone allocation earns at most its ironed virtual surplus
as virtual surplus, with equality when the allocation pools wherever ironing is strict
(`FiniteValuePrior.AreIronedVirtualValues.sum_rawSlope_eq` for finite priors,
`IsIronedVirtualValue.integral_virtualValue_mul_eq` for densities). This file proves the
other direction, that equality forces pooling, so equality holds exactly under pooling, and
otherwise the inequality is strict.

* **Finite priors.** For a monotone allocation, the virtual surplus equals the ironed virtual
  surplus if and only if the allocation does not change across any interior knot where the least
  concave majorant lies strictly above the revenue curve. Summation by parts writes the
  difference as a sum of nonnegative terms, each the gap at a knot times the allocation's
  increment there, so a zero sum forces every term to vanish.
* **Densities.** For an allocation nondecreasing on `[0, h]`, the expected virtual surplus equals
  the expected ironed virtual surplus if and only if the allocation is locally constant, relative
  to `[0, h]`, at every point of `[0, h]` where the tail inequality of the ironed value is
  strict. The tail gap is continuous and nonnegative, so it stays above half its value near a
  point of strict gap. If the allocation rose from `Q s` to `Q t` there, every level between them
  would have its layer cut in `[s, t]`, and the layer-cake identity
  `IsIronedVirtualValue.integral_sub_eq_layer` would give a positive difference.

## References

* R. B. Myerson, "Optimal auction design", *Math. Oper. Res.* 6(1) (1981), 58–73, §6: the
  pooling equality (6.13), obtained from the integration by parts (6.9), here in tail-quantile
  form. The converse direction, that equality forces pooling, is not stated there; it is proved
  here from the same identity.
-/

namespace MathlibExt.GameTheory.MechanismDesign.SingleParameter

open Set MeasureTheory

/-! ### Finite priors -/

namespace FiniteValuePrior

variable {n : ℕ} {P : FiniteValuePrior n}

/-- **Equality exactly under pooling, finite priors.** Myerson's pooling equality (1981, (6.13),
discrete form) together with its converse, which is new here. For a monotone allocation, the virtual
surplus equals the ironed virtual surplus if and only if the allocation does not change across any
interior knot where the least concave majorant lies strictly above the revenue curve. -/
theorem AreIronedVirtualValues.sum_rawSlope_eq_iff {bar : Fin (n + 1) → ℝ}
    (h : P.AreIronedVirtualValues bar) {x : Fin (n + 1) → ℝ} (hx : Monotone x) :
    (∑ i, P.mass i * P.rawSlope i * x i = ∑ i, P.mass i * bar i * x i) ↔
      ∀ i : Fin n, P.revenueKnot i.succ.castSucc <
        P.ironingMajorant (P.tailQuantile i.succ.castSucc) → x i.castSucc = x i.succ := by
  refine ⟨?_, h.sum_rawSlope_eq⟩
  intro heq
  obtain ⟨R, C, hR, hC, hbar⟩ := h
  have hsum := hC.sum_slope_sub_sum_rawSlope hR x
  simp only [← hbar] at hsum
  rw [heq, sub_self] at hsum
  let term (i : Fin n) := (C (P.tailQuantile i.succ.castSucc) - P.revenueKnot i.succ.castSucc) *
    (x i.succ - x i.castSucc)
  have hnonneg (i : Fin n) : 0 ≤ term i :=
    mul_nonneg (sub_nonneg.mpr (hC.revenueKnot_le hR _))
      (sub_nonneg.mpr (hx (Fin.castSucc_lt_succ (i := i)).le))
  intro i hi
  have hle : term i ≤ ∑ j, term j :=
    Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i)
  have hzero : term i = 0 := le_antisymm (hle.trans_eq hsum.symm) (hnonneg i)
  have hc := hC.eqOn_ironingMajorant hR (P.tailQuantile_mem_Icc i.succ.castSucc)
  rw [← hc] at hi
  have hd : x i.succ - x i.castSucc = 0 :=
    (mul_eq_zero.mp hzero).resolve_left (sub_pos.mpr hi).ne'
  exact (sub_eq_zero.mp hd).symm

/-- **Strict ironing inequality, finite priors.** If a monotone allocation changes across some
interior knot where the least concave majorant lies strictly above the revenue curve, its virtual
surplus is strictly below its ironed virtual surplus. -/
theorem AreIronedVirtualValues.sum_rawSlope_lt {bar : Fin (n + 1) → ℝ}
    (h : P.AreIronedVirtualValues bar) {x : Fin (n + 1) → ℝ} (hx : Monotone x) (i : Fin n)
    (hgap : P.revenueKnot i.succ.castSucc < P.ironingMajorant (P.tailQuantile i.succ.castSucc))
    (hjump : x i.castSucc ≠ x i.succ) :
    ∑ i, P.mass i * P.rawSlope i * x i < ∑ i, P.mass i * bar i * x i :=
  lt_of_le_of_ne (h.sum_rawSlope_le hx) fun heq ↦ hjump ((h.sum_rawSlope_eq_iff hx).mp heq i hgap)

end FiniteValuePrior

/-! ### Densities -/

/-- For `Q` nondecreasing on `[0, h]`, the layer cut is nondecreasing in the level. -/
theorem monotone_layerCut {Q : ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h) (hQ : MonotoneOn Q (Icc 0 h)) :
    Monotone (layerCut Q h) := by
  intro y y' hyy
  by_contra hlt
  push Not at hlt
  have h1 := layerCut_spec hh hQ y
  have h2 := layerCut_spec hh hQ y'
  obtain ⟨t, ht1, ht2⟩ := exists_between hlt
  have htI : t ∈ Icc 0 h := ⟨h2.1.1.trans ht1.le, ht2.le.trans h1.1.2⟩
  have a := h2.2.1 t htI ht1
  have b := h1.2.2 t htI ht2
  linarith

namespace IsIronedVirtualValue

variable {f bar : ℝ → ℝ} {h : ℝ} {hf : ∫ t in 0..h, f t = 1}

/-- **Pooling is necessary for equality.** The converse of Myerson's pooling equality (1981, (6.13),
tail form), which is new here. If the allocation is nondecreasing on `[0, h]` and its expected
virtual surplus equals its expected ironed virtual surplus, then it is locally constant, relative to
`[0, h]`, at every point of `[0, h]` where the tail inequality of `bar` is strict. -/
theorem locally_constant_of_integral_virtualValue_mul_eq (H : IsIronedVirtualValue f h hf bar)
    {Q : ℝ → ℝ} (hQ : MonotoneOn Q (Icc 0 h))
    (heq : ∫ t in 0..h, virtualValue f 0 h hf t * Q t * f t = ∫ t in 0..h, bar t * Q t * f t)
    {v : ℝ} (hv : v ∈ Icc 0 h)
    (hgap : virtualTail f (virtualValue f 0 h hf) v h < virtualTail f bar v h) :
    ∃ ε > 0, ∀ t ∈ Icc 0 h, |t - v| < ε → Q t = Q v := by
  have hh := H.support_pos.le
  set G : ℝ → ℝ := fun c ↦ ∫ t in c..h, (bar t * f t - virtualValue f 0 h hf t * f t)
    with hGdef
  have hgi : IntervalIntegrable (fun t ↦ bar t * f t - virtualValue f 0 h hf t * f t)
      volume 0 h :=
    H.intervalIntegrable_mul_density.sub
      (intervalIntegrable_virtualValue_mul (hf := hf) hh H.density_pos)
  have hGc : ContinuousOn G (Icc 0 h) := by
    have hi : IntegrableOn (fun t ↦ bar t * f t - virtualValue f 0 h hf t * f t) (uIcc 0 h) := by
      rw [uIcc_of_le hh]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hh).mp hgi
    have := intervalIntegral.continuousOn_primitive_interval_left hi
    rwa [uIcc_of_le hh] at this
  have hGgap : ∀ c ∈ Icc 0 h,
      G c = virtualTail f bar c h - virtualTail f (virtualValue f 0 h hf) c h :=
    fun c hc ↦ H.integral_sub_eq hc
  have hGnn : ∀ c ∈ Icc 0 h, 0 ≤ G c := fun c hc ↦ by
    rw [hGgap c hc]
    exact sub_nonneg.mpr (H.tail_le c hc)
  have hGv : 0 < G v := by
    rw [hGgap v hv]
    exact sub_pos.mpr hgap
  -- Near `v` the tail gap stays above `G v / 2`.
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousWithinAt_iff.1 (hGc v hv) (G v / 2) (half_pos hGv)
  have hbig : ∀ c ∈ Icc 0 h, |c - v| < δ → G v / 2 < G c := by
    intro c hc hcv
    have := hnear hc (by rwa [Real.dist_eq])
    rw [Real.dist_eq, abs_lt] at this
    linarith [this.1]
  -- The level integrand and its integrability.
  set F : ℝ → ℝ := fun y ↦ G (layerCut Q h y) with hFdef
  have hlay : (∫ y in Ioc (Q 0) (Q h), F y) = 0 := by
    have := H.integral_sub_eq_layer hQ
    rw [heq, sub_self] at this
    exact this.symm
  have hcI : ∀ y, layerCut Q h y ∈ Icc 0 h := fun y ↦ (layerCut_spec hh hQ y).1
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hGc
  have hG' : Continuous fun c ↦ G (projIcc 0 h hh c) :=
    hGc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun c ↦ (projIcc 0 h hh c).2
  have hFm : Measurable F := by
    have e : F = fun y ↦ G (projIcc 0 h hh (layerCut Q h y)) := by
      funext y
      change G _ = G _
      rw [projIcc_of_mem hh (hcI y)]
    rw [e]
    exact hG'.measurable.comp (monotone_layerCut hh hQ).measurable
  have hFi : IntegrableOn F (Ioc (Q 0) (Q h)) :=
    Integrable.of_bound hFm.aestronglyMeasurable C (ae_of_all _ fun y ↦ hC _ (hcI y))
  -- Inside the neighbourhood, `Q` cannot rise.
  have hconst : ∀ s ∈ Icc 0 h, ∀ t ∈ Icc 0 h, |s - v| < δ → |t - v| < δ → s ≤ t →
      Q s = Q t := by
    intro s hs t ht hsv htv hst
    refine le_antisymm (hQ hs ht hst) (not_lt.mp fun hlt ↦ ?_)
    have hsub : Ioo (Q s) (Q t) ⊆ Ioc (Q 0) (Q h) := fun y hy ↦
      ⟨(hQ ⟨le_rfl, hh⟩ hs hs.1).trans_lt hy.1, hy.2.le.trans (hQ ht ⟨hh, le_rfl⟩ ht.2)⟩
    have hlow : ∀ y ∈ Ioo (Q s) (Q t), G v / 2 < F y := by
      intro y hy
      obtain ⟨hc, hgt, hle⟩ := layerCut_spec hh hQ y
      have h1 : s ≤ layerCut Q h y :=
        not_lt.mp fun h' ↦ absurd (hgt s hs h') (not_lt.mpr hy.1.le)
      have h2 : layerCut Q h y ≤ t :=
        not_lt.mp fun h' ↦ absurd (hle t ht h') (not_le.mpr hy.2)
      refine hbig _ hc ?_
      rw [abs_lt] at hsv htv ⊢
      constructor <;> linarith [hsv.1, htv.2]
    have hind : IntegrableOn ((Ioo (Q s) (Q t)).indicator fun _ ↦ G v / 2) (Ioc (Q 0) (Q h)) :=
      (integrable_const (G v / 2)).indicator measurableSet_Ioo
    have hmono := setIntegral_mono_on hind hFi measurableSet_Ioc fun y hy ↦ by
      by_cases hy' : y ∈ Ioo (Q s) (Q t)
      · rw [indicator_of_mem hy']
        exact (hlow y hy').le
      · rw [indicator_of_notMem hy']
        exact hGnn _ (hcI y)
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub,
      setIntegral_const, Real.volume_real_Ioo_of_le hlt.le, smul_eq_mul, hlay] at hmono
    nlinarith [mul_pos (sub_pos.mpr hlt) (half_pos hGv)]
  refine ⟨δ, hδ, fun t ht htv ↦ ?_⟩
  have hvv : |v - v| < δ := by simpa using hδ
  rcases le_total t v with h1 | h1
  · exact hconst t ht v hv htv hvv h1
  · exact (hconst v hv t ht hvv htv h1).symm

/-- **Equality exactly under pooling.** Myerson's pooling equality (1981, (6.13), tail form)
together with its converse, which is new here. For an allocation nondecreasing on `[0, h]`, the
expected virtual surplus equals the expected ironed virtual surplus if and only if the allocation is
locally constant, relative to `[0, h]`, at every point of `[0, h]` where the tail inequality of
`bar` is strict. -/
theorem integral_virtualValue_mul_eq_iff (H : IsIronedVirtualValue f h hf bar) {Q : ℝ → ℝ}
    (hQ : MonotoneOn Q (Icc 0 h)) :
    ∫ t in 0..h, virtualValue f 0 h hf t * Q t * f t = ∫ t in 0..h, bar t * Q t * f t ↔
      ∀ v ∈ Icc 0 h, virtualTail f (virtualValue f 0 h hf) v h < virtualTail f bar v h →
        ∃ ε > 0, ∀ t ∈ Icc 0 h, |t - v| < ε → Q t = Q v :=
  ⟨fun heq _ hv hgap ↦ H.locally_constant_of_integral_virtualValue_mul_eq hQ heq hv hgap,
    H.integral_virtualValue_mul_eq hQ⟩

/-- **Strict ironing inequality.** If the allocation is nondecreasing on `[0, h]` but not locally
constant, relative to `[0, h]`, at some point of `[0, h]` where the tail inequality of `bar` is
strict, its expected virtual surplus is strictly below its expected ironed virtual surplus. -/
theorem integral_virtualValue_mul_lt (H : IsIronedVirtualValue f h hf bar) {Q : ℝ → ℝ}
    (hQ : MonotoneOn Q (Icc 0 h)) {v : ℝ} (hv : v ∈ Icc 0 h)
    (hgap : virtualTail f (virtualValue f 0 h hf) v h < virtualTail f bar v h)
    (hjump : ∀ ε > 0, ∃ t ∈ Icc 0 h, |t - v| < ε ∧ Q t ≠ Q v) :
    ∫ t in 0..h, virtualValue f 0 h hf t * Q t * f t < ∫ t in 0..h, bar t * Q t * f t := by
  refine lt_of_le_of_ne (H.integral_virtualValue_mul_le hQ) fun heq ↦ ?_
  obtain ⟨ε, hε, hloc⟩ := H.locally_constant_of_integral_virtualValue_mul_eq hQ heq hv hgap
  obtain ⟨t, ht, htv, hne⟩ := hjump ε hε
  exact hne (hloc t ht htv)

end IsIronedVirtualValue

end MathlibExt.GameTheory.MechanismDesign.SingleParameter
