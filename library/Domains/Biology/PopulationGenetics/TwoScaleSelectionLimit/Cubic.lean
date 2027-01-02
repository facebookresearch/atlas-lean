/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.Band

/-!
# Negligible third-order terms

After a displacement enters `(r,2r)`, a final displacement larger than `4r` requires another
increment at least half as large. For a short enough interval its conditional second moment
is too small to offset the negative term in the centered cubic estimate.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal
open WantedExt.Biology.TwoScaleSelectionFlemingViotWanted

noncomputable section

namespace Domains.Biology.PopulationGenetics.TwoScaleSelection

private lemma band_ineq {r x y K : ℝ} (hr : 0 < r) (hx : |x| ≤ K)
    (hy : |y| ∈ Ioo r (2 * r)) :
    |x| ^ 3 - 5 * r * x ^ 2 ≤ (4 * K + r) * (x - y) ^ 2 - r ^ 3 / 2 := by
  have hK := (abs_nonneg x).trans hx
  have hh : r ^ 2 ≤ 2 * x ^ 2 + 2 * (x - y) ^ 2 := by
    have hl := pow_le_pow_left₀ hr.le hy.1.le 2
    rw [sq_abs] at hl
    nlinarith [sq_nonneg (2 * x - y)]
  have hb : |x| ^ 3 ≤ 4 * r * x ^ 2 + 4 * K * (x - y) ^ 2 := by
    rw [pow_succ, sq_abs]
    rcases le_or_gt |x| (4 * r) with h | h
    · linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg x),
        (by positivity : 0 ≤ K * (x - y) ^ 2)]
    · have hxy : |x| ≤ 2 * |x - y| := by
        have h' := abs_sub_le x y 0
        simp only [sub_zero] at h'
        linarith [hy.2]
      have hl := pow_le_pow_left₀ (abs_nonneg x) hxy 2
      rw [sq_abs, mul_pow, sq_abs] at hl
      linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg x),
        mul_le_mul_of_nonneg_left hl hK, (by positivity : 0 ≤ r * x ^ 2)]
  linarith only [hb, mul_le_mul_of_nonneg_left hh hr.le]

variable {μ : Measure CPath} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 (borel CPath)} {F : State → ℝ} (hf : Continuous F)
    (ha : StronglyAdapted ℱ (fun u (p : CPath) => p u)) {C : ℝ} (hC : 0 < C)
    (h₂ : ∀ s t : ℝ≥0, s ≤ t → ∀ A, MeasurableSet[ℱ s] A →
      (∫ p in A, (F (p t) - F (p s)) ^ 2 ∂μ) ≤ C * ((t : ℝ) - s) * μ.real A)

/-- A continuous function of a pair of states is bounded by compactness, so its value on
two time slices under a probability path law is integrable by `Integrable.of_bound`. -/
public lemma pair_integrable {G : State → State → ℝ} (hg : Continuous (Function.uncurry G))
    (s t : ℝ≥0) : Integrable (fun p : CPath => G (p s) (p t)) μ := by
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hm := (ContinuousMap.measurable_eval (Y := State) s).prodMk
    (ContinuousMap.measurable_eval t)
  exact Integrable.of_bound (hg.measurable.comp hm).aestronglyMeasurable K
    (Eventually.of_forall fun p => hK (p s, p t) (mem_univ _))

include hf ha hC h₂

private lemma cubic_bound {K : ℝ} (hk : ∀ x y, |F x - F y| ≤ K) (hK : 0 ≤ K)
    {s t : ℝ≥0} (hst : s ≤ t) {r : ℝ} (hr : 0 < r)
    (hsmall : (4 * K + r) * C * ((t : ℝ) - s) ≤ r ^ 3 / 2) :
    (∫ p, |F (p t) - F (p s)| ^ 3 ∂μ) ≤ 5 * r * C * ((t : ℝ) - s) := by
  let d := fun (u : ℝ≥0) (p : CPath) => F (p t) - F (p u)
  let Z := fun p => |d s p| ^ 3 - 5 * r * d s p ^ 2
  have hi (u) : Integrable (fun p => d u p ^ 2) μ :=
    pair_integrable (G := fun x y => (F y - F x) ^ 2) (by unfold Function.uncurry; fun_prop) u t
  have hj : Integrable (fun p => |d s p| ^ 3) μ :=
    pair_integrable (G := fun x y => |F y - F x| ^ 3) (by unfold Function.uncurry; fun_prop) s t
  have hz : Integrable Z μ := hj.sub ((hi s).const_mul _)
  have htotal : (∫ p, Z p ∂μ) ≤ 0 := by
    refine integral_le_of_band ha hf hst hr hz ?_ ?_
    · intro p hp
      change |d s p| ^ 3 - 5 * r * d s p ^ 2 ≤ 0
      rw [pow_succ, sq_abs, sub_nonpos, mul_comm (5 * r)]
      exact mul_le_mul_of_nonneg_left (hp.trans (by linarith)) (sq_nonneg _)
    intro u hu A hA hb
    have hbound := h₂ u t hu.2 A hA
    have hmono := mul_le_mul_of_nonneg_left
      (sub_le_sub (le_refl (t : ℝ)) (NNReal.coe_le_coe.mpr hu.1))
      (show 0 ≤ (4 * K + r) * C by positivity)
    have hD : (4 * K + r) * C * ((t : ℝ) - u) ≤ r ^ 3 / 2 := hmono.trans hsmall
    refine (setIntegral_mono_on hz.integrableOn
      (g := fun p => (4 * K + r) * d u p ^ 2 - r ^ 3 / 2)
      ((((hi u).const_mul _).sub (integrable_const _)).integrableOn) (ℱ.le _ _ hA) ?_).trans ?_
    · intro p hp
      have h := band_ineq hr (hk (p t) (p s)) (hb p hp)
      rw [sub_sub_sub_cancel_right] at h
      exact h
    rw [integral_sub ((hi u).const_mul _).integrableOn (integrable_const _),
      integral_const_mul, setIntegral_const, smul_eq_mul]
    unfold d
    linarith only [mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 4 * K + r),
      mul_le_mul_of_nonneg_right hD (measureReal_nonneg (μ := μ) (s := A))]
  have hglobal := h₂ s t hst univ MeasurableSet.univ
  rw [setIntegral_univ, probReal_univ, mul_one] at hglobal
  unfold Z at htotal
  rw [integral_sub hj ((hi s).const_mul _), integral_const_mul] at htotal
  unfold d at htotal
  linarith only [htotal, mul_le_mul_of_nonneg_left hglobal (by positivity : 0 ≤ 5 * r)]

/-- Under a probability measure and a filtration adapting the coordinates, if a continuous
state test has conditional second moment of each increment bounded by a positive constant
times elapsed time, its expected absolute cubed increment divided by elapsed time tends
to zero from the right at each nonnegative real time. -/
public theorem cubic_vanish {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun t : ℝ => (∫ p, |F (p t.toNNReal) - F (p s.toNNReal)| ^ 3 ∂μ) / (t - s))
      (𝓝[>] s) (𝓝 0) := by
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  let K := |D| + |D|
  have hk (x y) : |F x - F y| ≤ K := by
    simp only [Real.norm_eq_abs] at hD
    exact (abs_sub _ _).trans (add_le_add ((hD _ (mem_univ _)).trans (le_abs_self D))
      ((hD _ (mem_univ _)).trans (le_abs_self D)))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let r := ε / (10 * C)
  have hr : 0 < r := by unfold r; positivity
  have hlim : Tendsto (fun t => (4 * K + r) * C * (t - s)) (𝓝[>] s) (𝓝 0) := by
    have h : Continuous (fun t => (4 * K + r) * C * (t - s)) := by fun_prop
    simpa using (h.continuousWithinAt (s := Ioi s) (x := s)).tendsto
  filter_upwards [self_mem_nhdsWithin, hlim.eventually_lt_const
    (by positivity : 0 < r ^ 3 / 2)] with t ht hd
  change s < t at ht
  have ht' := hs.trans ht.le
  have he := cubic_bound hf ha hC h₂ hk (by unfold K; positivity) (Real.toNNReal_mono ht.le) hr
    (by rw [Real.coe_toNNReal _ hs, Real.coe_toNNReal _ ht']; exact hd.le)
  rw [Real.coe_toNNReal _ hs, Real.coe_toNNReal _ ht'] at he
  have hdif := sub_pos.mpr ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (integral_nonneg fun _ => by positivity)
    hdif.le), div_lt_iff₀ hdif]
  refine he.trans_lt (mul_lt_mul_of_pos_right ?_ hdif)
  unfold r
  field_simp
  linarith

end Domains.Biology.PopulationGenetics.TwoScaleSelection
