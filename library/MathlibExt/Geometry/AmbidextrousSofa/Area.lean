/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.AmbidextrousSofa.Motion
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.LinearCombination

/-!
# Area of the symmetric sofa

Along an arc of the graph, the differential of twice the accumulated area minus the
endpoint rectangle is `y dx - x dy`. Pair the inner and outer arcs, then pair complementary
angles. The quadratic terms cancel against the contribution from the central arc.
-/

open Real Set MeasureTheory intervalIntegral

noncomputable section

namespace MovingSofa.Romik.Parameters

variable {h : ℝ → ℝ}

private def primitive (h : ℝ → ℝ) (x : ℝ) := ∫ r in (0 : ℝ)..x, h r

private def W (h x y : ℝ → ℝ) (t : ℝ) := 2 * primitive h (x t) - x t * y t

private lemma continuous_W (hc : Continuous h) {x y : ℝ → ℝ} (cx : Continuous x)
    (cy : Continuous y) : Continuous (W h x y) := by
  have hf : Continuous (primitive h) := continuous_primitive hc.intervalIntegrable 0
  unfold W
  fun_prop

private lemma W_deriv (hc : Continuous h) {x y : ℝ → ℝ} {t u v : ℝ} (he : h (x t) = y t)
    (hx : HasDerivAt x u t) (hy : HasDerivAt y v t) :
    HasDerivAt (W h x y) (y t * u - x t * v) t := by
  have hf := (hc.integral_hasStrictDerivAt 0 (x t)).hasDerivAt.comp t hx
  convert (hf.const_mul 2).fun_sub (hx.fun_mul hy) using 1
  · rfl
  rw [he]; ring

variable (p : Parameters)

private def gap (h : ℝ → ℝ) (t : ℝ) := W h p.U p.V t - W h p.X p.Y t

private lemma continuous_gap (hh : p.Profile h) : Continuous (p.gap h) := by
  obtain ⟨cx, cy⟩ := p.continuous_outer
  exact (continuous_W hh.cont (x := p.U) (y := p.V) (cx.sub continuous_cos)
    (continuous_sin.sub cy)).sub (continuous_W hh.cont cx cy)

private lemma gap_deriv (hh : p.Profile h) {t k : ℝ} (ht : t ∈ Icc p.β (π / 2))
    (hd : p.Tangents t k) :
    HasDerivAt (p.gap h) (1 - p.H t - k + 2 * p.H t * k) t := by
  obtain ⟨hx, hy, hu, hv⟩ := hd
  convert (W_deriv hh.cont (hh.inner t ht) hu hv).fun_sub
    (W_deriv hh.cont (hh.outer t ht) hx hy) using 1
  · rfl
  unfold H U V
  linear_combination (k - 1) * sin_sq_add_cos_sq t

private lemma gap_at_join (hh : p.Profile h) : p.gap h p.b = -p.β / 2 := by
  have hb : p.b ≤ π / 2 := by unfold b; linarith [p.β_pos]
  have hd (t : ℝ) (ht : t ∈ Ioo p.b (π / 2)) : HasDerivAt (p.gap h) (1 / 2) t := by
    have hβ : p.β < p.b := by unfold b; linarith [p.β_lt]
    convert p.gap_deriv hh ⟨(hβ.trans ht.1).le, ht.2.le⟩ (p.tangent_right ht.1) using 1
    ring
  have e := integral_eq_sub_of_hasDerivAt_of_le hb (p.continuous_gap hh).continuousOn
    (f' := fun _ ↦ 1 / 2) hd (continuous_const.intervalIntegrable _ _)
  have hz : p.gap h (π / 2) = 0 := by
    simp [gap, W, p.top.1, p.top.2.1, p.top.2.2.1, p.top.2.2.2]
  rw [intervalIntegral.integral_const, smul_eq_mul, hz,
    show π / 2 - p.b = p.β by unfold b; ring] at e
  linarith

private def pair (h : ℝ → ℝ) (t : ℝ) :=
  p.gap h t - p.gap h (π / 2 - t) - W h p.P p.Q t - 3 * (p.N t - p.M t) / 2

private lemma pair_deriv (hh : p.Profile h) (t : ℝ) (ht : t ∈ Ioo p.β (π / 4)) :
    HasDerivAt (p.pair h) 0 t := by
  have mid (u : ℝ) (hu : u ∈ Ioo p.β p.b) :
      HasDerivAt (p.gap h) (1 - p.M u - 3 * p.M u / 4 + 2 * p.M u * (3 * p.M u / 4)) u := by
    have hb : p.b ≤ π / 2 := by unfold b; linarith [p.β_pos]
    have d := p.gap_deriv hh ⟨hu.1.le, hu.2.le.trans hb⟩ (p.tangent_middle hu)
    rwa [p.H_middle (Ioo_subset_Icc_self hu)] at d
  have d₁ := mid t ⟨ht.1, by unfold b; linarith [p.β_lt, ht.2]⟩
  have d₂ := mid (π / 2 - t) (by unfold b; constructor <;> linarith [ht.1, ht.2, p.β_lt])
  rw [(p.reflect t).1] at d₂
  have d₃ := d₂.comp t ((hasDerivAt_id' t).const_sub (π / 2))
  obtain ⟨dx, dy⟩ := p.corner_deriv t
  have dw := W_deriv hh.cont (hh.corner t (Ioo_subset_Icc_self ht)) dx dy
  obtain ⟨dm, dn⟩ := p.middle_deriv t
  convert ((d₁.fun_sub d₃).fun_sub dw).fun_sub
    (((dn.fun_sub dm).const_mul 3).div_const 2) using 1
  · rfl
  unfold P Q
  linear_combination (2 - 5 * (p.M t + p.N t) / 2 + 3 * (p.M t ^ 2 + p.N t ^ 2) / 2) *
    sin_sq_add_cos_sq t

private lemma integral_profile (hh : p.Profile h) :
    4 * primitive h p.a = p.β + 3 * p.a * cos p.β - 2 := by
  have cp : Continuous p.P := by unfold P M N; fun_prop
  have cq : Continuous p.Q := by unfold Q M N; fun_prop
  have cc : Continuous (p.pair h) := by
    have cg := p.continuous_gap hh
    have cw := continuous_W hh.cont cp cq
    unfold pair N M
    fun_prop
  have e := integral_eq_sub_of_hasDerivAt_of_le p.β_lt.le cc.continuousOn
    (f' := fun _ ↦ 0) (p.pair_deriv hh) (continuous_const.intervalIntegrable _ _)
  have hz : p.pair h (π / 4) = 0 := by
    have hmn := (p.reflect (π / 4)).1
    rw [show π / 2 - π / 4 = π / 4 by ring] at hmn
    simp [pair, W, p.center.1, primitive, show π / 2 - π / 4 = π / 4 by ring, hmn]
  rw [intervalIntegral.integral_const, smul_zero, hz] at e
  have hn : p.N p.β = 2 / 3 := p.match_sin
  have hm : p.M p.β = p.a * cos p.β := p.match_cos
  rw [pair, show π / 2 - p.β = p.b from rfl, p.gap_at_join hh, gap, W, W, W,
    p.join.1, p.join.2.1, p.join.2.2.1, p.join.2.2.2, hn, hm] at e
  linarith

private lemma slices (hh : p.Profile h) :
    ENNReal.ofReal (4 * primitive h p.a) ≤ volume (p.shape h) := by
  let g (x : ℝ) := h |x|
  have cg : Continuous g := hh.cont.comp continuous_abs
  let s := Icc (-p.a) p.a
  have sub : Complex.measurableEquivRealProd ⁻¹' regionBetween (-g) g s ⊆ p.shape h := by
    rintro z ⟨hx, hy, hy'⟩
    exact ⟨abs_le.mpr hx, abs_le.mpr ⟨hy.le, hy'.le⟩⟩
  apply le_trans _ (measure_mono sub)
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv]
  change _ ≤ (volume.prod volume) (regionBetween (-g) g (Icc (-p.a) p.a))
  have hle : -p.a ≤ p.a := by linarith [p.a_pos]
  have hg (x : ℝ) (hx : x ∈ Icc (-p.a) p.a) : (-g) x ≤ g x := by
    have h₀ : 0 ≤ g x := (p.height hh ⟨abs_nonneg x, abs_le.mpr hx⟩).1
    exact neg_le_self h₀
  rw [volume_regionBetween_eq_integral cg.neg.continuousOn.integrableOn_Icc
    cg.continuousOn.integrableOn_Icc measurableSet_Icc hg, integral_Icc_eq_integral_Ioc,
    ← integral_of_le hle]
  apply le_of_eq
  congr 1
  have pos : (∫ x in (0 : ℝ)..p.a, g x) = primitive h p.a := by
    apply integral_congr
    rw [uIcc_of_le p.a_pos.le]
    intro x hx
    simp [g, abs_of_nonneg hx.1]
  have neg : (∫ x in -p.a..(0 : ℝ), g x) = primitive h p.a := by
    have e := integral_comp_neg (a := 0) (b := p.a) g
    simp only [neg_zero, show (fun x ↦ g (-x)) = g by funext x; simp [g]] at e
    exact e.symm.trans pos
  simp only [Pi.sub_apply]
  rw [intervalIntegral.integral_sub (cg.intervalIntegrable _ _) (cg.neg.intervalIntegrable _ _)]
  simp only [Pi.neg_apply]
  rw [intervalIntegral.integral_neg,
    ← integral_add_adjacent_intervals (cg.intervalIntegrable (-p.a) 0)
      (cg.intervalIntegrable 0 p.a), neg, pos]
  ring

/-- The shape has area at least $β + 3a\cos β - 2$, the contribution of its open vertical
slices. No contribution from the endpoints of the slices is needed. -/
public theorem area_lower (hh : p.Profile h) :
    ENNReal.ofReal (p.β + 3 * p.a * cos p.β - 2) ≤ volume (p.shape h) := by
  rw [← p.integral_profile hh]
  exact p.slices hh

end MovingSofa.Romik.Parameters
