/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TorusCollapse.InitialVectors
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith

/-!
# Packing with the metric frozen at the center

Translate the same open ellipsoid around each initial vector. Its
Haar measure cancels from the volume comparison, so the final bound
does not depend on the eigenvalues of the metric at the center.
-/

namespace MathlibExt.Geometry.TorusCollapse.SmoothMetric

variable {V α : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {G : SmoothMetric V} {B : ℝ}

private theorem count_translates {D : Set V} (hd : IsOpen D) (he : D.Nonempty)
    (hb : Bornology.IsBounded D) {c : ℕ} (hc : 0 < c) (S : Finset α) (u : α → V)
    (hdj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ v : V, v - u i ∈ D → v - u j ∉ D)
    (hsub : ∀ i ∈ S, ∀ v : V, v - u i ∈ D → (c : ℝ)⁻¹ • v ∈ D) :
    S.card ≤ c ^ Module.finrank ℝ V := by
  borelize V
  let μ : MeasureTheory.Measure V := MeasureTheory.Measure.addHaar
  let T := fun i => (fun v => v + -u i) ⁻¹' D
  have hd' : (S : Set α).PairwiseDisjoint T := by
    intro i hi j hj hij
    exact Set.disjoint_left.mpr fun {v} hv hv' => hdj i hi j hj hij v
      (by rw [sub_eq_add_neg]; exact hv) (by rw [sub_eq_add_neg]; exact hv')
  have hu : (⋃ i ∈ S, T i) ⊆ (fun v => (c : ℝ)⁻¹ • v) ⁻¹' D :=
    Set.iUnion₂_subset fun i hi v hv => hsub i hi v (by rw [sub_eq_add_neg]; exact hv)
  have hm := MeasureTheory.measure_mono (μ := μ) hu
  have hc' : 0 < (c : ℝ) := by exact_mod_cast hc
  rw [MeasureTheory.measure_biUnion_finset hd' (fun i _ =>
    hd.measurableSet.preimage (measurable_id.add_const _)),
    μ.addHaar_preimage_smul (inv_ne_zero hc'.ne')] at hm
  simp only [T, MeasureTheory.measure_preimage_add_right, Finset.sum_const, nsmul_eq_mul,
    inv_pow, inv_inv, abs_of_pos (pow_pos hc' _)] at hm
  have hp := hd.measure_pos μ he
  let := FiniteDimensional.proper ℝ V
  have hfin : μ D ≠ ⊤ := (lt_of_le_of_lt (MeasureTheory.measure_mono subset_closure)
    (hb.isCompact_closure.measure_lt_top (μ := μ))).ne
  have hle := (ENNReal.mul_le_mul_iff_left hp.ne' hfin).mp hm
  have ht := ENNReal.toReal_le_of_le_ofReal (pow_nonneg hc'.le _) hle
  simp only [ENNReal.toReal_natCast] at ht
  exact_mod_cast ht

omit [FiniteDimensional ℝ V] in
private theorem twice (G : SmoothMetric V) (o u v : V) :
    G.sq o (u - v) ≤ 2 * G.sq o u + 2 * G.sq o v := by
  have h := G.nonneg_sq o (u + v)
  simp only [sq, map_add, map_sub, add_apply, sub_apply] at h ⊢
  linarith

/-- Under uniform bounds in finite dimensions, a finite family in the tangent
ellipsoid of radius `R` with pairwise squared distances at least `(r / 2)²`
in the frozen metric has at most `(32m)^dim` members for `m : ℕ` positive and `r > 0`
with `R = 4mr`. This uses the scaling law `MeasureTheory.Measure.addHaar_preimage_smul`. -/
public theorem ellipsoid_packing (h : G.Bounds B) (o : V) (S : Finset α) (u : α → V)
    {m : ℕ} {r R : ℝ} (hm : 0 < m) (hr : 0 < r) (he : R = 4 * m * r)
    (hu : ∀ i ∈ S, G.sq o (u i) ≤ R ^ 2)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (r / 2) ^ 2 ≤ G.sq o (u i - u j)) :
    S.card ≤ (32 * m) ^ Module.finrank ℝ V := by
  let D := {v : V | G.sq o v < (r / 4) ^ 2}
  have hd : IsOpen D := isOpen_lt (G.continuous_sq.comp (continuous_const.prodMk continuous_id))
    continuous_const
  have hn : (0 : V) ∈ D := by
    change G.sq o 0 < _
    simpa [sq] using (show 0 < (r / 4) ^ 2 by positivity)
  have hb : Bornology.IsBounded D := by
    apply (Metric.isBounded_closedBall (x := (0 : V)) (r := Real.sqrt (B * (r / 4)^2))).subset
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right]
    exact Real.le_sqrt_of_sq_le ((h.lower o v).trans
      (mul_le_mul_of_nonneg_left (le_of_lt hv) (le_trans zero_le_one h.one)))
  refine count_translates hd ⟨0, hn⟩ hb (by positivity) S u ?_ ?_
  · intro i hi j hj hij v h₁ h₂
    change G.sq o _ < (r / 4)^2 at h₁ h₂
    have ht := twice G o (v - u j) (v - u i)
    rw [sub_sub_sub_cancel_left] at ht
    linarith only [ht, hs i hi j hj hij, h₁, h₂]
  · intro i hi v hv
    change G.sq o (v - u i) < (r / 4)^2 at hv
    have ht := twice G o (u i) (u i - v)
    rw [sub_sub_cancel, ← neg_sub v, show G.sq o (-(v - u i)) = G.sq o (v - u i) by
      simp only [sq, map_neg, neg_apply, neg_neg]] at ht
    have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    have hp : r ≤ R := by nlinarith
    change G.sq o _ < (r / 4)^2
    rw [sq_smul, inv_pow, inv_mul_lt_iff₀ (by positivity)]
    push_cast
    have hR := congrArg (fun x : ℝ => x ^ 2) he
    nlinarith only [ht, hu i hi, hv, hR, pow_le_pow_left₀ hr.le hp 2, sq_pos_of_pos hr]

/-- For `R = 4mr ≤ 1/(100m)` with `m : ℕ` positive and `r > 0`, a finite `r`-separated
family in the closed distance ball of radius `R` has size at most
`(32m)^dim` in finite dimensions under uniform metric bounds and the
coordinate curvature bound. -/
public theorem packing (h : G.Bounds B) (hk : G.LowerBound) (o : V) (S : Finset α)
    (u : α → V) {m : ℕ} {r R : ℝ} (hm : 0 < m) (hr : 0 < r) (he : R = 4 * m * r)
    (hR : R ≤ 1 / (100 * m)) (hu : ∀ i ∈ S, G.distance o (u i) ≤ R)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → r ≤ G.distance (u i) (u j)) :
    S.card ≤ (32 * m) ^ Module.finrank ℝ V := by
  obtain ⟨v, hv, hd⟩ := initial_vectors h hk o
  have hp : 0 < R := by rw [he]; positivity
  have h₂ : 100 * m * R ≤ 1 := by rw [le_div_iff₀' (by positivity)] at hR; exact hR
  have h₃ : 25 * R ^ 2 ≤ r := by
    nlinarith only [mul_le_mul_of_nonneg_right h₂ hr.le, congrArg (· * R) he]
  refine ellipsoid_packing h o S (fun i => v (u i)) hm hr he ?_ ?_
  · intro i hi
    rw [hv]
    exact pow_le_pow_left₀ (G.distance_nonneg _ _) (hu _ hi) 2
  · intro i hi j hj hij
    have hc := hd hp _ _ (hu i hi) (hu j hj)
    nlinarith only [hc, pow_le_pow_left₀ hr.le (hs i hi j hj hij) 2,
      pow_le_pow_left₀ (by positivity) h₃ 2, sq_nonneg r]

end MathlibExt.Geometry.TorusCollapse.SmoothMetric
