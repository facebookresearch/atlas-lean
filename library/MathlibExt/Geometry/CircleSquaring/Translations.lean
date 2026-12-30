/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.CircleSquaring.Matching
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Lifting the matching to translations of the plane

After recentering and rescaling, all differences between points of the two figures
lie in a single fundamental square. A torus displacement therefore determines at
most one actual displacement.
-/

@[expose] public section

noncomputable section

open Real MeasureTheory Set

namespace MathlibExt.Geometry.CircleSquaring

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

private def D : Set Plane := Metric.closedBall 0 1
private def Q : Set Plane := {x | ∀ i, 0 ≤ x i ∧ x i ≤ √π}

private def center : Plane := WithLp.toLp 2 (fun _ => √π / 2)

private def small (c x : Plane) : Plane := (1 / 8 : ℝ) • (x - c)

private lemma small_apply (c x : Plane) (i : Fin 2) :
    small c x i = (x i - c i) / 8 := by
  simp only [small, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

private lemma small_inj (c : Plane) : Function.Injective (small c) := by
  intro x y h
  exact sub_left_inj.mp (smul_right_injective Plane (by norm_num : (1 / 8 : ℝ) ≠ 0) h)

private lemma coord_disc {x : Plane} (hx : x ∈ D) (i : Fin 2) :
    |small 0 x i| ≤ 1 / 8 := by
  rw [D, Metric.mem_closedBall, dist_zero_right] at hx
  have h := (PiLp.norm_apply_le x i).trans hx
  rw [Real.norm_eq_abs] at h
  simpa [small_apply, abs_div] using div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 8)

private lemma coord_square (x : Plane) :
    x ∈ Q ↔ ∀ i, |small center x i| ≤ √π / 16 := by
  unfold Q
  apply forall_congr'
  intro i
  rw [small_apply, abs_le]
  change _ ↔ -(√π / 16) ≤ (x i - √π / 2) / 8 ∧ (x i - √π / 2) / 8 ≤ √π / 16
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

private lemma proj_small {x y : Plane} (hx : ∀ i, |x i| ≤ 1 / 4)
    (hy : ∀ i, |y i| ≤ 1 / 4) (h : project x = project y) : x = y := by
  apply project_inj _ _ h
  · intro i
    obtain ⟨hl, hu⟩ := abs_le.mp (hx i)
    exact ⟨by linarith, by linarith⟩
  · intro i
    obtain ⟨hl, hu⟩ := abs_le.mp (hy i)
    exact ⟨by linarith, by linarith⟩

private lemma chart (c : Plane) (S T : Set Plane) (h : ∀ x, x ∈ S ↔ small c x ∈ T)
    (hs : ∀ x ∈ S, ∀ i, |small c x i| ≤ 1 / 4) :
    BijOn (fun x => project (small c x)) S (project '' T) := by
  refine ⟨fun x hx => ⟨_, (h x).mp hx, rfl⟩,
    fun x hx y hy he => small_inj c (proj_small (hs x hx) (hs y hy) he), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have eq : small c ((8 : ℝ) • y + c) = y := by
    rw [small, add_sub_cancel_right, smul_smul]
    norm_num
  exact ⟨_, (h _).mpr (eq.symm ▸ hy), congrArg project eq⟩

private lemma chart_disc : BijOn (fun x => project (small 0 x)) D (disc (1 / 8)) := by
  apply chart 0 D (Metric.closedBall 0 (1 / 8)) _
    (fun _ hx i => (coord_disc hx i).trans (by norm_num))
  intro x
  simp only [D, Metric.mem_closedBall, dist_zero_right, small, sub_zero, norm_smul,
    Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
  constructor <;> intro h <;> linarith

private lemma half_side : √π / 16 ≤ 1 / 8 := by
  have hu : √π < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith [pi_lt_four])
  linarith

private lemma chart_square :
    BijOn (fun x => project (small center x)) Q (square (√π / 16)) :=
  chart center Q {x | ∀ i, |x i| ≤ √π / 16} coord_square fun x hx i =>
    ((coord_square x).mp hx i).trans (half_side.trans (by norm_num))


/-- The closed Euclidean unit disc admits a bijection onto the closed square
`[0, √π]²` using only finitely many translations. No regularity of the pieces is
asserted. This is the translations form of the circle-squaring result of
M. Laczkovich, *Equidecomposability and discrepancy; a solution of Tarski's
circle-squaring problem*, J. Reine Angew. Math. (1990), 77–117 (not read; unverified). -/
theorem disc_square_translations :
    ∃ f : Plane → Plane,
      BijOn f (Metric.closedBall 0 1) {x | ∀ i, 0 ≤ x i ∧ x i ≤ √π} ∧
      ((fun x => f x - x) '' (Metric.closedBall 0 1)).Finite := by
  classical
  obtain ⟨_, ha, hb⟩ := (disc_sandwich.ae_uniform.and square_sandwich.ae_uniform).exists
  obtain ⟨e, he⟩ := ha.matching hb
  let a := chart_disc.equiv
  let b := chart_square.equiv
  let t : D ≃ Q := (a.trans e).trans b.symm
  let f := fun x : Plane => if hx : x ∈ D then (t ⟨x, hx⟩).val else x
  have hf (x) (hx : x ∈ D) : f x = (t ⟨x, hx⟩).val := by simp [f, hx]
  have bij : BijOn f D Q := by
    refine ⟨fun x hx => by rw [hf x hx]; exact (t ⟨x, hx⟩).property, ?_, ?_⟩
    · intro x hx y hy h
      rw [hf x hx, hf y hy] at h
      exact congrArg Subtype.val (t.injective (Subtype.ext h))
    · intro y hy
      obtain ⟨x, h⟩ := t.surjective ⟨y, hy⟩
      exact ⟨x.val, x.property, (hf x x.property).trans (congrArg Subtype.val h)⟩
  let v := fun x => small center (f x) - small 0 x
  have hv : (project '' (v '' D)).Finite := by
    refine he.subset ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨a ⟨x, hx⟩, ?_⟩
    unfold v
    rw [map_sub, hf x hx]
    have h : b (t ⟨x, hx⟩) = e (a ⟨x, hx⟩) := b.apply_symm_apply _
    exact congrArg (fun z => z.val - (a ⟨x, hx⟩).val) h.symm
  have bound (w) (hw : w ∈ v '' D) (i) : |w i| ≤ 1 / 4 := by
    obtain ⟨x, hx, rfl⟩ := hw
    simp only [v, PiLp.sub_apply]
    exact (abs_sub _ _).trans ((add_le_add
      (((coord_square _).mp (bij.mapsTo hx) i).trans half_side)
      (coord_disc hx i)).trans (by norm_num))
  have hfin := hv.of_finite_image (fun x hx y hy => proj_small (bound x hx) (bound y hy))
  refine ⟨f, bij, (hfin.image fun z => (8 : ℝ) • z + center).subset ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨v x, ⟨x, hx, rfl⟩, ?_⟩
  simp only [v, small, smul_sub, smul_smul, sub_zero]
  norm_num
  abel

end MathlibExt.Geometry.CircleSquaring
