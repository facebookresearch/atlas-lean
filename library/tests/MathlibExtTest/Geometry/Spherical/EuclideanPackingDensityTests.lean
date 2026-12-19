/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Spherical.EuclideanPackingDensityFour

/-! Regression checks for the occupied region, covered fraction, and upper packing density. -/

noncomputable section

open Filter MathlibExt.Geometry MeasureTheory Metric Set
open scoped ENNReal Topology

local notation "E" d => EuclideanSpace ℝ (Fin d)

private def singletonPacking (d : ℕ) : EuclideanPacking d where
  centers := {0}
  separation := 2
  separation_pos := by norm_num
  separated := Set.pairwise_singleton _ _

private lemma singleton_region (d : ℕ) :
    (singletonPacking d).occupiedRegion = ball (0 : E d) 1 := by
  ext x
  rw [EuclideanPacking.occupiedRegion, Metric.mem_thickening_iff]
  change (∃ c ∈ ({0} : Set (E d)), dist x c < (2 : ℝ) / 2) ↔ x ∈ ball (0 : E d) 1
  norm_num [Metric.mem_ball]

-- The midpoint of two permitted tangent balls is not occupied.
private def axis (t : ℝ) : E 1 := PiLp.single 2 (0 : Fin 1) t

private lemma dist_axis (s t : ℝ) : dist (axis s) (axis t) = |s - t| := by
  rw [axis, axis, PiLp.dist_single_same, Real.dist_eq]

private def tangentPacking : EuclideanPacking 1 where
  centers := {axis 0, axis 2}
  separation := 2
  separation_pos := by norm_num
  separated := by
    intro x hx y hy hxy
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · have hy' : y = axis 2 := by simpa [hxy.symm] using hy
      subst y
      norm_num [dist_axis]
    · have hx' : x = axis 2 := by simpa using hx
      subst x
      rcases Set.mem_insert_iff.mp hy with rfl | hy
      · norm_num [dist_axis]
      · exact (hxy (Set.mem_singleton_iff.mp hy).symm).elim

example : axis 1 ∉ tangentPacking.occupiedRegion := by
  rw [EuclideanPacking.occupiedRegion, Metric.mem_thickening_iff]
  change ¬ ∃ c ∈ ({axis 0, axis 2} : Set (E 1)), dist (axis 1) c < (2 : ℝ) / 2
  rintro ⟨c, hc, hdist⟩
  rcases Set.mem_insert_iff.mp hc with rfl | hc
  · norm_num [dist_axis] at hdist
  · rw [Set.mem_singleton_iff.mp hc] at hdist
    norm_num [dist_axis] at hdist

-- Centers at distance one cannot be used with separation two.
example : ¬ ∃ P : EuclideanPacking 1, P.centers = {axis 0, axis 1} ∧ P.separation = 2 := by
  rintro ⟨P, hcenters, hsep⟩
  have hne : axis 0 ≠ axis 1 := by
    intro heq
    have hd := dist_axis 0 1
    norm_num [heq] at hd
  have h := P.separated (x := axis 0) (y := axis 1)
    (by simp [hcenters]) (by simp [hcenters]) hne
  norm_num [hsep, dist_axis] at h

-- For R ≥ 1 the interval of radius one has length 2, while the observation
-- interval has length 2R. Use the volume scaling law to cancel the unit volume.
private lemma singleton_line_fraction {R : ℝ} (hR : 1 ≤ R) :
    (singletonPacking 1).densityAtRadius R = (ENNReal.ofReal R)⁻¹ := by
  have hpos : 0 < R := zero_lt_one.trans_le hR
  have hvol := (singletonPacking 1).densityAtRadius_mul_volume_ball hpos
  rw [singleton_region, inter_eq_left.mpr (ball_subset_ball hR)] at hvol
  have hnonzero := (Metric.measure_ball_pos volume (0 : E 1) hpos).ne'
  apply (ENNReal.mul_left_inj hnonzero measure_ball_ne_top).mp
  rw [hvol, Measure.addHaar_ball_of_pos volume (0 : E 1) hpos]
  simp only [finrank_euclideanSpace_fin, pow_one, ← mul_assoc]
  rw [ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, one_mul]

example : (singletonPacking 1).densityAtRadius 2 = 1 / 2 := by
  rw [singleton_line_fraction (by norm_num : (1 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, one_div]

-- A smaller observation ball is entirely occupied: the numerator must clip to it.
example : (singletonPacking 1).densityAtRadius (1 / 2) = 1 := by
  have hR : (0 : ℝ) < 1 / 2 := by norm_num
  have h := (singletonPacking 1).densityAtRadius_mul_volume_ball hR
  rw [singleton_region, inter_eq_right.mpr (ball_subset_ball (by norm_num))] at h
  exact (ENNReal.mul_left_inj (Metric.measure_ball_pos volume (0 : E 1) hR).ne'
    measure_ball_ne_top).mp (h.trans (one_mul _).symm)

example : (singletonPacking 1).densityAtRadius 0 = 0 :=
  (singletonPacking 1).densityAtRadius_of_nonpos le_rfl

section OffOrigin

open SpherePackingDensityFourWanted (Packing PositiveRadius Space finiteRadiusDensity
  finiteRadiusDensity_mul_volume_ball observationVolume_ne_zero observationVolume_ne_top)

-- With one center, the union of closed packed balls consists of that ball alone.
private lemma finiteRadiusDensity_of_centers_singleton (P : Packing) {c : Space}
    (hc : P.centers = {c}) (R : PositiveRadius) (p : Space) :
    finiteRadiusDensity P p R =
      volume (closedBall c P.radius ∩ ball p R) / volume (ball p R) := by
  apply (ENNReal.mul_left_inj (observationVolume_ne_zero p R) (observationVolume_ne_top p R)).mp
  simp [finiteRadiusDensity_mul_volume_ball, hc,
    ENNReal.div_mul_cancel (observationVolume_ne_zero p R) (observationVolume_ne_top p R)]

private def offOriginCenter : E 4 := PiLp.single 2 (0 : Fin 4) 4

private def offOriginPacking : EuclideanPacking 4 where
  centers := {offOriginCenter}
  separation := 4
  separation_pos := by norm_num
  separated := Set.pairwise_singleton _ _

-- The origin's unit ball misses even the closed packed ball of radius two.
private lemma offOrigin_disjoint : Disjoint (closedBall offOriginCenter 2) (ball 0 1) := by
  have hd : dist offOriginCenter 0 = 4 := by
    rw [dist_zero_right, offOriginCenter, PiLp.norm_single]
    norm_num
  exact closedBall_disjoint_ball (by rw [hd]; norm_num)

example : offOriginPacking.densityAtRadius 1 = 0 := by
  have hsub : offOriginPacking.occupiedRegion ⊆ closedBall offOriginCenter 2 := by
    intro x hx
    obtain ⟨c, hc, hd⟩ := Metric.mem_thickening_iff.mp hx
    have hcenter : c = offOriginCenter := Set.mem_singleton_iff.mp hc
    have hsep : offOriginPacking.separation / 2 = 2 := by norm_num [offOriginPacking]
    exact mem_closedBall.mpr (hcenter ▸ (hsep ▸ hd).le)
  have h := offOriginPacking.densityAtRadius_mul_volume_ball zero_lt_one
  rw [(offOrigin_disjoint.mono_left hsub).inter_eq, measure_empty, mul_eq_zero] at h
  exact h.resolve_right (Metric.measure_ball_pos volume (0 : E 4) zero_lt_one).ne'

-- At the packed center the unit ball is entirely covered, unlike the ball at the origin.
example : ∃ Q : Packing, ∃ R,
    Q.centers = {offOriginCenter} ∧ Q.radius = 2 ∧
    finiteRadiusDensity Q 0 R = 0 ∧ finiteRadiusDensity Q offOriginCenter R = 1 ∧
    (R : ℝ) = 1 ∧ finiteRadiusDensity Q 0 R = offOriginPacking.densityAtRadius 1 := by
  obtain ⟨Q, hc, hr, hbridge⟩ := offOriginPacking.exists_packingFour
  have hc' : Q.centers = {offOriginCenter} := hc
  have hr' : Q.radius = 2 := by rw [hr]; norm_num [offOriginPacking]
  let R : PositiveRadius := ⟨1, zero_lt_one⟩
  have hR : (R : ℝ) = 1 := rfl
  refine ⟨Q, R, hc', hr', ?_, ?_, hR, ?_⟩
  · rw [finiteRadiusDensity_of_centers_singleton Q hc' R 0, hr', hR,
      offOrigin_disjoint.inter_eq, measure_empty, ENNReal.zero_div]
  · have hsub : ball offOriginCenter 1 ⊆ closedBall offOriginCenter 2 :=
      (ball_subset_ball (by norm_num)).trans ball_subset_closedBall
    rw [finiteRadiusDensity_of_centers_singleton Q hc' R offOriginCenter, hr', hR,
      inter_eq_right.mpr hsub,
      ENNReal.div_self (Metric.measure_ball_pos volume _ zero_lt_one).ne' measure_ball_ne_top]
  · simpa only [hR] using hbridge R

end OffOrigin

example : (singletonPacking 1).upperDensity = 0 := by
  apply (singletonPacking 1).upperDensity_eq_of_tendsto
  have h : Tendsto (fun R : ℝ ↦ (ENNReal.ofReal R)⁻¹) atTop (𝓝 0) := by
    simpa only [ENNReal.inv_top] using tendsto_inv_iff.2 ENNReal.tendsto_ofReal_atTop
  exact h.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun _ hR ↦
    (singleton_line_fraction hR).symm)

private def emptyPacking : EuclideanPacking 1 where
  centers := ∅
  separation := 2
  separation_pos := by norm_num
  separated := Set.pairwise_empty _

example : emptyPacking.upperDensity = 0 := by
  apply emptyPacking.upperDensity_eq_of_tendsto
  refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ ?_)
  have hempty : emptyPacking.occupiedRegion = ∅ := by
    ext x
    rw [EuclideanPacking.occupiedRegion, Metric.mem_thickening_iff]
    change (∃ c ∈ (∅ : Set (E 1)), dist x c < (2 : ℝ) / 2) ↔ x ∈ (∅ : Set (E 1))
    simp
  have h := emptyPacking.densityAtRadius_mul_volume_ball hR
  rw [hempty, empty_inter, measure_empty] at h
  exact ((mul_eq_zero.mp h).resolve_right (Metric.measure_ball_pos volume (0 : E 1) hR).ne').symm

private lemma singleton_zero_dim_fraction {R : ℝ} (hR : 0 < R) :
    (singletonPacking 0).densityAtRadius R = 1 := by
  have h := (singletonPacking 0).densityAtRadius_mul_volume_ball hR
  have hball (r : ℝ) (hr : 0 < r) : ball (0 : E 0) r = univ := by
    apply eq_univ_of_forall
    intro x
    have hx : x = 0 := Subsingleton.elim _ _
    simpa [hx, mem_ball] using hr
  rw [singleton_region, hball 1 one_pos, univ_inter] at h
  exact (ENNReal.mul_left_inj (Metric.measure_ball_pos volume (0 : E 0) hR).ne'
    measure_ball_ne_top).mp (h.trans (one_mul _).symm)

-- The nonempty zero-dimensional packing covers the entire observation ball.
-- Its density forces the dimension-wise supremum to be one, not zero.
example : euclideanPackingDensity 0 = 1 := by
  have h : (singletonPacking 0).upperDensity = 1 := by
    apply (singletonPacking 0).upperDensity_eq_of_tendsto
    exact tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ hR ↦
      (singleton_zero_dim_fraction hR).symm)
  apply le_antisymm (euclideanPackingDensity_le_iff.mpr fun P ↦ P.upperDensity_le_one)
  rw [← h]
  exact (singletonPacking 0).upperDensity_le_euclideanPackingDensity

section OscillatingPacking

-- Fill the positive intervals ((2n+1)!, (2n+2)!) up to their integer endpoints.
-- At the end of a filled block the covered fraction tends to 1/2; just before
-- the next block it tends to 0. Negative coordinates are never occupied.
private def blockStart (n : ℕ) : ℕ := (2 * n + 1).factorial
private def blockEnd (n : ℕ) : ℕ := (2 * n + 2).factorial

private def blockCenter (k : ℕ) : E 1 := axis ((k : ℝ) + 1 / 2)

private def oscillatingPacking : EuclideanPacking 1 where
  centers := {x | ∃ n k : ℕ, blockStart n ≤ k ∧ k < blockEnd n ∧ x = blockCenter k}
  separation := 1
  separation_pos := one_pos
  separated := by
    rintro x ⟨_, k, _, _, rfl⟩ y ⟨_, j, _, _, rfl⟩ hne
    have hkj : k ≠ j := fun h ↦ hne (congrArg blockCenter h)
    rw [blockCenter, blockCenter, dist_axis, add_sub_add_right_eq_sub, le_abs]
    rcases lt_or_gt_of_ne hkj with h | h
    · right
      have hh : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith
    · left
      have hh : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
      linarith

private def coord (x : E 1) : ℝ := x.ofLp 0

private lemma axis_coord (x : E 1) : axis (coord x) = x := by
  apply PiLp.ext
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp [axis, coord]

private lemma axis_zero : axis 0 = 0 := by simp [axis]

private lemma dist_axis_coord (x : E 1) (t : ℝ) : dist x (axis t) = |coord x - t| := by
  conv_lhs => rw [← axis_coord x]
  exact dist_axis _ _

private lemma mem_oscillatingPacking {x : E 1} :
    x ∈ oscillatingPacking.occupiedRegion ↔
      ∃ n k : ℕ, blockStart n ≤ k ∧ k < blockEnd n ∧ (k : ℝ) < coord x ∧ coord x < (k : ℝ) + 1 := by
  rw [EuclideanPacking.occupiedRegion, Metric.mem_thickening_iff]
  change (∃ c, (∃ n k : ℕ, blockStart n ≤ k ∧ k < blockEnd n ∧ c = blockCenter k) ∧
    dist x c < (1 : ℝ) / 2) ↔ _
  constructor
  · rintro ⟨_, ⟨n, k, ha, hb, rfl⟩, hx⟩
    rw [blockCenter, dist_axis_coord, abs_lt] at hx
    exact ⟨n, k, ha, hb, by linarith [hx.1], by linarith [hx.2]⟩
  · rintro ⟨n, k, ha, hb, h₁, h₂⟩
    refine ⟨blockCenter k, ⟨n, k, ha, hb, rfl⟩, ?_⟩
    rw [blockCenter, dist_axis_coord, abs_lt]
    exact ⟨by linarith, by linarith⟩

private def lineInterval (a b : ℝ) : Set (E 1) := {x | coord x ∈ Ioo a b}

private lemma lineInterval_eq_ball (a b : ℝ) :
    lineInterval a b = ball (axis ((a + b) / 2)) ((b - a) / 2) := by
  ext x
  change (a < coord x ∧ coord x < b) ↔ _
  rw [mem_ball, dist_axis_coord, abs_lt]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma volume_line_ball (x : E 1) {r : ℝ} (hr : 0 ≤ r) :
    volume (ball x r) = ENNReal.ofReal (2 * r) := by
  have h := InnerProductSpace.volume_ball_of_dim_odd (k := 0)
    (by simp : Module.finrank ℝ (E 1) = 2 * 0 + 1) x r
  norm_num [finrank_euclideanSpace_fin] at h
  rw [h, mul_comm (2 : ℝ) r, ENNReal.ofReal_mul hr, ENNReal.ofReal_ofNat]

private lemma volume_lineInterval {a b : ℝ} (hab : a ≤ b) :
    volume (lineInterval a b) = ENNReal.ofReal (b - a) := by
  rw [lineInterval_eq_ball, volume_line_ball _ (by linarith)]
  congr 1
  ring

private lemma osc_fraction_eq {R : ℝ} (hR : 0 < R) :
    oscillatingPacking.densityAtRadius R = volume (oscillatingPacking.occupiedRegion ∩ ball 0 R) /
      ENNReal.ofReal (2 * R) := by
  have h := oscillatingPacking.densityAtRadius_mul_volume_ball hR
  rw [volume_line_ball _ hR.le] at h
  have hn : ENNReal.ofReal (2 * R) ≠ 0 := by positivity
  apply (ENNReal.mul_left_inj hn ENNReal.ofReal_ne_top).mp
  rw [h, ENNReal.div_mul_cancel hn ENNReal.ofReal_ne_top]

private lemma half_bound {R : ℝ} (hR : 0 < R) : oscillatingPacking.densityAtRadius R ≤ 1 / 2 := by
  have hsub : oscillatingPacking.occupiedRegion ∩ ball 0 R ⊆ lineInterval 0 R := by
    rintro x ⟨hx, hxR⟩
    obtain ⟨_, k, _, _, hk, _⟩ := mem_oscillatingPacking.mp hx
    rw [mem_ball, ← axis_zero, dist_axis_coord, sub_zero, abs_lt] at hxR
    exact ⟨(Nat.cast_nonneg k).trans_lt hk, hxR.2⟩
  rw [osc_fraction_eq hR]
  calc
    _ ≤ volume (lineInterval 0 R) / ENNReal.ofReal (2 * R) :=
      ENNReal.div_le_div_right (measure_mono hsub) _
    _ = 1 / 2 := by
      rw [volume_lineInterval hR.le, sub_zero, ← ENNReal.ofReal_div_of_pos (by positivity)]
      rw [show R / (2 * R) = (1 : ℝ) / 2 by field_simp]
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

private lemma tendsto_factorial_radius (c : ℕ) :
    Tendsto (fun n : ℕ ↦ ((2 * n + c).factorial : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
  exact_mod_cast (show n ≤ 2 * n + c by omega).trans (Nat.self_le_factorial _)

private lemma start_lt_end (n : ℕ) : blockStart n < blockEnd n :=
  (Nat.factorial_lt (by omega : 0 < 2 * n + 1)).mpr (by omega)

private lemma end_eq (n : ℕ) : blockEnd n = (2 * n + 2) * blockStart n := by
  simpa [blockStart, blockEnd] using Nat.factorial_succ (2 * n + 1)

private lemma next_start_eq (n : ℕ) : blockStart (n + 1) = (2 * n + 3) * blockEnd n := by
  have h : 2 * (n + 1) + 1 = 2 * n + 2 + 1 := by omega
  rw [blockStart, h, Nat.factorial_succ, blockEnd]

-- At the end of a filled block, only the integer endpoints of its unit intervals are missing.
private lemma dense_bound (n : ℕ) :
    ENNReal.ofReal ((1 - ((2 * (n : ℝ) + 2)⁻¹)) / 2) ≤
      oscillatingPacking.densityAtRadius (blockEnd n : ℝ) := by
  let D : Set (E 1) := range (fun k : ℕ ↦ axis (k : ℝ))
  have hD : volume D = 0 := (countable_range _).measure_zero volume
  have hab : (blockStart n : ℝ) < blockEnd n := by exact_mod_cast start_lt_end n
  have hB : (0 : ℝ) < blockEnd n := by exact_mod_cast Nat.factorial_pos (2 * n + 2)
  have hsub : lineInterval (blockStart n : ℝ) (blockEnd n) \ D ⊆
      oscillatingPacking.occupiedRegion ∩ ball 0 (blockEnd n) := by
    rintro x ⟨⟨ha, hb⟩, hnot⟩
    have hnonneg : 0 ≤ coord x := (Nat.cast_nonneg _).trans ha.le
    let k := ⌊coord x⌋₊
    have hk : (k : ℝ) < coord x := by
      refine (Nat.floor_le hnonneg).lt_of_ne fun he ↦ hnot ?_
      exact ⟨k, (congrArg axis he).trans (axis_coord x)⟩
    refine ⟨mem_oscillatingPacking.mpr
      ⟨n, k, Nat.le_floor ha.le, (Nat.floor_lt hnonneg).mpr hb, hk, Nat.lt_floor_add_one _⟩, ?_⟩
    rw [mem_ball, ← axis_zero, dist_axis_coord, sub_zero, abs_of_nonneg hnonneg]
    exact hb
  have ha : (0 : ℝ) < blockStart n := by exact_mod_cast Nat.factorial_pos (2 * n + 1)
  have he : (blockEnd n : ℝ) = (2 * (n : ℝ) + 2) * (blockStart n : ℝ) := by
    exact_mod_cast end_eq n
  have hformula : ((1 - (2 * (n : ℝ) + 2)⁻¹) / 2) =
      ((blockEnd n : ℝ) - blockStart n) / (2 * blockEnd n) := by
    rw [he]
    field_simp
  rw [hformula, ENNReal.ofReal_div_of_pos (by positivity), osc_fraction_eq hB]
  apply ENNReal.div_le_div_right
  rw [← volume_lineInterval hab.le, ← measure_sdiff_null hD]
  exact measure_mono hsub

-- At the next block's start, all centers that can contribute lie in earlier blocks.
private lemma sparse_bound (n : ℕ) :
    oscillatingPacking.densityAtRadius (blockStart (n + 1) : ℝ) ≤
      ENNReal.ofReal ((2 * (2 * (n : ℝ) + 3))⁻¹) := by
  have hA : (0 : ℝ) < blockStart (n + 1) := by exact_mod_cast Nat.factorial_pos _
  have hB : (0 : ℝ) < blockEnd n := by exact_mod_cast Nat.factorial_pos _
  have hsub : oscillatingPacking.occupiedRegion ∩ ball 0 (blockStart (n + 1)) ⊆
      lineInterval 0 (blockEnd n) := by
    rintro x ⟨hx, hxR⟩
    obtain ⟨m, k, ha, hb, hxk, hkx⟩ := mem_oscillatingPacking.mp hx
    have hx0 : 0 < coord x := (Nat.cast_nonneg _).trans_lt hxk
    rw [mem_ball, ← axis_zero, dist_axis_coord, sub_zero, abs_of_pos hx0] at hxR
    have hmn : m ≤ n := by
      by_contra! h
      have hmk : blockStart (n + 1) ≤ k :=
        (Nat.factorial_le (by omega : 2 * (n + 1) + 1 ≤ 2 * m + 1)).trans ha
      have hmk' : (blockStart (n + 1) : ℝ) ≤ k := by exact_mod_cast hmk
      linarith
    have hkb : (k : ℝ) + 1 ≤ blockEnd n := by
      exact_mod_cast (Nat.succ_le_of_lt hb).trans
        (Nat.factorial_le (by omega : 2 * m + 2 ≤ 2 * n + 2))
    exact ⟨hx0, hkx.trans_le hkb⟩
  have he : (blockStart (n + 1) : ℝ) = (2 * (n : ℝ) + 3) * (blockEnd n : ℝ) := by
    exact_mod_cast next_start_eq n
  have hformula : (2 * (2 * (n : ℝ) + 3))⁻¹ = (blockEnd n : ℝ) / (2 * blockStart (n + 1)) := by
    rw [he]
    field_simp
  rw [hformula, ENNReal.ofReal_div_of_pos (by positivity), osc_fraction_eq hA]
  apply ENNReal.div_le_div_right
  rw [← sub_zero (blockEnd n : ℝ), ← volume_lineInterval hB.le]
  exact measure_mono hsub

private lemma tendsto_linear_inverse (a b : ℝ) (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ (a * (n : ℝ) + b)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop b
    (tendsto_natCast_atTop_atTop.const_mul_atTop ha))

private lemma oscillatingPacking_limits : oscillatingPacking.upperDensity = 1 / 2 ∧
    liminf oscillatingPacking.densityAtRadius atTop = 0 := by
  constructor
  · apply le_antisymm
    · exact oscillatingPacking.upperDensity_le_of_eventually_le
        ((eventually_gt_atTop 0).mono fun _ h ↦ half_bound h)
    · apply le_of_forall_lt
      intro c hc
      have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 - (2 * (n : ℝ) + 2)⁻¹) / 2))
          atTop (𝓝 (1 / 2)) := by
        convert ENNReal.tendsto_ofReal ((tendsto_const_nhds.sub
          (tendsto_linear_inverse 2 2 (by norm_num))).div_const 2) using 1
        norm_num [ENNReal.ofReal_div_of_pos]
      obtain ⟨a, hca, ha⟩ := exists_between hc
      have hfreq : ∃ᶠ R in atTop, a ≤ oscillatingPacking.densityAtRadius R := by
        refine frequently_atTop.mpr fun R ↦ ?_
        obtain ⟨n, hRad, hsmall⟩ := ((tendsto_factorial_radius 2).eventually_ge_atTop R |>.and
          (hlim.eventually (lt_mem_nhds ha))).exists
        exact ⟨blockEnd n, hRad, hsmall.le.trans (dense_bound n)⟩
      exact hca.trans_le (oscillatingPacking.le_upperDensity_of_frequently_le hfreq)
  · apply le_antisymm _ bot_le
    change liminf oscillatingPacking.densityAtRadius atTop ≤ (0 : ℝ≥0∞)
    by_contra! h
    have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((2 * (2 * (n : ℝ) + 3))⁻¹))
        atTop (𝓝 0) := by
      have h' := ENNReal.tendsto_ofReal (tendsto_linear_inverse 4 6 (by norm_num))
      simp only [ENNReal.ofReal_zero] at h'
      convert h' using 4
      ring
    obtain ⟨a, h0a, ha⟩ := exists_between h
    have hfreq : ∃ᶠ R in atTop, oscillatingPacking.densityAtRadius R ≤ a := by
      refine frequently_atTop.mpr fun R ↦ ?_
      obtain ⟨n, hRad, hsmall⟩ := ((tendsto_factorial_radius 1).eventually_ge_atTop R |>.and
        (hlim.eventually (gt_mem_nhds h0a))).exists
      have hNext : (blockStart n : ℝ) ≤ blockStart (n + 1) := by
        exact_mod_cast Nat.factorial_le (show 2 * n + 1 ≤ 2 * (n + 1) + 1 by omega)
      exact ⟨blockStart (n + 1), hRad.trans hNext, (sparse_bound n).trans hsmall.le⟩
    exact ha.not_ge (liminf_le_of_frequently_le' hfreq)

example : oscillatingPacking.upperDensity ≠ liminf oscillatingPacking.densityAtRadius atTop := by
  rw [oscillatingPacking_limits.1, oscillatingPacking_limits.2]
  norm_num

end OscillatingPacking
