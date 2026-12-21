/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Spherical.SphericalCodeMaximumAndRate
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith

open Filter
open scoped InnerProductSpace Topology
open MathlibExt.Asymptotics MathlibExt.Geometry.SphericalCode

private noncomputable def pole (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  EuclideanSpace.single 0 1

private lemma norm_pole (n : ℕ) : ‖pole n‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).norm_eq_one 0

private lemma pole_ne_neg (n : ℕ) : pole n ≠ -pole n := by
  intro h
  have h₀ := congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x 0) h
  norm_num [pole, PiLp.single_apply] at h₀

private lemma antipodal_code (n : ℕ) {s : ℝ} (hs : -1 ≤ s) :
    IsSphericalCode s ({pole n, -pole n} : Finset (EuclideanSpace ℝ (Fin (n + 1)))) := by
  classical
  refine isSphericalCode_iff.2 ⟨?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [norm_pole]
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · simpa [inner_neg_right, real_inner_self_eq_norm_sq, norm_pole] using hs
    · simpa [inner_neg_left, real_inner_self_eq_norm_sq, norm_pole] using hs
    · exact (hxy rfl).elim

private lemma two_le_maximum (n : ℕ) {s : ℝ} (hs : -1 ≤ s) :
    2 ≤ sphericalCodeMaximum (n + 1) s := by
  classical
  have h := sphericalCodeMaximum_le_iff.mp (le_refl (sphericalCodeMaximum (n + 1) s))
    {pole n, -pole n} (antipodal_code n hs)
  simpa [Finset.card_insert_of_notMem, pole_ne_neg] using h

-- A zero vector is not admissible even when the pair constraint is vacuous.
example : ¬ IsSphericalCode (1 / 2) ({0} : Finset (EuclideanSpace ℝ (Fin 1))) := by
  intro h
  have hnorm := (isSphericalCode_iff.mp h).1 0 (Finset.mem_singleton_self 0)
  simp at hnorm

private noncomputable def corner : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2, 1 / 2]

private lemma norm_corner : ‖corner‖ = 1 := by
  have h : ‖corner‖ ^ 2 = 1 := by
    norm_num [EuclideanSpace.norm_sq_eq, corner, Fin.sum_univ_succ, Real.norm_eq_abs]
  nlinarith [norm_nonneg corner]

private lemma inner_pole_corner : ⟪pole 3, corner⟫_ℝ = 1 / 2 := by
  norm_num [pole, EuclideanSpace.inner_single_left, corner]

private lemma pole_ne_corner : pole 3 ≠ corner := by
  intro h
  have h₀ := congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0) h
  norm_num [pole, PiLp.single_apply, corner] at h₀

-- The exact distance between these unit vectors is one. Equality at the kissing cutoff is allowed.
example : IsSphericalCode (1 / 2) ({pole 3, corner} : Finset (EuclideanSpace ℝ (Fin 4))) := by
  classical
  have hdist : dist (pole 3) corner = 1 := by
    have h : dist (pole 3) corner ^ 2 = 1 := by
      rw [dist_eq_norm, norm_sub_sq_real, norm_pole, norm_corner, inner_pole_corner]
      norm_num
    nlinarith [dist_nonneg (x := pole 3) (y := corner)]
  refine isSphericalCode_half_iff.2 ⟨?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact norm_pole 3
    · exact norm_corner
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact hdist.ge
    · rw [dist_comm, hdist]
    · exact (hxy rfl).elim

-- At the smaller cutoff the same pair is forbidden, since its inner product is one half.
example : ¬ IsSphericalCode (1 / 3) ({pole 3, corner} : Finset (EuclideanSpace ℝ (Fin 4))) := by
  classical
  intro h
  have hi : ⟪pole 3, corner⟫_ℝ ≤ 1 / 3 :=
    (isSphericalCode_iff.mp h).2 (show pole 3 ∈ ({pole 3, corner} : Finset _) by simp)
      (show corner ∈ ({pole 3, corner} : Finset _) by simp) pole_ne_corner
  rw [inner_pole_corner] at hi
  norm_num at hi

-- In dimension zero there is only the zero vector, so the empty code is the only code.
example : sphericalCodeMaximum 0 (1 / 2) = 0 := by
  refine le_antisymm (sphericalCodeMaximum_le_iff.2 fun C hC ↦ ?_) zero_le
  have h : C = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun x hx ↦ by
    have hnorm := (isSphericalCode_iff.mp hC).1 x hx
    rw [Subsingleton.elim x 0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  simp [h]

-- The only unit vectors in dimension one have coordinate +1 or -1.
example : sphericalCodeMaximum 1 (1 / 2) = 2 := by
  classical
  refine le_antisymm (sphericalCodeMaximum_le_iff.2 fun C hC ↦ ?_) (two_le_maximum 0 (by norm_num))
  have hsub : C ⊆ {pole 0, -pole 0} := by
    intro x hx
    have hnorm := (isSphericalCode_iff.mp hC).1 x hx
    have hsq : x 0 ^ 2 = 1 := by
      simpa [hnorm, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] using
        (EuclideanSpace.norm_sq_eq x).symm
    have hcoord : x 0 = 1 ∨ x 0 = -1 := sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans (by norm_num))
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hcoord with hp | hm
    · left
      ext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simpa [pole, PiLp.single_apply] using hp
    · right
      ext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simpa [pole, PiLp.single_apply] using hm
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair (pole_ne_neg 0)] at hcard
  exact_mod_cast hcard

-- At cutoff -1, any point other than a chosen point must be its antipode.
private lemma maximum_antipodal (n : ℕ) : sphericalCodeMaximum (n + 1) (-1) = 2 := by
  classical
  refine le_antisymm (sphericalCodeMaximum_le_iff.2 fun C hC ↦ ?_) (two_le_maximum n le_rfl)
  obtain ⟨x, hx⟩ | hCempty := C.eq_empty_or_nonempty.symm
  · obtain ⟨hnorm, hinner⟩ := isSphericalCode_iff.mp hC
    have hsub : C ⊆ {x, -x} := by
      intro y hy
      by_cases h : y = x
      · simp [h]
      · have habs := abs_real_inner_le_norm y x
        rw [hnorm y hy, hnorm x hx, one_mul] at habs
        have hann := le_antisymm (hinner hy hx h) (abs_le.mp habs).1
        have heq := (inner_eq_neg_one_iff_of_norm_eq_one (𝕜 := ℝ)
          (hnorm y hy) (hnorm x hx)).mp hann
        simp [heq]
    have hpair : ({x, -x} : Finset _).card ≤ 2 := by
      rcases Finset.card_pair_eq_one_or_two (a := x) (b := -x) with h | h <;> simp [h]
    exact_mod_cast (Finset.card_le_card hsub).trans hpair
  · simp [hCempty]

-- Independently, the normalized logarithm of this two-point maximum is 1/n for n ≥ 1.
example : sphericalCodeRate (-1) = 0 := by
  apply sphericalCodeRate_eq_of_tendsto
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [maximum_antipodal, ENat.toNat_ofNat]
  have hlog : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by
    norm_num [Real.logb_self_eq_one]
  rw [hlog, one_div]

-- In dimension at least two, the unit sphere contains arbitrarily large finite codes at cutoff 1.
private lemma maximum_one_eq_top {n : ℕ} (hn : 2 ≤ n) : sphericalCodeMaximum n 1 = ⊤ := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  let f (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
    EuclideanSpace.single i t + EuclideanSpace.single j (Real.sqrt (1 - t ^ 2))
  have hcoord (t : ℝ) : f t i = t := by
    simp [f, hij]
  have hinj : Function.Injective f := by
    intro x y h
    simpa only [hcoord] using congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u i) h
  have hsphere : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Infinite := by
    refine ((Set.Ioo_infinite (show (0 : ℝ) < 1 from zero_lt_one)).image hinj.injOn).mono ?_
    rintro _ ⟨t, ht, rfl⟩
    have hrad : 0 ≤ 1 - t ^ 2 := by
      exact sub_nonneg.mpr (by simpa using (sq_le_sq₀ ht.1.le zero_le_one).mpr ht.2.le)
    have hsq : ‖f t‖ ^ 2 = 1 := by
      dsimp only [f]
      rw [norm_add_sq_real, EuclideanSpace.inner_single_left]
      simp [hij, PiLp.norm_single, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hrad]
    rw [Metric.mem_sphere, dist_zero_right]
    nlinarith [norm_nonneg (f t)]
  by_contra htop
  let m := (sphericalCodeMaximum n 1).toNat
  have hle : sphericalCodeMaximum n 1 ≤ (m : ℕ∞) := (ENat.natCast_toNat htop).ge
  obtain ⟨C, hC, hcard⟩ := hsphere.exists_subset_card_eq (m + 1)
  have hnorm (x) (hx : x ∈ C) : ‖x‖ = 1 := by
    simpa only [dist_zero_right] using Metric.mem_sphere.mp (hC hx)
  have hcode : IsSphericalCode 1 C := by
    refine isSphericalCode_iff.mpr ⟨hnorm, fun x hx y hy _ ↦ ?_⟩
    simpa only [hnorm x hx, hnorm y hy, one_mul] using
      (le_abs_self ⟪x, y⟫_ℝ).trans (abs_real_inner_le_norm x y)
  have h := sphericalCodeMaximum_le_iff.mp hle C hcode
  rw [hcard] at h
  exact (Nat.not_succ_le_self m) (by exact_mod_cast h)

-- The infinite maximum is sent to zero before the logarithm; this is not a growth exponent.
example : sphericalCodeRate 1 = 0 := by
  apply sphericalCodeRate_eq_of_tendsto
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  simp [maximum_one_eq_top hn]

-- The normalized logarithms alternate between one at positive even indices and zero at odd
-- indices. Both subsequences are unbounded in index, so liminf would produce the wrong answer.
example :
    let a : ℕ → ℕ := fun n ↦ if n % 2 = 0 then 2 ^ n else 1
    let v : ℕ → ℝ := fun n ↦ Real.logb 2 (a n : ℝ) / (n : ℝ)
    logCardinalityRate a = 1 ∧ liminf v atTop = 0 := by
  intro a v
  have heven (n : ℕ) (hn : 0 < n) (h : n % 2 = 0) : v n = 1 := by
    simp only [v, a, ite_eq_left h, Nat.cast_pow, Nat.cast_ofNat]
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one,
      div_self (by exact_mod_cast hn.ne')]
  have hodd (n : ℕ) (h : n % 2 ≠ 0) : v n = 0 := by
    simp [v, a, h, Real.logb_one]
  have hrange : ∀ᶠ n in atTop, 0 ≤ v n ∧ v n ≤ 1 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    by_cases h : n % 2 = 0
    · rw [heven n (by omega) h]
      exact ⟨zero_le_one, le_rfl⟩
    · rw [hodd n h]
      exact ⟨le_rfl, zero_le_one⟩
  refine ⟨logCardinalityRate_eq_of_eventually_le_of_frequently_ge
    (hrange.mono fun _ h ↦ h.2) ?_, ?_⟩
  · exact frequently_atTop.2 fun k ↦
      ⟨2 * (k + 1), by omega, (heven _ (by omega) (by omega)).ge⟩
  · have hlo := hrange.mono fun _ h ↦ h.1
    have hhi := hrange.mono fun _ h ↦ h.2
    refine le_antisymm (liminf_le_of_frequently_le ?_ ⟨0, hlo⟩)
      (le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le _ hhi) hlo)
    exact frequently_atTop.2 fun k ↦ ⟨2 * k + 1, by omega, (hodd _ (by omega)).le⟩

-- For a(n) = 2^(n²) the normalized logarithm is n, so no eventual upper bound exists.
example :
    let a : ℕ → ℕ := fun n ↦ 2 ^ (n ^ 2)
    let v : ℕ → ℝ := fun n ↦ Real.logb 2 (a n : ℝ) / (n : ℝ)
    Tendsto v atTop atTop ∧ logCardinalityRate a = 0 := by
  intro a v
  have hlog (n : ℕ) : v n = (n : ℝ) := by
    by_cases hn : n = 0
    · simp [v, hn]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    simp only [v, a, Nat.cast_pow, Nat.cast_ofNat]
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one,
      Nat.cast_pow, pow_two, mul_div_cancel_right₀ _ hn']
  have ht : Tendsto v atTop atTop := tendsto_natCast_atTop_atTop.congr fun n ↦ (hlog n).symm
  refine ⟨ht, logCardinalityRate_eq_zero_of_no_eventual_upper_bound ?_⟩
  rintro ⟨b, hb⟩
  obtain ⟨_, hn, hlt⟩ := (hb.and (ht.eventually_gt_atTop b)).exists
  exact hn.not_gt hlt

-- Client: obtain a nonempty attaining configuration and use it as a kissing configuration.
example : ∃ C : Finset (EuclideanSpace ℝ (Fin 3)),
    0 < C.card ∧ (C.card : ℕ∞) = sphericalCodeMaximum 3 (1 / 2) ∧
      (∀ x ∈ C, ‖x‖ = 1) ∧
      (C : Set (EuclideanSpace ℝ (Fin 3))).Pairwise (fun x y ↦ 1 ≤ dist x y) := by
  obtain ⟨C, hC, hcard⟩ := exists_card_eq_sphericalCodeMaximum 3 (s := 1 / 2) (by norm_num)
  have hpos : 0 < (C.card : ℕ∞) := by
    rw [hcard]
    exact sphericalCodeMaximum_pos (by decide : 0 < 3)
  exact ⟨C, by exact_mod_cast hpos, hcard, isSphericalCode_half_iff.mp hC⟩
