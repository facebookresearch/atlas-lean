/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Geometry.KLSLowerBound
public import MathlibExt.Probability.Geometry.KLSPoincareCheeger
public import MathlibExt.Probability.Geometry.StdGaussianInverseCheeger
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import MathlibExt.MeasureTheory.Integral.PrekopaLeindler
import Mathlib.Tactic.Module

/-!
# The Kannan–Lovász–Simonovits bound

`MathlibExt.Probability.KLS.kannanLovaszSimonovits1995_bound` bounds the dimensional
KLS constant by a universal constant times the square root of the dimension.
The proof uses Prékopa–Leindler for radial tails and for the expansion of sets
truncated to a ball.
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology
open MathlibExt.Probability.ThinShell

namespace MathlibExt.Probability.KLS

local notation "E" n => EuclideanSpace ℝ (Fin n)

private theorem measureReal_interpolation {n : ℕ} {μ : Measure (E n)}
    [IsProbabilityMeasure μ]
    (hμ : ∃ f : (E n) → ℝ, IsLogConcaveDensity f ∧
      μ = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    {A B D : Set (E n)} (hA : MeasurableSet A) (hB : MeasurableSet B) (hD : MeasurableSet D)
    {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    (hDmem : ∀ x ∈ A, ∀ y ∈ B, (1 - t) • x + t • y ∈ D) :
    μ.real A ^ (1 - t) * μ.real B ^ t ≤ μ.real D := by
  obtain ⟨f, ⟨hf, hf₀, hfconv⟩, hμf⟩ := hμ
  let g := fun x ↦ ENNReal.ofReal (f x)
  have hg : Measurable g := hf.ennreal_ofReal
  have hind (S : Set (E n)) (hS : MeasurableSet S) :
      (∫⁻ x, S.indicator g x) = μ S := by
    rw [lintegral_indicator hS, hμf, withDensity_apply g hS]
  have h := MathlibExt.MeasureTheory.Integral.PrekopaLeindlerWanted.prekopa_leindler
    ht ht₁ (hg.indicator hA) (hg.indicator hB) (hg.indicator hD) (by
      intro x y
      simp only [ENNReal.rpow_eq_pow]
      by_cases hx : x ∈ A
      · by_cases hy : y ∈ B
        · rw [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem (hDmem x hx y hy)]
          dsimp only [g]
          rw [ENNReal.ofReal_rpow_of_nonneg (hf₀ x) (sub_nonneg.mpr ht₁.le),
            ENNReal.ofReal_rpow_of_nonneg (hf₀ y) ht.le,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (hf₀ x) _)]
          exact ENNReal.ofReal_le_ofReal (hfconv x y t ht ht₁)
        · rw [indicator_of_notMem hy, ENNReal.zero_rpow_of_pos ht, mul_zero]
          exact zero_le
      · rw [indicator_of_notMem hx, ENNReal.zero_rpow_of_pos (sub_pos.mpr ht₁), zero_mul]
        exact zero_le)
  rw [hind A hA, hind B hB, hind D hD] at h
  simpa only [measureReal_def, ENNReal.rpow_eq_pow, ENNReal.toReal_mul, ENNReal.toReal_rpow] using
    ENNReal.toReal_mono (measure_ne_top μ D) h

private theorem central_ball_mass {n : ℕ} (hn : 0 < n) {μ : Measure (E n)}
    (hμ : IsIsotropicLogConcave μ) :
    (3 / 4 : ℝ) ≤ μ.real (closedBall 0 (2 * Real.sqrt n)) := by
  let _ : IsProbabilityMeasure μ := hμ.1
  have hi (i : Fin n) : Integrable (fun x : E n ↦ x i ^ 2) μ := by
    simpa only [pow_two] using (hμ.2.2.2 i i).1
  have hInt : Integrable (fun x : E n ↦ ‖x‖ ^ 2) μ := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    exact integrable_finsetSum _ fun i _ ↦ hi i
  have hmoment : (∫ x : E n, ‖x‖ ^ 2 ∂μ) = n := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    rw [integral_finsetSum _ fun i _ ↦ hi i]
    simp [pow_two, (hμ.2.2.2 _ _).2]
  have htail := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ fun x : E n ↦ sq_nonneg ‖x‖) hInt (4 * n)
  rw [hmoment] at htail
  have hle : μ.real (closedBall (0 : E n) (2 * Real.sqrt n))ᶜ ≤
      μ.real {x : E n | 4 * (n : ℝ) ≤ ‖x‖ ^ 2} := by
    refine measureReal_mono ?_ (measure_ne_top μ _)
    intro x hx
    change 4 * (n : ℝ) ≤ ‖x‖ ^ 2
    have hx' : 2 * Real.sqrt n < ‖x‖ := by
      simpa only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] using hx
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * Real.sqrt n) hx'.le 2
    nlinarith only [hs, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hupper : μ.real (closedBall (0 : E n) (2 * Real.sqrt n))ᶜ ≤ 1 / 4 := by
    apply hle.trans
    by_contra! h
    nlinarith
  rw [measureReal_compl isClosed_closedBall.measurableSet, probReal_univ] at hupper
  linarith

private theorem log_half_le : Real.log (1 / 2) ≤ -(1 / 2) := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  rw [one_div, Real.log_inv]
  linarith

private theorem log_mass_ge {a : ℝ} (ha : 3 / 4 ≤ a) : -(1 / 3) ≤ Real.log a := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
  norm_num at h
  exact h.trans (Real.log_le_log (by norm_num) ha)

-- A ball of mass at least three quarters controls much smaller radial tails.
private theorem radial_tail {n : ℕ} {μ : Measure (E n)} (hμ : IsIsotropicLogConcave μ)
    {R p : ℝ} (hR : 0 < R) (hball : (3 / 4 : ℝ) ≤ μ.real (closedBall 0 R))
    (hp : 0 < p) (hp₁ : p ≤ 1 / 2) :
    μ.real (closedBall (0 : E n) (12 * R * (-Real.log p)))ᶜ ≤ p ^ 2 := by
  let _ : IsProbabilityMeasure μ := hμ.1
  let L := -Real.log p
  have hL : 1 / 2 ≤ L := by
    dsimp [L]
    linarith [Real.log_le_log hp hp₁, log_half_le]
  let t := 1 / (4 * L)
  have ht : 0 < t := by dsimp [t]; positivity
  have ht₁ : t < 1 := by
    dsimp [t]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have hLt : 4 * L * t = 1 := by
    dsimp [t]
    field_simp
  let B := closedBall (0 : E n) R
  let T := (closedBall (0 : E n) (12 * R * L))ᶜ
  let D := (closedBall (0 : E n) (2 * R))ᶜ
  have hD : μ.real D ≤ 1 / 4 := by
    dsimp [D]
    rw [measureReal_compl isClosed_closedBall.measurableSet, probReal_univ]
    have hmono : μ.real B ≤ μ.real (closedBall 0 (2 * R)) :=
      measureReal_mono (closedBall_subset_closedBall (by linarith))
    linarith
  have hPL := measureReal_interpolation (μ := μ) hμ.2.1
    (A := B) (B := T) (D := D) isClosed_closedBall.measurableSet
    isClosed_closedBall.measurableSet.compl isClosed_closedBall.measurableSet.compl ht ht₁ (by
      intro x hx y hy
      have hx' : ‖x‖ ≤ R := by simpa only [B, mem_closedBall, dist_zero_right] using hx
      have hy' : 12 * R * L < ‖y‖ := by
        simpa only [T, mem_compl_iff, mem_closedBall, dist_zero_right, not_le] using hy
      have hnorm : t * ‖y‖ ≤ ‖(1 - t) • x + t • y‖ + (1 - t) * ‖x‖ := by
        have h := norm_sub_le ((1 - t) • x + t • y) ((1 - t) • x)
        simpa only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
          abs_of_nonneg (sub_nonneg.mpr ht₁.le)] using h
      have hrad : t * (12 * R * L) = 3 * R := by linear_combination (3 * R) * hLt
      have hbound : (1 - t) * ‖x‖ ≤ R :=
        (mul_le_mul_of_nonneg_left hx' (by linarith)).trans (by nlinarith)
      have hpos := mul_lt_mul_of_pos_left hy' ht
      simp only [D, mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
      linarith)
  by_contra! hT
  change p ^ 2 < μ.real T at hT
  have hTpos : 0 < μ.real T := (sq_nonneg p).trans_lt hT
  have hBpos : 0 < μ.real B := (by norm_num : (0 : ℝ) < 3 / 4).trans_le hball
  have hlogB : -(1 / 3) ≤ Real.log (μ.real B) := log_mass_ge hball
  have hlogT := Real.log_le_log (sq_pos_of_pos hp) hT.le
  rw [Real.log_pow] at hlogT
  have hlog := Real.log_le_log
    (mul_pos (Real.rpow_pos_of_pos hBpos _) (Real.rpow_pos_of_pos hTpos _)) (hPL.trans hD)
  rw [Real.log_mul (Real.rpow_pos_of_pos hBpos _).ne' (Real.rpow_pos_of_pos hTpos _).ne',
    Real.log_rpow hBpos, Real.log_rpow hTpos,
    ← (by norm_num : (1 / 2 : ℝ) ^ (2 : ℕ) = 1 / 4), Real.log_pow] at hlog
  have hb := mul_le_mul_of_nonneg_left hlogB (sub_nonneg.mpr ht₁.le)
  have ha := mul_le_mul_of_nonneg_left hlogT ht.le
  change 4 * (-Real.log p) * t = 1 at hLt
  have hfirst : -(1 / 3) ≤ (1 - t) * Real.log (μ.real B) := by
    nlinarith only [hb, ht.le]
  have hsecond : -(1 / 2) ≤ t * Real.log (μ.real T) := by
    have heq : t * ((↑(2 : ℕ) : ℝ) * Real.log p) = -(1 / 2) := by
      norm_num
      linear_combination -(1 / 2 : ℝ) * hLt
    exact heq.symm.le.trans ha
  have hupper := hlog.trans (mul_le_mul_of_nonneg_left log_half_le
    (by norm_num : (0 : ℝ) ≤ (↑(2 : ℕ) : ℝ)))
  norm_num at hupper
  linarith only [hfirst, hsecond, hupper]

-- Truncating both sides of the comparison to the same ball retains the local gain.
private theorem small_set_expansion {n : ℕ} {μ : Measure (E n)}
    (hμ : IsIsotropicLogConcave μ) {R : ℝ} (hR : 0 < R)
    (hball : (3 / 4 : ℝ) ≤ μ.real (closedBall 0 R))
    {A : Set (E n)} (hA : MeasurableSet A) (hsmall : μ.real A ≤ 1 / 2)
    {ε : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    μ.real A * ε / (84 * R) ≤ μ.real (cthickening ε A) - μ.real A := by
  let _ : IsProbabilityMeasure μ := hμ.1
  let p := μ.real A
  let U := cthickening ε A
  have hU : MeasurableSet U := isClosed_cthickening.measurableSet
  have hAU : A ⊆ U := self_subset_cthickening A
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := A)) with hp | hp
  · rw [← hp, zero_mul, zero_div, sub_zero]
    exact measureReal_nonneg
  let L := -Real.log p
  have hL : 1 / 2 ≤ L := by
    dsimp [L, p]
    linarith [Real.log_le_log hp hsmall, log_half_le]
  let r := 12 * R * L
  have hr : R ≤ r := by
    dsimp [r]
    nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hL)]
  let K := closedBall (0 : E n) r
  let B := closedBall (0 : E n) R
  have hK : MeasurableSet K := isClosed_closedBall.measurableSet
  have hBK : B ⊆ K := closedBall_subset_closedBall hr
  let q := μ.real (A ∩ K)
  have hqp : q ≤ p := measureReal_mono inter_subset_left
  have hq : p / 2 ≤ q := by
    have htail := radial_tail hμ hR hball hp hsmall
    have hsplit := measureReal_sdiff_add_inter (μ := μ) (s := A) hK
    have hle : μ.real (A \ K) ≤ μ.real Kᶜ := measureReal_mono (fun _ hx ↦ hx.2)
    change μ.real Kᶜ ≤ p ^ 2 at htail
    change μ.real (A \ K) + q = p at hsplit
    nlinarith [mul_le_mul_of_nonneg_left hsmall hp.le]
  have hqpos : 0 < q := (by linarith : 0 < p / 2).trans_le hq
  have hBpos : 0 < μ.real B := (by norm_num : (0 : ℝ) < 3 / 4).trans_le hball
  let t := ε / (r + R)
  have ht : 0 < t := div_pos hε (by linarith)
  have ht₁ : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have ht_eq : t * (r + R) = ε := div_mul_cancel₀ _ (by linarith)
  have hDmem : ∀ x ∈ A ∩ K, ∀ y ∈ B, (1 - t) • x + t • y ∈ U ∩ K := by
    intro x hx y hy
    refine ⟨mem_cthickening_of_dist_le _ x ε A hx.1 ?_, ?_⟩
    · have hx' : ‖x‖ ≤ r := by simpa only [K, mem_closedBall, dist_zero_right] using hx.2
      have hy' : ‖y‖ ≤ R := by simpa only [B, mem_closedBall, dist_zero_right] using hy
      have heq : (1 - t) • x + t • y - x = t • (y - x) := by module
      rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, abs_of_pos ht, ← ht_eq]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith only [hx', hy'])) ht.le
    · exact (convex_closedBall (0 : E n) r) hx.2 (hBK hy)
        (sub_nonneg.mpr ht₁.le) ht.le (sub_add_cancel 1 t)
  have hPL := measureReal_interpolation (μ := μ) (B := B) hμ.2.1 (hA.inter hK)
    isClosed_closedBall.measurableSet (hU.inter hK) ht ht₁ hDmem
  have hlogB : -(1 / 3) ≤ Real.log (μ.real B) := log_mass_ge hball
  have hlog : L / 3 ≤ Real.log (μ.real B) - Real.log q := by
    have hqp' := Real.log_le_log hqpos hqp
    linarith
  have hinc : q + q * (t * (L / 3)) ≤ μ.real (U ∩ K) := by
    change q ^ (1 - t) * μ.real B ^ t ≤ μ.real (U ∩ K) at hPL
    have heq : q ^ (1 - t) * μ.real B ^ t =
        q * Real.exp (t * (Real.log (μ.real B) - Real.log q)) := by
      rw [Real.rpow_def_of_pos hqpos, Real.rpow_def_of_pos hBpos, ← Real.exp_add]
      have hexponent : Real.log q * (1 - t) + Real.log (μ.real B) * t =
          Real.log q + t * (Real.log (μ.real B) - Real.log q) := by ring
      rw [hexponent, Real.exp_add, Real.exp_log hqpos]
    rw [heq] at hPL
    apply le_trans _ hPL
    rw [← mul_one_add]
    apply mul_le_mul_of_nonneg_left _ hqpos.le
    calc
      _ ≤ 1 + t * (Real.log (μ.real B) - Real.log q) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog ht.le)
      _ ≤ _ := by rw [add_comm 1]; exact Real.add_one_le_exp _
  have hscale : ε ≤ 14 * R * (t * L) := by
    rw [← ht_eq]
    dsimp only [r]
    nlinarith only [mul_nonneg (mul_nonneg hR.le ht.le) (sub_nonneg.mpr hL)]
  have hgain : p * ε / (84 * R) ≤ q * (t * (L / 3)) := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h₁ := mul_le_mul_of_nonneg_left hscale hp.le
    have h₂ := mul_le_mul_of_nonneg_right hq
      (mul_nonneg (by positivity : 0 ≤ 28 * R) (mul_nonneg ht.le (by linarith : 0 ≤ L)))
    nlinarith only [h₁, h₂]
  have hdiff : μ.real (U ∩ K) - q ≤ μ.real U - μ.real A := by
    rw [← measureReal_sdiff hAU hA]
    change μ.real (U ∩ K) - μ.real (A ∩ K) ≤ μ.real (U \ A)
    rw [← measureReal_sdiff (inter_subset_inter_left _ hAU) (hA.inter hK)]
    exact measureReal_mono (fun x hx ↦ ⟨hx.1.1, fun hxA ↦ hx.2 ⟨hxA, hx.1.2⟩⟩)
  exact hgain.trans ((by linarith : q * (t * (L / 3)) ≤ μ.real (U ∩ K) - q).trans hdiff)

private theorem set_expansion {n : ℕ} {μ : Measure (E n)}
    (hμ : IsIsotropicLogConcave μ) {R : ℝ} (hR : 0 < R)
    (hball : (3 / 4 : ℝ) ≤ μ.real (closedBall 0 R))
    {A : Set (E n)} (hA : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    min (μ.real A) (1 - μ.real A) * ε / (170 * R) ≤
      μ.real (cthickening ε A) - μ.real A := by
  let _ : IsProbabilityMeasure μ := hμ.1
  let U := cthickening ε A
  have hU : MeasurableSet U := isClosed_cthickening.measurableSet
  have hAU : A ⊆ U := self_subset_cthickening A
  have hmono := measureReal_mono (μ := μ) hAU
  by_cases hsmall : μ.real A ≤ 1 / 2
  · have h := small_set_expansion hμ hR hball hA hsmall hε hεR
    rw [min_eq_left (by linarith)]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)).trans h
  rw [min_eq_right (by linarith)]
  have hcomp : μ.real Uᶜ = 1 - μ.real U := by rw [measureReal_compl hU, probReal_univ]
  have hsmall' : μ.real Uᶜ ≤ 1 / 2 := by linarith
  have hsep : cthickening (ε / 2) Uᶜ ⊆ Aᶜ := by
    intro x hx hxA
    obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp
      (cthickening_subset_thickening' hε (by linarith : ε / 2 < ε) Uᶜ hx)
    exact hy (mem_cthickening_of_dist_le y x ε A hxA (by simpa [dist_comm] using hxy.le))
  have hle : μ.real (cthickening (ε / 2) Uᶜ) ≤ 1 - μ.real A := by
    simpa only [measureReal_compl hA, probReal_univ] using measureReal_mono (μ := μ) hsep
  have h := small_set_expansion hμ hR hball hU.compl hsmall'
    (by positivity : 0 < ε / 2) (by linarith)
  have hdiff : (1 - μ.real U) * ε ≤ 168 * R * (μ.real U - μ.real A) := by
    rw [hcomp, div_le_iff₀ (by positivity : 0 < 84 * R)] at h
    have haux : μ.real (cthickening (ε / 2) Uᶜ) - (1 - μ.real U) ≤
        μ.real U - μ.real A := by linarith
    nlinarith only [h, mul_le_mul_of_nonneg_right haux (by positivity : 0 ≤ 84 * R)]
  apply (div_le_iff₀ (by positivity)).mpr
  have hscale := mul_le_mul_of_nonneg_right hεR (sub_nonneg.mpr hmono)
  nlinarith

private theorem inverseCheegerConstant_le_of_ball {n : ℕ} {μ : Measure (E n)}
    (hμ : IsIsotropicLogConcave μ) {R : ℝ} (hR : 0 < R)
    (hball : (3 / 4 : ℝ) ≤ μ.real (closedBall 0 R)) :
    inverseCheegerConstant μ ≤ ENNReal.ofReal (170 * R) := by
  let _ : IsProbabilityMeasure μ := hμ.1
  apply ENNReal.inv_le_inv.mp
  rw [inverseCheegerConstant, inv_inv, ← ENNReal.ofReal_inv_of_pos (by positivity)]
  apply le_sInf
  rintro _ ⟨A, hA, hpos, hlt, rfl⟩
  have hmin : 0 < min (μ A) (1 - μ A) := lt_min hpos (tsub_pos_of_lt hlt)
  apply (ENNReal.le_div_iff_mul_le (Or.inl hmin.ne') (Or.inl
    (ne_top_of_le_ne_top (measure_ne_top μ A) (min_le_left _ _)))).mpr
  have hconvert : ENNReal.ofReal ((170 * R)⁻¹) * min (μ A) (1 - μ A) =
      ENNReal.ofReal (min (μ.real A) (1 - μ.real A) / (170 * R)) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_min,
      ENNReal.ofReal_sub _ measureReal_nonneg, ENNReal.ofReal_one, ofReal_measureReal,
      div_eq_mul_inv, mul_comm, ENNReal.ofReal_inv_of_pos (by positivity)]
  rw [hconvert, outerMinkowskiBoundary]
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [Ioc_mem_nhdsGT hR] with ε hε
  rw [← ofReal_measureReal (μ := μ) (s := A),
    ← ofReal_measureReal (μ := μ) (s := cthickening ε A),
    ← ENNReal.ofReal_sub _ measureReal_nonneg, ← ENNReal.ofReal_div_of_pos hε.1]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ hε.1]
  simpa only [div_mul_eq_mul_div] using set_expansion hμ hR hball hA hε.1 hε.2

/-- **Kannan–Lovász–Simonovits bound on the KLS constant.** There are a real $C > 0$ and an
integer $N \ge 3$ such that for every $n \ge N$ the dimensional KLS constant
$\psi_n \in [0, \infty]$ satisfies $\psi_n \le C \sqrt{n}$.

Source: Kannan, Lovasz and Simonovits, DCG 13 (1995), 541--560;
optimizationproblems `constants/20c.md`, KLS1995 row. -/
public theorem kannanLovaszSimonovits1995_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      dimensionalKlsConstant n ≤ ENNReal.ofReal (C * Real.sqrt n)
    := by
  refine ⟨340, by norm_num, 3, le_rfl, fun n hn ↦ ?_⟩
  have hn₀ : 0 < n := by omega
  apply sSup_le
  rintro _ ⟨μ, hμ, rfl⟩
  have hR : 0 < 2 * Real.sqrt n := by positivity
  calc
    _ ≤ ENNReal.ofReal (170 * (2 * Real.sqrt n)) :=
      inverseCheegerConstant_le_of_ball hμ hR (central_ball_mass hn₀ hμ)
    _ = _ := by congr 1; ring

end MathlibExt.Probability.KLS
