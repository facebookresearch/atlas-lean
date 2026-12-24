/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import MathlibExt.NumberTheory.LurothDiophantineApproximation
public import MathlibExt.NumberTheory.LurothDiophantineApproximationRpowLimsup
public import MathlibExt.NumberTheory.MetricDiophantineApproximation
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Khintchine's theorem

This module proves `MetaMathlibExt.volume_wellApproximableSet_khintchine`.
-/

namespace MetaMathlibExt

open Filter MeasureTheory
open scoped ENNReal

@[expose] public section

section Helpers

open Set Metric
open scoped BigOperators Topology Function NNReal

private noncomputable def denominatorCover (ψ : ℕ → ℝ) (q : ℕ) : Set ℝ :=
  ⋃ p ∈ Finset.range (q + 1), ball ((p : ℝ) / q) (ψ q / q)

private lemma mem_denominatorCover {ψ : ℕ → ℝ} (hψ : ∀ q, ψ q ≤ 1 / 2)
    {q : ℕ} (hq : 0 < q) {x : ℝ} (hx : x ∈ Ico 0 1) :
    x ∈ denominatorCover ψ q ↔ ∃ p : ℤ, |x - p / q| < ψ q / q := by
  simp only [denominatorCover, mem_iUnion, Finset.mem_range, mem_ball, Real.dist_eq]
  constructor
  · rintro ⟨p, _, hp⟩
    exact ⟨p, by simpa using hp⟩
  · rintro ⟨p, hp⟩
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have he := (abs_lt.mp hp)
    have hlo := (lt_div_iff₀ hq').mp (by linarith [he.2] : x - ψ q / q < p / q)
    have hhi := (div_lt_iff₀ hq').mp (by linarith [he.1] : (p : ℝ) / q < x + ψ q / q)
    rw [sub_mul, div_mul_cancel₀ _ hq'.ne'] at hlo
    rw [add_mul, div_mul_cancel₀ _ hq'.ne'] at hhi
    have hxlo := mul_nonneg hx.1 hq'.le
    have hxhi := mul_lt_mul_of_pos_right hx.2 hq'
    rw [one_mul] at hxhi
    have hp0 : 0 ≤ p := by
      have hp' : (-1 : ℝ) < p := by linarith [hψ q]
      have : (-1 : ℤ) < p := by exact_mod_cast hp'
      omega
    have hpq : p ≤ q := by
      have hp' : (p : ℝ) < q + 1 := by linarith [hψ q]
      have : p < (q : ℤ) + 1 := by exact_mod_cast hp'
      omega
    refine ⟨p.toNat, by omega, ?_⟩
    have hc : (p.toNat : ℝ) = p := by exact_mod_cast Int.toNat_of_nonneg hp0
    simpa only [hc] using hp

private lemma volume_denominatorCover_le (ψ : ℕ → ℝ) (q : ℕ) :
    volume (denominatorCover ψ q) ≤ 4 * ENNReal.ofReal (ψ q) := by
  cases q with
  | zero => simp [denominatorCover]
  | succ q =>
    have hq : (0 : ℝ) < (q + 1 : ℕ) := by positivity
    have hq₁ : (1 : ℝ) ≤ (q + 1 : ℕ) := by exact_mod_cast Nat.succ_pos q
    by_cases h : 0 ≤ ψ (q + 1)
    · calc
        volume (denominatorCover ψ (q + 1)) ≤ _ := measure_biUnion_finset_le _ _
        _ = ENNReal.ofReal (((q + 1 + 1 : ℕ) : ℝ) * (2 * (ψ (q + 1) / (q + 1 : ℕ)))) := by
          simp only [Real.volume_ball, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          rw [ENNReal.ofReal_mul (show 0 ≤ (((q + 1 + 1 : ℕ) : ℝ)) by positivity),
            ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (4 * ψ (q + 1)) := by
          apply ENNReal.ofReal_le_ofReal
          rw [Nat.cast_add, Nat.cast_one, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hq]
          nlinarith [mul_nonneg h (sub_nonneg.mpr hq₁)]
        _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat]
    · apply le_trans (measure_biUnion_finset_le _ _)
      have hr := div_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hq.le
      simp only [Real.volume_ball, ENNReal.ofReal_eq_zero.mpr (by linarith : 2 *
        (ψ (q + 1) / (q + 1 : ℕ)) ≤ 0), Finset.sum_const_zero, zero_le]

private lemma measurableSet_wellApproximableSet {ψ : ℕ → ℝ} :
    MeasurableSet (wellApproximableSet ψ) := by
  have he : wellApproximableSet ψ =
      Ico 0 1 ∩ ⋂ n : ℕ, ⋃ q ≥ n, ⋃ p : ℤ, ball (p / (q : ℝ)) (ψ q / q) := by
    ext x
    simp [wellApproximableSet, frequently_atTop, Real.dist_eq]
  rw [he]
  exact measurableSet_Ico.inter (.iInter fun _ ↦ .iUnion fun _ ↦
    .iUnion fun _ ↦ .iUnion fun _ ↦ isOpen_ball.measurableSet)

private lemma volume_wellApproximableSet_of_summable {ψ : ℕ → ℝ}
    (hψ0 : ∀ q, 0 ≤ ψ q) (hψ1 : ∀ q, ψ q ≤ 1 / 2) (hs : Summable ψ) :
    volume (wellApproximableSet ψ) = 0 := by
  have hsum : (∑' q, volume (denominatorCover ψ q)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (tsum_le_tsum (volume_denominatorCover_le ψ))
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg hψ0 hs]
    exact ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [ae_finite_setOfPred_mem hsum] with x hx
  rintro ⟨hxI, hfreq⟩
  have hf : ∃ᶠ q : ℕ in atTop, x ∈ denominatorCover ψ q :=
    (hfreq.and_eventually (eventually_gt_atTop 0)).mono fun q ⟨h, hq⟩ ↦
      (mem_denominatorCover hψ1 hq hxI).2 h
  obtain ⟨b, hb⟩ := hx.bddAbove
  obtain ⟨q, hq, hmem⟩ := frequently_atTop.mp hf (b + 1)
  exact (not_le_of_gt (Nat.lt_of_succ_le hq)) (hb hmem)

private noncomputable def rationalCentres (N : ℕ) : Finset ℝ := by
  classical
  exact (Finset.Ioc (N / 32) N).biUnion fun q ↦ (Finset.range (q + 1)).image fun p : ℕ ↦ (p : ℝ) / q

private lemma mem_rationalCentres {N : ℕ} {x : ℝ} :
    x ∈ rationalCentres N ↔ ∃ q : ℕ, N / 32 < q ∧ q ≤ N ∧ ∃ p : ℕ, p ≤ q ∧ (p : ℝ) / q = x := by
  classical
  simp [rationalCentres, and_assoc]

private lemma rationalCentres_subset {N : ℕ} {x : ℝ} (hx : x ∈ rationalCentres N) :
    x ∈ Icc 0 1 := by
  obtain ⟨q, hq, _, p, hp, rfl⟩ := mem_rationalCentres.mp hx
  have hq' : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  exact ⟨by positivity, (div_le_one hq').mpr (by exact_mod_cast hp)⟩

private noncomputable def separation (N : ℕ) : ℝ := 1 / (2 * (N : ℝ) ^ 2)

private lemma separation_pos {N : ℕ} (hN : 0 < N) : 0 < separation N := by
  unfold separation
  positivity

private lemma rationalCentres_separated {N : ℕ} {x y : ℝ}
    (hx : x ∈ rationalCentres N) (hy : y ∈ rationalCentres N) (hne : x ≠ y) :
    2 * separation N ≤ dist x y := by
  obtain ⟨q, hq, hqN, p, _, rfl⟩ := mem_rationalCentres.mp hx
  obtain ⟨s, hs, hsN, t, _, rfl⟩ := mem_rationalCentres.mp hy
  have hq' : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hs' : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hdiff : (p : ℝ) / q - (t : ℝ) / s =
      ((p : ℝ) * s - (t : ℝ) * q) / ((q : ℝ) * s) := by field_simp
  have hne' : (p : ℤ) * s - (t : ℤ) * q ≠ 0 := by
    intro h
    have h' : (p : ℝ) * s - (t : ℝ) * q = 0 := by exact_mod_cast h
    apply hne
    exact sub_eq_zero.mp (by rw [hdiff, h', zero_div])
  have hint : (1 : ℝ) ≤ |(p : ℝ) * s - (t : ℝ) * q| := by
    have : (1 : ℤ) ≤ |(p : ℤ) * s - (t : ℤ) * q| := Int.add_one_le_of_lt (abs_pos.mpr hne')
    exact_mod_cast this
  rw [Real.dist_eq, hdiff, abs_div, abs_of_pos (mul_pos hq' hs')]
  calc
    2 * separation N = 1 / (N : ℝ) ^ 2 := by unfold separation; ring
    _ ≤ 1 / ((q : ℝ) * s) := by
      apply one_div_le_one_div_of_le (mul_pos hq' hs')
      rw [sq]
      gcongr
    _ ≤ _ := div_le_div_of_nonneg_right hint (by positivity)

private noncomputable def balls (C : Finset ℝ) (r : ℝ) : Set ℝ :=
  ⋃ x ∈ C, ball x r

private lemma measurableSet_balls (C : Finset ℝ) (r : ℝ) : MeasurableSet (balls C r) :=
  MeasurableSet.biUnion C.finite_toSet.countable fun _ _ ↦ isOpen_ball.measurableSet

private lemma volume_balls_le (C : Finset ℝ) (r : ℝ) :
    volume (balls C r) ≤ C.card * ENNReal.ofReal (2 * r) := by
  exact (measure_biUnion_finset_le C _).trans_eq (by simp [nsmul_eq_mul])

private lemma volume_balls_eq {N : ℕ} {C : Finset ℝ} (hC : C ⊆ rationalCentres N)
    {r : ℝ} (hr : r ≤ separation N) :
    volume (balls C r) = C.card * ENNReal.ofReal (2 * r) := by
  classical
  rw [balls, measure_biUnion_finset]
  · simp [nsmul_eq_mul]
  · intro x hx y hy hxy
    exact Metric.ball_disjoint_ball (by linarith [rationalCentres_separated (hC hx) (hC hy) hxy])
  · exact fun _ _ ↦ isOpen_ball.measurableSet

private lemma dirichlet_cover {N : ℕ} (hN : 2 ≤ N) (x : ℝ) (hx : x ∈ Ico 0 1) :
    ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ x ∈ denominatorCover (fun _ ↦ 1 / (N : ℝ)) q := by
  obtain ⟨p, q, hq, hqN, h⟩ := Real.exists_int_int_abs_mul_sub_le x (n := N) (by omega)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hN' : (0 : ℝ) < N := by positivity
  have hqx : |x - p / q| * q = |(q : ℝ) * x - p| := by
    rw [← abs_of_pos hq', ← abs_mul, abs_of_pos hq', sub_mul, div_mul_cancel₀ _ hq'.ne',
      mul_comm x]
  have hh : |x - p / q| < (1 / (N : ℝ)) / q := by
    rw [lt_div_iff₀ hq', hqx]
    exact h.trans_lt (one_div_lt_one_div_of_lt hN' (by linarith))
  refine ⟨q.toNat, by omega, by omega, (mem_denominatorCover
    (ψ := fun _ ↦ 1 / (N : ℝ)) (fun _ ↦ ?_) (by omega) hx).2 ⟨p, ?_⟩⟩
  · exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN)
  · have hc : (q.toNat : ℝ) = q := by exact_mod_cast Int.toNat_of_nonneg hq.le
    simpa only [hc] using hh

-- Dirichlet's theorem covers the unit interval. The contribution of denominators
-- at most N / 32 has small measure, and the remaining balls have radius at most
-- 64 times the radius at which distinct centres give disjoint balls.
private lemma volume_coarse_lower {N : ℕ} (hN : 2 ≤ N) :
    ENNReal.ofReal (1 / 128) ≤ volume (balls (rationalCentres N) (separation N)) := by
  classical
  let bad := ⋃ q ∈ Finset.Icc 1 (N / 32), denominatorCover (fun _ ↦ 1 / (N : ℝ)) q
  let large := balls (rationalCentres N) (64 * separation N)
  have hN' : (0 : ℝ) < N := by positivity
  have hbad : volume bad ≤ (1 / 8 : ℝ≥0∞) := by
    calc
      volume bad ≤ ∑ q ∈ Finset.Icc 1 (N / 32), volume (denominatorCover (fun _ ↦ 1 / (N : ℝ)) q) :=
        measure_biUnion_finset_le _ _
      _ ≤ ∑ _q ∈ Finset.Icc 1 (N / 32), 4 * ENNReal.ofReal (1 / (N : ℝ)) :=
        Finset.sum_le_sum fun q _ ↦ volume_denominatorCover_le _ q
      _ ≤ 1 / 8 := by
        simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat (n := 4),
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
          ← ENNReal.ofReal_mul (by positivity)]
        rw [show (1 / 8 : ℝ≥0∞) = ENNReal.ofReal (1 / 8) by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]
          norm_num]
        apply ENNReal.ofReal_le_ofReal
        have hd : (32 : ℝ) * (N / 32 : ℕ) ≤ N := by
          exact_mod_cast (Nat.mul_div_le N 32)
        rw [show (↑(N / 32 : ℕ) * (4 * (1 / (N : ℝ)))) =
          (4 * ↑(N / 32 : ℕ)) / (N : ℝ) by ring, div_le_iff₀ hN']
        linarith
  have hcover : Ico (0 : ℝ) 1 ⊆ bad ∪ large := by
    intro x hx
    obtain ⟨q, hq, hqN, hball⟩ := dirichlet_cover hN x hx
    by_cases hsmall : q ≤ N / 32
    · exact Or.inl (mem_iUnion₂.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq, hsmall⟩, hball⟩)
    · right
      obtain ⟨p, hp, hd⟩ := mem_iUnion₂.mp hball
      have hc := mem_rationalCentres.mpr ⟨q, lt_of_not_ge hsmall, hqN, p, by simpa using hp, rfl⟩
      refine mem_iUnion₂.mpr ⟨_, hc, (mem_ball.mp hd).trans_le ?_⟩
      have hq' : (0 : ℝ) < q := by positivity
      have hqN' : (N : ℝ) < 32 * q := by
        exact_mod_cast (by omega : N < 32 * q)
      rw [div_div, show 64 * separation N = 32 / (N : ℝ) ^ 2 by unfold separation; ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity), sq, one_mul]
      nlinarith [mul_le_mul_of_nonneg_left hqN'.le hN'.le]
  have hsum : (1 : ℝ≥0∞) ≤ 1 / 8 + 64 * volume (balls (rationalCentres N) (separation N)) := by
    calc
      1 = volume (Ico (0 : ℝ) 1) := by simp
      _ ≤ volume (bad ∪ large) := measure_mono hcover
      _ ≤ volume bad + volume large := measure_union_le _ _
      _ ≤ _ := add_le_add hbad (by
        rw [volume_balls_eq (Finset.Subset.refl _) le_rfl]
        refine (volume_balls_le _ _).trans_eq ?_
        rw [show 2 * (64 * separation N) = 64 * (2 * separation N) by ring,
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 64)]
        simp only [ENNReal.ofReal_ofNat]
        ring)
  by_contra! h
  have ht : (64 : ℝ≥0∞) * volume (balls (rationalCentres N) (separation N)) ≤
      ENNReal.ofReal (1 / 2) := by
    refine (mul_le_mul_right h.le 64).trans_eq ?_
    rw [← ENNReal.ofReal_ofNat (n := 64), ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hh : (1 / 8 : ℝ≥0∞) + ENNReal.ofReal (1 / 2) < 1 := by
    rw [show (1 / 8 : ℝ≥0∞) = ENNReal.ofReal (1 / 8) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  exact (not_le_of_gt hh) (hsum.trans (add_le_add_right ht _))

private def scale (n : ℕ) : ℕ := 1024 ^ (n + 1)

private lemma scale_strictMono : StrictMono scale := by
  intro i j hij
  exact pow_lt_pow_right₀ (by norm_num) (by omega)

private lemma scale_ge (n : ℕ) : 1024 ≤ scale n := by
  simpa [scale] using scale_strictMono.monotone (Nat.zero_le n)

private lemma cast_scale_succ (n : ℕ) : (scale (n + 1) : ℝ) = 1024 * (scale n : ℝ) := by
  simp [scale, pow_succ, mul_comm]

private lemma sum_scale_sq_le (n : ℕ) :
    (∑ i ∈ Finset.range n, (scale i : ℝ) ^ 2) ≤ (scale n : ℝ) ^ 2 / 65536 := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
  | succ n ih =>
    rw [Finset.sum_range_succ, cast_scale_succ]
    nlinarith [sq_nonneg (scale n : ℝ)]

private lemma card_rationalCentres_le (N : ℕ) : (rationalCentres N).card ≤ (N + 1) ^ 2 := by
  classical
  unfold rationalCentres
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _q ∈ Finset.Ioc (N / 32) N, (N + 1) := by
      apply Finset.sum_le_sum
      intro q hq
      exact Finset.card_image_le.trans (by simpa using (Finset.mem_Ioc.mp hq).2)
    _ ≤ (N + 1) ^ 2 := by
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, sq]
      exact Nat.mul_le_mul_right _ ((Nat.sub_le ..).trans (Nat.le_succ _))

private noncomputable def relativeRadius (ψ : ℕ → ℝ) (n : ℕ) : ℝ :=
  min 1 (2 * (scale n : ℝ) * ψ (scale n))

private noncomputable def fineRadius (ψ : ℕ → ℝ) (n : ℕ) : ℝ :=
  separation (scale n) * relativeRadius ψ n

private lemma fineRadius_le (ψ : ℕ → ℝ) (n : ℕ) : fineRadius ψ n ≤ separation (scale n) := by
  unfold fineRadius relativeRadius
  exact mul_le_of_le_one_right (separation_pos (by have := scale_ge n; omega)).le (min_le_left ..)

private lemma fineRadius_le_approx (ψ : ℕ → ℝ) (n : ℕ) :
    fineRadius ψ n ≤ ψ (scale n) / (scale n : ℝ) := by
  have hN : (0 : ℝ) < scale n := by exact_mod_cast (by have := scale_ge n; omega : 0 < scale n)
  calc
    fineRadius ψ n ≤ separation (scale n) * (2 * (scale n : ℝ) * ψ (scale n)) :=
      mul_le_mul_of_nonneg_left (min_le_right ..) (by unfold separation; positivity)
    _ = _ := by unfold separation; field_simp

private lemma not_summable_relativeRadius {ψ : ℕ → ℝ} (hψ0 : ∀ q, 0 ≤ ψ q)
    (hψ : Antitone ψ) (hs : ¬ Summable ψ) : ¬ Summable (relativeRadius ψ) := by
  intro hr
  have hsmall : ∀ᶠ n in atTop, relativeRadius ψ n < 1 :=
    hr.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)
  have hsum : Summable (fun n ↦ 2 * (scale n : ℝ) * ψ (scale n)) := by
    apply (summable_congr_atTop (g₁ := relativeRadius ψ) ?_).mpr hr
    filter_upwards [hsmall] with n hn
    unfold relativeRadius at hn ⊢
    rcases le_or_gt (2 * (scale n : ℝ) * ψ (scale n)) 1 with h | h
    · exact (min_eq_right h).symm
    · rw [min_eq_left h.le] at hn
      exact (lt_irrefl _ hn).elim
  apply hs
  have hdiff : SuccDiffBounded 1024 scale := by
    intro n
    change scale (n + 2) - scale (n + 1) ≤ 1024 * (scale (n + 1) - scale n)
    simp only [scale, pow_succ' 1024 (_ + 1), ← Nat.mul_sub_left_distrib, le_rfl]
  apply (summable_schlomilch_iff_of_nonneg hψ0 (fun _ _ _ h ↦ hψ h)
    (fun n ↦ by have := scale_ge n; omega) scale_strictMono (by decide) hdiff).mp
  convert hsum.mul_left (1023 / 2 : ℝ) using 1
  ext n
  rw [cast_scale_succ]
  ring

private noncomputable def approximationBalls (ψ : ℕ → ℝ) (n : ℕ) : Set ℝ :=
  balls (rationalCentres (scale n)) (fineRadius ψ n)

private noncomputable def tailCover (ψ : ℕ → ℝ) (m : ℕ) : Set ℝ :=
  ⋃ n ≥ m, approximationBalls ψ n

private lemma measurableSet_tailCover (ψ : ℕ → ℝ) (m : ℕ) :
    MeasurableSet (tailCover ψ m) :=
  .iUnion fun _ ↦ .iUnion fun _ ↦ measurableSet_balls _ _

private lemma tailCover_subset (ψ : ℕ → ℝ) (m : ℕ) : tailCover ψ m ⊆ Ioo (-1) 2 := by
  intro x hx
  obtain ⟨n, _, hn⟩ := mem_iUnion₂.mp hx
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp hn
  have hc' := rationalCentres_subset hc
  have hρ : separation (scale n) ≤ 1 := by
    have hN : (1 : ℝ) ≤ scale n := by exact_mod_cast (by have := scale_ge n; omega : 1 ≤ scale n)
    unfold separation
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  rw [mem_ball, Real.dist_eq, abs_lt] at hxc
  have hr := (fineRadius_le ψ n).trans hρ
  exact ⟨by linarith [hc'.1, hxc.1], by linarith [hc'.2, hxc.2]⟩

private noncomputable def boundaryBalls (ψ : ℕ → ℝ) (i n : ℕ) : Set ℝ :=
  ⋃ c ∈ rationalCentres (scale i), ball (c - fineRadius ψ i) (2 * separation (scale n)) ∪
    ball (c + fineRadius ψ i) (2 * separation (scale n))

private lemma boundaryBalls_bound (ψ : ℕ → ℝ) (n : ℕ) :
    volume (⋃ i ∈ Finset.range n, boundaryBalls ψ i n) ≤ ENNReal.ofReal (1 / 4096) := by
  have hρ : 0 < separation (scale n) := separation_pos (by have := scale_ge n; omega)
  have hmul : ∀ i : ℕ, volume (boundaryBalls ψ i n) ≤
      ENNReal.ofReal (32 * separation (scale n) * (scale i : ℝ) ^ 2) := by
    intro i
    have hi : (1 : ℝ) ≤ scale i := by exact_mod_cast (by have := scale_ge i; omega : 1 ≤ scale i)
    have hcard : ((rationalCentres (scale i)).card : ℝ) ≤ 4 * (scale i : ℝ) ^ 2 := by
      refine (show ((rationalCentres (scale i)).card : ℝ) ≤ ((scale i : ℝ) + 1) ^ 2
        by exact_mod_cast card_rationalCentres_le (scale i)).trans ?_
      nlinarith
    calc
      _ ≤ ∑ c ∈ rationalCentres (scale i),
          (volume (ball (c - fineRadius ψ i) (2 * separation (scale n))) +
            volume (ball (c + fineRadius ψ i) (2 * separation (scale n)))) :=
        (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ measure_union_le _ _)
      _ = ENNReal.ofReal (((rationalCentres (scale i)).card : ℝ) * (8 * separation (scale n))) := by
        simp only [Real.volume_ball, Finset.sum_const, nsmul_eq_mul]
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal <| by
        nlinarith [mul_le_mul_of_nonneg_right hcard hρ.le]
  calc
    _ ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (32 * separation (scale n) * (scale i : ℝ) ^ 2) :=
      (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hmul i)
    _ ≤ _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by positivity), ← Finset.mul_sum]
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_left (sum_scale_sq_le n) (by positivity)).trans_eq ?_
      have hN : (0 : ℝ) < scale n := by exact_mod_cast (by have := scale_ge n; omega : 0 < scale n)
      unfold separation
      field_simp
      norm_num

private lemma mem_union_ball_endpoints {y z c r R : ℝ} (hz : z ∈ ball c r)
    (hyz : dist y z < R) :
    y ∈ ball c r ∪ (ball (c - r) R ∪ ball (c + r) R) := by
  rw [mem_union, mem_union]
  by_cases hy : y ∈ ball c r
  · exact Or.inl hy
  · right
    simp only [mem_ball, Real.dist_eq, abs_lt, not_and_or, not_lt] at hz hy hyz ⊢
    rcases hy with h | h
    · exact Or.inl ⟨by linarith [hz.1, hyz.1], by linarith [hyz.2]⟩
    · exact Or.inr ⟨by linarith [hyz.1], by linarith [hz.2, hyz.2]⟩

private noncomputable def freshCentres (ψ : ℕ → ℝ) (m n : ℕ) : Finset ℝ := by
  classical
  exact (rationalCentres (scale n)).filter fun c ↦
    ∀ i ∈ Finset.Ico m n, Disjoint (ball c (fineRadius ψ n)) (approximationBalls ψ i)

-- A ball whose fine version meets an earlier fine ball is covered, at the coarse
-- radius, by the tail and by small balls around the earlier interval's endpoints.
private lemma coarse_union_subset (ψ : ℕ → ℝ) (m n : ℕ) :
    balls (rationalCentres (scale n)) (separation (scale n)) ⊆
      balls (freshCentres ψ m n) (separation (scale n)) ∪
        (tailCover ψ m ∪ ⋃ i ∈ Finset.range n, boundaryBalls ψ i n) := by
  classical
  intro x hx
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp hx
  by_cases hf : c ∈ freshCentres ψ m n
  · exact Or.inl (mem_iUnion₂.mpr ⟨c, hf, hxc⟩)
  · have hf' : ¬ ∀ i ∈ Finset.Ico m n,
        Disjoint (ball c (fineRadius ψ n)) (approximationBalls ψ i) := by
      simpa [freshCentres, hc] using hf
    push Not at hf'
    obtain ⟨i, hi, hdis⟩ := hf'
    obtain ⟨z, hz, hzi⟩ := not_disjoint_iff.mp hdis
    obtain ⟨d, hd, hzd⟩ := mem_iUnion₂.mp hzi
    have hxz : dist x z < 2 * separation (scale n) := by
      calc
        dist x z ≤ dist x c + dist z c := dist_triangle_right ..
        _ < separation (scale n) + fineRadius ψ n := add_lt_add (mem_ball.mp hxc) (mem_ball.mp hz)
        _ ≤ _ := by linarith [fineRadius_le ψ n]
    right
    rcases mem_union_ball_endpoints hzd hxz with h | h
    · exact Or.inl (mem_iUnion₂.mpr ⟨i, (Finset.mem_Ico.mp hi).1, mem_iUnion₂.mpr ⟨d, hd, h⟩⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2,
        mem_iUnion₂.mpr ⟨d, hd, h⟩⟩)

private lemma volume_fresh_coarse (ψ : ℕ → ℝ) {m n : ℕ}
    (hm : volume (tailCover ψ m) < ENNReal.ofReal (1 / 512)) :
    ENNReal.ofReal (1 / 512) ≤ volume (balls (freshCentres ψ m n) (separation (scale n))) := by
  have hlo := volume_coarse_lower (N := scale n) (by have := scale_ge n; omega)
  by_contra! h
  have hb := boundaryBalls_bound ψ n
  have hle := (measure_mono (μ := volume) (coarse_union_subset ψ m n)).trans (measure_union_le _ _)
  refine (not_le_of_gt (show ENNReal.ofReal (1 / 512) +
    (ENNReal.ofReal (1 / 512) + ENNReal.ofReal (1 / 4096)) < ENNReal.ofReal (1 / 128) by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num))) ?_
  exact hlo.trans <| hle.trans <| add_le_add h.le <|
    (measure_union_le _ _).trans (add_le_add hm.le hb)

private lemma volume_fresh_fine (ψ : ℕ → ℝ) (m n : ℕ) :
    volume (balls (freshCentres ψ m n) (fineRadius ψ n)) =
      ENNReal.ofReal (relativeRadius ψ n) *
        volume (balls (freshCentres ψ m n) (separation (scale n))) := by
  classical
  have hC : freshCentres ψ m n ⊆ rationalCentres (scale n) := Finset.filter_subset _ _
  rw [volume_balls_eq hC (fineRadius_le ψ n), volume_balls_eq hC le_rfl]
  rw [fineRadius, ← mul_assoc, ENNReal.ofReal_mul (by unfold separation; positivity)]
  ring

-- If a tail had small measure, each level would retain a fixed amount of coarse
-- mass after discarding overlaps. Shrinking back to the fine radii would give
-- disjoint subsets of the tail with divergent total measure.
private lemma volume_tailCover_lower {ψ : ℕ → ℝ} (hψ0 : ∀ q, 0 ≤ ψ q)
    (hψ : Antitone ψ) (hs : ¬ Summable ψ) (m : ℕ) :
    ENNReal.ofReal (1 / 512) ≤ volume (tailCover ψ m) := by
  classical
  by_contra! hm
  let A (n : ℕ) := balls (freshCentres ψ m (m + n)) (fineRadius ψ (m + n))
  have hA (n : ℕ) : A n ⊆ approximationBalls ψ (m + n) := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨c, Finset.mem_of_mem_filter _ hc, hxc⟩
  have hdis : Pairwise (Disjoint on A) := by
    refine Pairwise.of_lt ?_
    intro i j hij
    rw [Function.onFun, disjoint_left]
    intro x hx hy
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp hy
    have h := (Finset.mem_filter.mp hc).2 (m + i) (Finset.mem_Ico.mpr (by omega : _ ∧ _))
    exact disjoint_left.mp h hxc (hA i hx)
  have hunion : (⋃ n, A n) ⊆ tailCover ψ m := by
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact mem_iUnion₂.mpr ⟨m + n, by omega, hA n hn⟩
  have hnonneg (n : ℕ) : 0 ≤ relativeRadius ψ (m + n) := by
    unfold relativeRadius
    exact le_min zero_le_one (mul_nonneg (by positivity) (hψ0 _))
  have hsum : (∑' n, ENNReal.ofReal (relativeRadius ψ (m + n) * (1 / 512))) ≠ ∞ := by
    apply ne_top_of_le_ne_top (ne_top_of_lt hm)
    calc
      _ ≤ ∑' n, volume (A n) := by
        apply tsum_le_tsum
        intro n
        dsimp [A]
        rw [ENNReal.ofReal_mul (hnonneg n), volume_fresh_fine]
        exact mul_le_mul_right (volume_fresh_coarse ψ hm) _
      _ = volume (⋃ n, A n) := (measure_iUnion hdis (fun _ ↦ measurableSet_balls _ _)).symm
      _ ≤ _ := measure_mono hunion
  let f (n : ℕ) : ℝ≥0 := Real.toNNReal (relativeRadius ψ (m + n) * (1 / 512))
  have hf (n : ℕ) : (f n : ℝ) = relativeRadius ψ (m + n) * (1 / 512) :=
    Real.coe_toNNReal _ (mul_nonneg (hnonneg n) (by norm_num))
  have hsum' := ENNReal.tsum_coe_ne_top_iff_summable_coe.mp
    (show (∑' n, (f n : ℝ≥0∞)) ≠ ∞ by exact hsum)
  simp only [hf] at hsum'
  apply not_summable_relativeRadius hψ0 hψ hs
  apply (summable_nat_add_iff m).mp
  convert hsum'.mul_right (512 : ℝ) using 1
  ext n
  ring_nf

private lemma scale_tendsto : Tendsto scale atTop atTop :=
  scale_strictMono.tendsto_atTop

private lemma separation_tendsto : Tendsto (separation ∘ scale) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ ↦ (scale n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp scale_tendsto
  have hd : Tendsto (fun n : ℕ ↦ 2 * (scale n : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hn |>.const_mul_atTop (by norm_num)
  simpa only [separation, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hd

private lemma volume_wellApproximableSet_lower {ψ : ℕ → ℝ} (hψ0 : ∀ q, 0 ≤ ψ q)
    (hψ : Antitone ψ) (hs : ¬ Summable ψ) :
    ENNReal.ofReal (1 / 512) ≤ volume (wellApproximableSet ψ) := by
  let L := ⋂ m, tailCover ψ m
  have hanti : Antitone (tailCover ψ) := by
    intro i j hij x hx
    obtain ⟨n, hnj, hn⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨n, hij.trans hnj, hn⟩
  have hL : ENNReal.ofReal (1 / 512) ≤ volume L := by
    change _ ≤ volume (⋂ m, tailCover ψ m)
    rw [hanti.measure_iInter (fun m ↦ (measurableSet_tailCover ψ m).nullMeasurableSet)
      ⟨0, ne_top_of_le_ne_top (by simp : volume (Ioo (-1 : ℝ) 2) ≠ ∞)
        (measure_mono (tailCover_subset ψ 0))⟩]
    exact le_iInf (volume_tailCover_lower hψ0 hψ hs)
  have hcover : L ⊆ wellApproximableSet ψ ∪ {1} := by
    intro x hx
    by_cases h1 : x = 1
    · exact Or.inr h1
    · left
      have ht : ∀ m, x ∈ tailCover ψ m := mem_iInter.mp hx
      have hr (ε : ℝ) (hε : 0 < ε) : ∃ m : ℕ, ∀ n ≥ m, separation (scale n) < ε :=
        eventually_atTop.mp (separation_tendsto.eventually (gt_mem_nhds hε))
      have hxI : x ∈ Ico (0 : ℝ) 1 := by
        constructor
        · by_contra! h
          obtain ⟨m, hm⟩ := hr (-x) (neg_pos.mpr h)
          obtain ⟨n, hn, hx'⟩ := mem_iUnion₂.mp (ht m)
          obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp hx'
          have hc0 := (rationalCentres_subset hc).1
          have hd := (mem_ball.mp hxc).trans_le (fineRadius_le ψ n)
          rw [Real.dist_eq, abs_lt] at hd
          linarith [hm n hn, hd.1]
        · apply lt_of_le_of_ne _ h1
          by_contra! h
          obtain ⟨m, hm⟩ := hr (x - 1) (by linarith)
          obtain ⟨n, hn, hx'⟩ := mem_iUnion₂.mp (ht m)
          obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp hx'
          have hc1 := (rationalCentres_subset hc).2
          have hd := (mem_ball.mp hxc).trans_le (fineRadius_le ψ n)
          rw [Real.dist_eq, abs_lt] at hd
          linarith [hm n hn, hd.2]
      refine ⟨hxI, frequently_atTop.mpr ?_⟩
      intro Q
      obtain ⟨m, hm⟩ := eventually_atTop.mp
        (scale_tendsto.eventually_ge_atTop (32 * Q))
      obtain ⟨n, hn, hx'⟩ := mem_iUnion₂.mp (ht m)
      obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp hx'
      obtain ⟨q, hq, hqN, p, _, rfl⟩ := mem_rationalCentres.mp hc
      have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
      refine ⟨q, by have := hm n hn; omega, p, ?_⟩
      push_cast
      have hd := (mem_ball.mp hxc).trans_le (fineRadius_le_approx ψ n)
      rw [Real.dist_eq] at hd
      exact hd.trans_le <| div_le_div₀ (hψ0 _) (hψ hqN) hq0 (by exact_mod_cast hqN)
  exact hL.trans <| (measure_mono hcover).trans (by simpa using
    (measure_union_le (μ := volume) (wellApproximableSet ψ) ({1} : Set ℝ)))

private lemma not_summable_mul_index {ψ : ℕ → ℝ} (hψ0 : ∀ q, 0 ≤ ψ q) (hψ : Antitone ψ)
    (hs : ¬ Summable ψ) {m : ℕ} (hm : 0 < m) : ¬ Summable (fun q ↦ ψ (m * q)) := by
  intro hsum
  let u (n : ℕ) := m * (n + 1)
  have hu : StrictMono u := fun _ _ hij ↦ by
    unfold u
    exact Nat.mul_lt_mul_of_pos_left (by omega) hm
  have hdiff : SuccDiffBounded 1 u := by
    intro n
    have he (k : ℕ) : u (k + 1) - u k = m := by simp [u, ← Nat.mul_sub_left_distrib]
    simp only [he, one_nsmul]
    exact le_rfl
  apply hs
  apply (summable_schlomilch_iff_of_nonneg hψ0 (fun _ _ _ h ↦ hψ h)
    (fun n ↦ by dsimp [u]; positivity) hu one_ne_zero hdiff).mp
  have hshift := (summable_nat_add_iff 1).mpr hsum
  convert hshift.mul_left (m : ℝ) using 1
  ext n
  dsimp [u]
  push_cast
  ring

-- The map x ↦ (m x - A) / D sends the rational interval to the unit interval.
-- An approximation there with denominator q pulls back to one with denominator m q.
private lemma volume_wellApproximableSet_inter_rat {ψ : ℕ → ℝ}
    (hψ0 : ∀ q, 0 ≤ ψ q) (hψ : Antitone ψ) (hs : ¬ Summable ψ)
    {a b : ℚ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ENNReal.ofReal (((b : ℝ) - a) / 512) ≤
      volume (wellApproximableSet ψ ∩ Ico (a : ℝ) b) := by
  let m := a.den * b.den
  let A : ℤ := a.num * b.den
  let D : ℤ := b.num * a.den - A
  have hm : 0 < m := Nat.mul_pos a.pos b.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have ha' : (a : ℝ) = (A : ℝ) / m := by
    rw [Rat.cast_def]
    dsimp [A, m]
    push_cast
    have ha0 : (a.den : ℝ) ≠ 0 := by exact_mod_cast a.pos.ne'
    have hb0 : (b.den : ℝ) ≠ 0 := by exact_mod_cast b.pos.ne'
    field_simp
  have hb' : (b : ℝ) = ((A : ℝ) + (D : ℝ)) / m := by
    rw [Rat.cast_def]
    dsimp [D, A, m]
    push_cast
    have ha0 : (a.den : ℝ) ≠ 0 := by exact_mod_cast a.pos.ne'
    have hb0 : (b.den : ℝ) ≠ 0 := by exact_mod_cast b.pos.ne'
    field_simp
    ring
  have hD : (0 : ℝ) < D := by
    have h : (a : ℝ) < b := by exact_mod_cast hab
    rw [ha', hb', div_lt_div_iff_of_pos_right hm'] at h
    linarith
  let φ (q : ℕ) := ψ (m * q) / (D : ℝ)
  have hφ0 (q : ℕ) : 0 ≤ φ q := div_nonneg (hψ0 _) hD.le
  have hφ : Antitone φ := fun _ _ h ↦
    div_le_div_of_nonneg_right (hψ (Nat.mul_le_mul_left m h)) hD.le
  have hsφ : ¬ Summable φ := by
    intro h
    apply not_summable_mul_index hψ0 hψ hs hm
    simpa [φ, hD.ne'] using h.mul_right (D : ℝ)
  let f (x : ℝ) := ((m : ℝ) * x - A) / (D : ℝ)
  have hpre : f ⁻¹' wellApproximableSet φ ⊆ wellApproximableSet ψ ∩ Ico (a : ℝ) b := by
    intro x hx
    obtain ⟨hyI, hyfreq⟩ := (show f x ∈ wellApproximableSet φ from hx)
    have hyx : x = ((A : ℝ) + (D : ℝ) * f x) / m := by
      dsimp [f]
      field_simp
      ring
    have hxI : x ∈ Ico (a : ℝ) b := by
      rw [ha', hb']
      constructor
      · rw [hyx]
        exact (div_le_div_iff_of_pos_right hm').mpr (by nlinarith [hyI.1])
      · rw [hyx]
        exact (div_lt_div_iff_of_pos_right hm').mpr (by nlinarith [hyI.2])
    have hx01 : x ∈ Ico (0 : ℝ) 1 :=
      ⟨(Rat.cast_nonneg.mpr ha).trans hxI.1, hxI.2.trans_le (by exact_mod_cast hb)⟩
    refine ⟨⟨hx01, frequently_atTop.mpr ?_⟩, hxI⟩
    intro Q
    obtain ⟨q, hq, p, hp⟩ := frequently_atTop.mp hyfreq (max 1 Q)
    have hq' : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hmQ : Q ≤ m * q := (le_max_right ..).trans (hq.trans (Nat.le_mul_of_pos_left _ hm))
    refine ⟨m * q, hmQ, A * q + D * p, ?_⟩
    push_cast
    have he : x - ((A : ℝ) * q + (D : ℝ) * p) / ((m : ℝ) * q) =
        ((D : ℝ) / m) * (f x - p / q) := by
      conv_lhs => rw [hyx]
      field_simp
      ring
    rw [he, abs_mul, abs_of_pos (div_pos hD hm')]
    refine (mul_lt_mul_of_pos_left hp (div_pos hD hm')).trans_eq ?_
    dsimp [φ]
    field_simp
  have hscale : volume (f ⁻¹' wellApproximableSet φ) =
      ENNReal.ofReal ((D : ℝ) / m) * volume (wellApproximableSet φ) := by
    let S := wellApproximableSet φ
    have hf : f = (fun z : ℝ ↦ (D : ℝ)⁻¹ * z) ∘
        (fun y : ℝ ↦ y + -(A : ℝ)) ∘ (fun x : ℝ ↦ (m : ℝ) * x) := by
      ext x
      dsimp [f]
      rw [div_eq_inv_mul, sub_eq_add_neg]
    rw [hf, preimage_comp, preimage_comp]
    change volume ((fun x : ℝ ↦ (m : ℝ) * x) ⁻¹'
      ((fun y : ℝ ↦ y + -(A : ℝ)) ⁻¹' ((fun z : ℝ ↦ (D : ℝ)⁻¹ * z) ⁻¹' S))) = _
    rw [Real.volume_preimage_mul_left hm'.ne', measure_preimage_add_right,
      Real.volume_preimage_mul_left (inv_ne_zero hD.ne'), inv_inv, abs_of_pos hD,
      abs_of_pos (inv_pos.mpr hm'), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    ring
  calc
    _ = ENNReal.ofReal ((D : ℝ) / m) * ENNReal.ofReal (1 / 512) := by
      rw [ha', hb', ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    _ ≤ volume (f ⁻¹' wellApproximableSet φ) := by
      rw [hscale]
      exact mul_le_mul_right (volume_wellApproximableSet_lower hφ0 hφ hsφ) _
    _ ≤ _ := measure_mono hpre

private lemma density_lower {ψ : ℕ → ℝ} (hψ0 : ∀ q, 0 ≤ ψ q)
    (hψ : Antitone ψ) (hs : ¬ Summable ψ) {x r : ℝ}
    (hr : 0 < r) (hx₀ : r < x) (hx₁ : r < 1 - x) :
    ENNReal.ofReal (1 / 1024) ≤
      volume (wellApproximableSet ψ ∩ closedBall x r) / volume (closedBall x r) := by
  have hrne : volume (closedBall x r) ≠ 0 := by
    rw [Real.volume_closedBall]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hrfin : volume (closedBall x r) ≠ ∞ := by
    rw [Real.volume_closedBall]
    exact ENNReal.ofReal_ne_top
  apply (ENNReal.le_div_iff_mul_le (Or.inl hrne) (Or.inl hrfin)).mpr
  obtain ⟨a, ha, hax⟩ := exists_rat_btwn (show x - r < x - r / 2 by linarith)
  obtain ⟨b, hbx, hb⟩ := exists_rat_btwn (show x + r / 2 < x + r by linarith)
  have ha₀ : 0 ≤ a := by
    have : (0 : ℝ) ≤ a := by linarith
    exact_mod_cast this
  have hb₁ : b ≤ 1 := by
    have : (b : ℝ) ≤ 1 := by linarith
    exact_mod_cast this
  have hab : a < b := by
    have : (a : ℝ) < b := by linarith
    exact_mod_cast this
  calc
    _ ≤ ENNReal.ofReal (((b : ℝ) - a) / 512) := by
      rw [Real.volume_closedBall, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ volume (wellApproximableSet ψ ∩ Ico (a : ℝ) b) :=
      volume_wellApproximableSet_inter_rat hψ0 hψ hs ha₀ hab hb₁
    _ ≤ _ := by
      apply measure_mono (inter_subset_inter_right _ ?_)
      rw [Real.closedBall_eq_Icc]
      exact fun y hy ↦ ⟨ha.le.trans hy.1, hy.2.le.trans hb.le⟩

private lemma volume_wellApproximableSet_of_not_summable {ψ : ℕ → ℝ}
    (hψ0 : ∀ q, 0 ≤ ψ q) (hψ : Antitone ψ) (hs : ¬ Summable ψ) :
    volume (wellApproximableSet ψ) = 1 := by
  let W := wellApproximableSet ψ
  have hW : MeasurableSet W := measurableSet_wellApproximableSet
  have hsub : W ⊆ Ico 0 1 := fun _ hx ↦ hx.1
  have hnull : volume (Ioo (0 : ℝ) 1 \ W) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume hW] with x hx
    rintro ⟨hxI, hxW⟩
    rw [indicator_of_notMem hxW] at hx
    have hε : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 1024) := ENNReal.ofReal_pos.mpr (by norm_num)
    have hsmall := hx.eventually (gt_mem_nhds hε)
    have hnear : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo 0 (min x (1 - x)) :=
      Ioo_mem_nhdsGT (lt_min hxI.1 (sub_pos.mpr hxI.2))
    obtain ⟨r, hr, hlt⟩ := (hnear.and hsmall).exists
    exact (not_le_of_gt hlt) (density_lower hψ0 hψ hs hr.1
      (hr.2.trans_le (min_le_left ..)) (hr.2.trans_le (min_le_right ..)))
  have hnull' : volume (Ico (0 : ℝ) 1 \ W) = 0 := by
    have hle : Ico (0 : ℝ) 1 \ W ⊆ (Ioo 0 1 \ W) ∪ {0} := by
      intro x hx
      rcases hx.1.1.lt_or_eq with h | h
      · exact Or.inl ⟨⟨h, hx.1.2⟩, hx.2⟩
      · exact Or.inr h.symm
    exact le_antisymm ((measure_mono hle).trans (by
      simpa [hnull] using (measure_union_le (μ := volume) (Ioo (0 : ℝ) 1 \ W) ({0} : Set ℝ))))
      (zero_le)
  apply le_antisymm ((measure_mono hsub).trans_eq (by simp))
  calc
    1 = volume (Ico (0 : ℝ) 1) := by simp
    _ = volume (W ∪ (Ico (0 : ℝ) 1 \ W)) := by rw [union_sdiff_cancel hsub]
    _ ≤ volume W := by
      simpa [hnull'] using measure_union_le (μ := volume) W (Ico (0 : ℝ) 1 \ W)

end Helpers

/-- **Khintchine's theorem.** Let $\psi : \mathbb{N} \to \mathbb{R}$ be non-increasing on all of
$\mathbb{N}$ (including $\psi(0) \ge \psi(1)$) with $0 \le \psi(q) \le 1/2$ for every $q$. If the
series $\sum_q \psi(q)$ converges, then the set $W(\psi)$ of $\psi$-well approximable numbers has
Lebesgue measure $0$; if the series diverges, then $W(\psi)$ has Lebesgue measure $1$.

The value $\psi(0)$ affects neither $W(\psi)$ nor the convergence of the series, so the
condition at $0$ costs nothing: extend by $\psi(0) = \psi(1)$.

Source: Ying Wai Lee, *Lüroth Expansions in Diophantine Approximation: Metric
Properties and Conjectures*, INTEGERS 26 (2026), Article A45, Theorem 1 (Khintchine). -/
public theorem volume_wellApproximableSet_khintchine (ψ : ℕ → ℝ)
    (hψ0 : ∀ q, 0 ≤ ψ q) (hψ1 : ∀ q, ψ q ≤ 1 / 2) (hψ : Antitone ψ) :
    (Summable ψ → volume (wellApproximableSet ψ) = 0) ∧
      (¬ Summable ψ → volume (wellApproximableSet ψ) = 1)
    := by
  exact ⟨volume_wellApproximableSet_of_summable hψ0 hψ1,
    volume_wellApproximableSet_of_not_summable hψ0 hψ⟩

end

end MetaMathlibExt
