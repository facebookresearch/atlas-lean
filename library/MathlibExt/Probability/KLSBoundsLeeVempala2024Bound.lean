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
import MathlibExt.Probability.Geometry.LogConcaveUniform
import MathlibExt.Probability.Geometry.ThinShellTensor
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MathlibExt.MeasureTheory.Integral.PrekopaLeindler

/-!
# The Lee–Vempala bound on the dimensional KLS constant

`MathlibExt.Probability.KLS.leeVempala2024_bound` gives an upper bound proportional to
the fourth root of the dimension for the inverse Cheeger constant of every isotropic
log-concave probability measure in dimension at least three.

We prove expansion for two separated sets by discrete localization. Affine changes of
density preserve the mass of the smaller set. We choose the changes to control the mass
between the sets, the second moments and the error in a quadratic midpoint inequality.
The midpoint inequality controls the spread in one direction. Further changes reduce
the spread in the perpendicular directions, giving a ball of large mass. Prékopa–Leindler
then yields expansion. Conditioning on increasing balls removes the bounded support
assumption.

Y. T. Lee and S. S. Vempala, *Eldan's stochastic localization and the KLS conjecture:
isoperimetry, concentration and mixing*, Ann. of Math. (2) 199 (2024), no. 3, 1043–1092.
-/

open MeasureTheory Filter Set Real Finset
open scoped ENNReal RealInnerProductSpace Topology
open MathlibExt.Probability.ThinShell

namespace MathlibExt.Probability.KLS

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

private def HasLaw (μ : Measure E) : Prop :=
  ∃ p : E → ℝ, IsLogConcaveDensity p ∧
    μ = volume.withDensity (fun x => ENNReal.ofReal (p x))

variable {μ : Measure (EuclideanSpace ℝ (Fin n))}
  {A B C : Set (EuclideanSpace ℝ (Fin n))} {r ε : ℝ}

private lemma interpolate [IsProbabilityMeasure μ] (h : HasLaw μ)
    (ha : MeasurableSet A) (hb : MeasurableSet B) (hc : MeasurableSet C)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hi : ∀ x ∈ A, ∀ y ∈ B, (1 - t) • x + t • y ∈ C)
    {a b : ℝ} (ha₀ : 0 < a) (hb₀ : 0 < b) (ha' : a ≤ μ.real A) (hb' : b ≤ μ.real B) :
    a * (1 + t * (log b - log a)) ≤ μ.real C := by
  obtain ⟨p, hp, hμ⟩ := h
  let f := fun x => ENNReal.ofReal (p x)
  have hf : Measurable f := hp.1.ennreal_ofReal
  have hs := sub_pos.mpr ht'
  have hpl : (μ A) ^ (1 - t) * (μ B) ^ t ≤ μ C := by
    rw [hμ, withDensity_apply _ ha, withDensity_apply _ hb, withDensity_apply _ hc,
      ← lintegral_indicator ha, ← lintegral_indicator hb, ← lintegral_indicator hc]
    refine MathlibExt.MeasureTheory.Integral.PrekopaLeindlerWanted.prekopa_leindler ht ht'
      (hf.indicator ha) (hf.indicator hb) (hf.indicator hc) ?_
    intro x y
    simp only [ENNReal.rpow_eq_pow]
    by_cases hx : x ∈ A
    · by_cases hy : y ∈ B
      · rw [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem (hi x hx y hy)]
        rw [ENNReal.ofReal_rpow_of_nonneg (hp.2.1 x) hs.le,
          ENNReal.ofReal_rpow_of_nonneg (hp.2.1 y) ht.le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (hp.2.1 x) _)]
        exact ENNReal.ofReal_le_ofReal (hp.2.2 x y t ht ht')
      · rw [indicator_of_notMem hy, ENNReal.zero_rpow_of_pos ht, mul_zero]
        exact bot_le
    · rw [indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hs, zero_mul]
      exact bot_le
  have hreal := ENNReal.toReal_mono (measure_ne_top μ C) hpl
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hreal
  refine le_trans ?_ (le_trans (mul_le_mul (Real.rpow_le_rpow ha₀.le ha' hs.le)
    (Real.rpow_le_rpow hb₀.le hb' ht.le) (by positivity) (by positivity)) hreal)
  rw [Real.rpow_def_of_pos ha₀, Real.rpow_def_of_pos hb₀, ← Real.exp_add,
    show log a * (1 - t) + log b * t = log a + t * (log b - log a) by ring,
    Real.exp_add, Real.exp_log ha₀, add_comm 1]
  exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) ha₀.le

private def Apart (A B : Set E) (ε : ℝ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, ε < dist x y

-- A large ball gives an exponential tail by interpolation. Interpolating back towards
-- that ball cancels the logarithm in the radius needed to capture half the smaller set.
private lemma expansion [IsProbabilityMeasure μ] (h : HasLaw μ)
    (ha : MeasurableSet A) (hb : MeasurableSet B) (hs : Apart A B ε)
    (hε : 0 < ε) (he : ε ≤ r) {z : E}
    (hz : 7 / 8 ≤ μ.real (Metric.closedBall z r))
    (ha₀ : 0 < μ.real A) (ha' : μ.real A ≤ 2 / 3) :
    ε * μ.real A ≤ 256 * r * μ.real (Aᶜ ∩ Bᶜ) := by
  let a := μ.real A
  let L := log (7 / 8) - log a
  have hr := hε.trans_le he
  have hl : 1 / 8 ≤ L := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < a / (7 / 8) by unfold a; positivity)
    rw [Real.log_div ha₀.ne' (by norm_num)] at hh
    unfold L a
    unfold a at hh
    linarith
  have hl₀ : 0 < L := by linarith
  let D := Metric.closedBall z (96 * L * r)
  have hd : MeasurableSet D := measurableSet_closedBall
  have hsmall : μ.real Dᶜ ≤ a / 2 := by
    by_contra! hbig
    let t := 1 / (32 * L)
    have ht : 0 < t := by unfold t; positivity
    have ht' : t < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have htl : t * (32 * L) = 1 := one_div_mul_cancel (by positivity)
    have hi (x) (hx : x ∈ Metric.closedBall z r) (y) (hy : y ∈ Dᶜ) :
        (1 - t) • x + t • y ∈ (Metric.closedBall z r)ᶜ := by
      rw [mem_compl_iff, Metric.mem_closedBall, not_le, dist_eq_norm]
      change ¬ dist y z ≤ 96 * L * r at hy
      rw [not_le, dist_eq_norm] at hy
      rw [Metric.mem_closedBall, dist_eq_norm] at hx
      rw [show (1 - t) • x + t • y - z = (1 - t) • (x - z) + t • (y - z) by module]
      have htr := mul_lt_mul_of_pos_left hy ht
      have hu := norm_sub_norm_le (t • (y - z)) (-((1 - t) • (x - z)))
      rw [sub_neg_eq_add, add_comm, norm_neg, norm_smul, norm_smul,
        Real.norm_of_nonneg ht.le, Real.norm_of_nonneg (sub_pos.mpr ht').le] at hu
      linarith [congrArg (· * r) htl, mul_nonneg ht.le (norm_nonneg (x - z))]
    have hh := interpolate h measurableSet_closedBall hd.compl measurableSet_closedBall.compl
      ht ht' hi (by norm_num) (half_pos ha₀) hz hbig.le
    rw [measureReal_compl measurableSet_closedBall, probReal_univ,
      Real.log_div ha₀.ne' (by norm_num)] at hh
    have htL : t * (log (7 / 8) - log (μ.real A)) ≤ 1 / 32 := by
      unfold L a at htl
      linarith
    have ht4 : t ≤ 1 / 4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2))
      ht.le]
  have hlarge : a / 2 ≤ μ.real (A ∩ D) := by
    have hu : A ⊆ A ∩ D ∪ Dᶜ := by tauto_set
    have hm := (measureReal_mono (μ := μ) hu).trans (measureReal_union_le _ _)
    change a ≤ _ at hm
    linarith
  let t := ε / (128 * L * r)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
  have htL : t * (128 * L * r) = ε := div_mul_cancel₀ _ (by positivity)
  have hi (x) (hx : x ∈ A ∩ D) (y) (hy : y ∈ Metric.closedBall z r) :
      (1 - t) • x + t • y ∈ (A ∩ D) ∪ (Aᶜ ∩ Bᶜ) := by
    by_cases hm : (1 - t) • x + t • y ∈ A
    · exact Or.inl ⟨hm, convex_closedBall z _ hx.2
        (Metric.closedBall_subset_closedBall (by nlinarith : r ≤ 96 * L * r) hy)
        (sub_pos.mpr ht').le ht.le (sub_add_cancel 1 t)⟩
    refine Or.inr ⟨hm, fun hy' => (hs x hx.1 _ hy').not_ge ?_⟩
    rw [dist_eq_norm, show x - ((1 - t) • x + t • y) = t • (x - y) by module,
      norm_smul, Real.norm_of_nonneg ht.le, ← dist_eq_norm, ← htL]
    apply mul_le_mul_of_nonneg_left _ ht.le
    have hx' : dist x z ≤ 96 * L * r := hx.2
    have hy' : dist y z ≤ r := hy
    nlinarith [dist_triangle_right x y z]
  have hm := (interpolate h (ha.inter hd) measurableSet_closedBall
    ((ha.inter hd).union (ha.compl.inter hb.compl)) ht ht' hi
    ((half_pos ha₀).trans_le hlarge) (by norm_num) le_rfl hz).trans (measureReal_union_le _ _)
  have hlog := Real.log_le_log ((half_pos ha₀).trans_le hlarge)
    (measureReal_mono (μ := μ) (inter_subset_left (s := A) (t := D)))
  have hmul := mul_le_mul hlarge
    (mul_le_mul_of_nonneg_left (show L ≤ log (7 / 8) - log (μ.real (A ∩ D)) by
      unfold L a; linarith) ht.le) (by positivity) (measureReal_nonneg)
  have hgap : a / 2 * (t * L) ≤ μ.real (Aᶜ ∩ Bᶜ) := by linarith
  change ε * a ≤ _
  linarith [mul_le_mul_of_nonneg_right hgap hr.le, congrArg (· * a) htL]

private lemma cheeger_of_expansion [IsProbabilityMeasure μ] (hr : 0 < r)
    (hexp : ∀ (A B : Set E) (ε : ℝ), MeasurableSet A → MeasurableSet B → Apart A B ε →
      0 < ε → ε ≤ r → 0 < μ.real A → μ.real A ≤ 1 / 2 →
      ε * μ.real A ≤ 327680 * r * μ.real (Aᶜ ∩ Bᶜ)) :
    inverseCheegerConstant μ ≤ ENNReal.ofReal (327681 * r) := by
  apply ENNReal.inv_le_iff_inv_le.mpr
  apply le_sInf
  rintro v ⟨A, ha, hp, hlt, rfl⟩
  have ha₀ : 0 < μ.real A := ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  have hmin : 0 < min (μ A) (1 - μ A) := lt_min hp (tsub_pos_of_lt hlt)
  have hfin : min (μ A) (1 - μ A) ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ne_top μ A) (min_le_left _ _)
  rw [ENNReal.le_div_iff_mul_le (.inl hmin.ne') (.inl hfin)]
  refine le_liminf_of_le (h := ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)]
    with ε he he'
  have hε : 0 < ε := he
  have her : ε ≤ r := le_of_lt he'
  let D := Metric.cthickening ε A
  have hd : MeasurableSet D := Metric.isClosed_cthickening.measurableSet
  have haD : A ⊆ D := fun x hx => Metric.mem_cthickening_of_dist_le x x ε A hx
    (by simpa using hε.le)
  have hsep : Apart A Dᶜ ε := by
    intro x hx y hy
    exact lt_of_not_ge fun hn => hy (Metric.mem_cthickening_of_dist_le y x ε A hx
      ((dist_comm y x).trans_le hn))
  have hdif : μ.real (Aᶜ ∩ (Dᶜ)ᶜ) = μ.real D - μ.real A := by
    rw [compl_compl, inter_comm]
    exact measureReal_sdiff haD ha
  have hgap := sub_nonneg.mpr (measureReal_mono (μ := μ) haD)
  have haux : ε * min (μ.real A) (1 - μ.real A) ≤ 327681 * r * (μ.real D - μ.real A) := by
    rcases le_total (μ.real A) (1 / 2) with hh | hh
    · have h := hexp A Dᶜ ε ha hd.compl hsep hε her ha₀ hh
      rw [hdif] at h
      exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hε.le).trans
        (by linarith [mul_nonneg hr.le hgap])
    · have hb : ε * μ.real Dᶜ ≤ 327680 * r * (μ.real D - μ.real A) := by
        rcases (measureReal_nonneg (μ := μ) (s := Dᶜ)).eq_or_lt with h0 | h0
        · rw [← h0, mul_zero]
          exact mul_nonneg (by positivity) hgap
        have hb : μ.real Dᶜ ≤ 1 / 2 := by
          rw [measureReal_compl hd, probReal_univ]
          linarith
        rw [← hdif, inter_comm]
        exact hexp Dᶜ A ε hd.compl ha
          (fun x hx y hy => (hsep y hy x hx).trans_eq (dist_comm y x)) hε her h0 hb
      rw [measureReal_compl hd, probReal_univ] at hb
      exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hε.le).trans
        (by linarith [mul_le_mul_of_nonneg_right her hgap])
  have hk : 0 < 327681 * r := by positivity
  have hki := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hk).ne'
  rw [ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr hε).ne')
    (.inl ENNReal.ofReal_ne_top)]
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hk.le,
    ENNReal.toReal_ofReal hε.le, ENNReal.toReal_min (measure_ne_top _ _) (by finiteness),
    ENNReal.toReal_sub_of_le hlt.le ENNReal.one_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_sub_of_le (measure_mono haD) (measure_ne_top _ _), mul_assoc,
    inv_mul_le_iff₀ hk, mul_comm _ ε]
  exact haux

noncomputable section
local notation "F" => EuclideanSpace ℝ (Fin n × Fin n)

private def basisVec (i : Fin n) : E := EuclideanSpace.single i 1

private lemma coord (i : Fin n) (x : E) : ⟪basisVec i, x⟫ = x i := by
  simp [basisVec, EuclideanSpace.inner_single_left]

private def frame (u : E) (i : Fin n) := basisVec i - u i • u

private lemma projected {u : E} (hu : ‖u‖ = 1) (x : E) :
    ∑ i, ⟪frame u i, x⟫ ^ 2 = ‖x‖ ^ 2 - ⟪u, x⟫ ^ 2 := by
  have hh : (∑ i, x i * u i) = ⟪u, x⟫ := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [frame, inner_sub_left, coord, real_inner_smul_left]
  calc
    _ = ∑ i, (x i ^ 2 - (x i * u i) * (2 * ⟪u, x⟫) + u i ^ 2 * ⟪u, x⟫ ^ 2) :=
      sum_congr rfl fun i _ => by ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, hh,
        ← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq, hu]
      ring

private lemma frame_bound {u : E} (hu : ‖u‖ = 1) (i : Fin n) : ‖frame u i‖ ≤ 1 := by
  have h : ‖basisVec i‖ = 1 := by simp [basisVec, EuclideanSpace.single]
  unfold frame
  apply le_of_sq_le_sq _ zero_le_one
  rw [norm_sub_sq_real, h, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs,
    real_inner_smul_right, coord]
  nlinarith

private def rankVec (x : E) : F := WithLp.toLp 2 fun p => x p.1 * x p.2

private lemma rank_inner (x y : E) : ⟪rankVec x, rankVec y⟫ = ⟪x, y⟫ ^ 2 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    star_trivial, Fintype.sum_prod_type, rankVec]
  rw [sq, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

private lemma rank_norm (x : E) : ‖rankVec x‖ = ‖x‖ ^ 2 := by
  have h := rank_inner x x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _)).mp h

-- The projected coordinate directions form a tight frame on the orthogonal complement
-- of u. This tensor records the difference between one direction and their average.
private def errorStep (u : E) (i : Fin n) : F :=
  (n : ℝ) • rankVec (frame u i) - ∑ j, rankVec (frame u j)

private lemma error_cancel (u : E) : ∑ i, errorStep u i = 0 := by
  simp [errorStep, ← Finset.smul_sum, ← Nat.cast_smul_eq_nsmul ℝ]

private lemma error_bound {u : E} (hu : ‖u‖ = 1) (i : Fin n) :
    ‖errorStep u i‖ ≤ 2 * n := by
  have hh (j : Fin n) : ‖rankVec (frame u j)‖ ≤ 1 := by
    rw [rank_norm]
    exact pow_le_one₀ (norm_nonneg _) (frame_bound hu _)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hs := (norm_sum_le univ (fun j => rankVec (frame u j))).trans
    (sum_le_sum (fun j _ => hh j))
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
  nlinarith [mul_le_mul_of_nonneg_left (hh i) (Nat.cast_nonneg (α := ℝ) n)]

private def mean (μ : Measure E) : E := ∫ x, x ∂μ

private def cov (μ : Measure E) (f : E → ℝ) : E :=
  ∫ x, f x • (x - mean μ) ∂μ

private def weight (μ : Measure E) (v : E) (s : ℝ) (x : E) :=
  1 + s * ⟪v, x - mean μ⟫

private def tilt (μ : Measure E) (v : E) (s : ℝ) :=
  μ.withDensity fun x => ENNReal.ofReal (weight μ v s x)

private def cost (t : ℝ) (M : F) (d : E → ℝ) (x y : E) :=
  t * ‖x - y‖ ^ 2 + ⟪M, rankVec (x - y)⟫ - d x - d y

-- The midpoint gain has an isotropic part t, a matrix error M and a pointwise loss d.
-- The latter accumulates the contributions of directions omitted to preserve set mass.
private structure Law (μ : Measure E) (R t : ℝ) (M : F) (d : E → ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  bounded : ∀ᵐ x ∂μ, ‖x‖ ≤ R
  dc : Continuous d
  dp : ∀ x, 0 ≤ d x
  density : ∃ p : E → ℝ, IsLogConcaveDensity p ∧
    μ = volume.withDensity (fun x => ENNReal.ofReal (p x)) ∧
    (∀ x, p x ≠ 0 → ‖x‖ ≤ R) ∧
    ∀ x y, p x * p y * exp (cost t M d x y) ≤ p ((1 / 2 : ℝ) • (x + y)) ^ 2

variable {R t s : ℝ} {M : EuclideanSpace ℝ (Fin n × Fin n)}
  {d : EuclideanSpace ℝ (Fin n) → ℝ} {v : EuclideanSpace ℝ (Fin n)}
  (H : Law μ R t M d)

include H

private lemma Law.int {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → G} (hf : Continuous f) : Integrable f μ := by
  have := H.prob
  have hc : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R := by simpa using H.bounded
  have hh := hf.continuousOn.integrableOn_compact (μ := μ) (isCompact_closedBall 0 R)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hc] at hh

private lemma Law.mean_bound : ‖mean μ‖ ≤ R := by
  have := H.prob
  simpa [mean] using norm_integral_le_of_norm_le_const (f := fun x => x) H.bounded

private lemma Law.small (hv : ‖v‖ ≤ 1) (hs : |s| * (2 * R) ≤ 1)
    {x : E} (hx : ‖x‖ ≤ R) : |s * ⟪v, x - mean μ⟫| ≤ 1 := by
  rw [abs_mul]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg s)) hs
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hv).trans
      ((norm_sub_le _ _).trans (by linarith [H.mean_bound])))

private lemma Law.change_integral (hv : ‖v‖ ≤ 1) (hs : |s| * (2 * R) ≤ 1)
    {f : E → ℝ} (hi : Integrable f μ)
    (hj : Integrable (fun x => f x • (x - mean μ)) μ) :
    (∫ x, f x ∂tilt μ v s) = (∫ x, f x ∂μ) + s * ⟪v, cov μ f⟫ := by
  have hw : Continuous (weight μ v s) := by unfold weight; fun_prop
  rw [tilt, integral_withDensity_eq_integral_toReal_smul hw.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), cov, ← integral_inner hj,
    ← integral_const_mul, ← integral_add hi ((hj.const_inner v).const_mul _)]
  apply integral_congr_ae
  filter_upwards [H.bounded] with x hx
  have hn : 0 ≤ weight μ v s x := by
    unfold weight
    linarith [(abs_le.mp (H.small hv hs hx)).1]
  rw [ENNReal.toReal_ofReal hn, smul_eq_mul, real_inner_smul_right, weight]
  ring

private lemma Law.change_set (hv : ‖v‖ ≤ 1) (hs : |s| * (2 * R) ≤ 1)
    (ha : MeasurableSet A) :
    (tilt μ v s).real A = μ.real A + s * ⟪v, cov μ (A.indicator 1)⟫ := by
  have := H.prob
  rw [← integral_indicator_one ha, ← integral_indicator_one (μ := μ) ha]
  apply H.change_integral hv hs ((integrable_const (1 : ℝ)).indicator ha)
  convert (H.int (f := fun x => x - mean μ) (by fun_prop)).indicator ha using 1
  ext x
  by_cases hx : x ∈ A <;> simp [hx]

omit H in
private lemma orthogonal (hn : 0 < n) :
    ∃ u : E, ‖u‖ = 1 ∧ ∀ i, ⟪frame u i, cov μ (A.indicator 1)⟫ = 0 := by
  let b := cov μ (A.indicator 1)
  by_cases h : b = 0
  · exact ⟨basisVec ⟨0, hn⟩, by simp [basisVec, EuclideanSpace.single],
      fun i => by change ⟪_, b⟫ = 0; simp [h]⟩
  let u := ‖b‖⁻¹ • b
  have hp : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr h
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hp]
  refine ⟨u, hu, fun i => ?_⟩
  change ⟪frame u i, b⟫ = 0
  have hbu : b = ‖b‖ • u := (smul_inv_smul₀ hp b).symm
  conv_lhs => rhs; rw [hbu]
  rw [real_inner_smul_right, frame, inner_sub_left, coord, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hu]
  ring

omit H in
private lemma gain {a b k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ 2) (hb' : b ≤ 2)
    (hk : k ≤ (a - b) ^ 2 / 32) :
    a * b * exp k ≤ ((a + b) / 2) ^ 2 := by
  rw [← le_div_iff₀ (exp_pos k), div_eq_mul_inv, ← exp_neg]
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-k)) (sq_nonneg ((a+b)/2))
  have h1 : ((a+b)/2)^2 ≤ 4 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hk (sq_nonneg ((a+b)/2)),
    mul_le_mul_of_nonneg_right h1 (sq_nonneg (a-b)), sq_nonneg (a-b)]

private lemma Law.updated (hv : ‖v‖ ≤ 1) (hs : |s| * (2 * R) ≤ 1)
    {w : ℝ} {N : F} {e : E → ℝ} (he : Continuous e) (he' : ∀ x, 0 ≤ e x)
    (hc : ∀ x y, cost w N e x y ≤ cost t M d x y + (s * ⟪v, x - y⟫) ^ 2 / 32) :
    Law (tilt μ v s) R w N e := by
  have := H.prob
  have hw : Continuous (weight μ v s) := by unfold weight; fun_prop
  have hw' (x) (hx : ‖x‖ ≤ R) : 0 ≤ weight μ v s x ∧ weight μ v s x ≤ 2 := by
    unfold weight
    constructor <;> linarith [(abs_le.mp (H.small hv hs hx)).1, (abs_le.mp (H.small hv hs hx)).2]
  have hp : IsProbabilityMeasure (tilt μ v s) := by
    have hi := H.change_integral hv hs (integrable_const (1 : ℝ))
      (H.int (f := fun x => (1 : ℝ) • (x - mean μ)) (by fun_prop))
    have hz : cov μ (fun _ => 1) = 0 := by
      simp [cov, integral_sub (H.int (f := fun x => x) continuous_id) (integrable_const _), mean]
    refine ⟨(ENNReal.toReal_eq_one_iff _).mp ?_⟩
    simpa [hz, Measure.real] using hi
  refine ⟨hp, (withDensity_absolutelyContinuous _ _).ae_le H.bounded, he, he', ?_⟩
  obtain ⟨p, h, hm, hb, hd⟩ := H.density
  let q := fun x => p x * weight μ v s x
  have hq (x) : 0 ≤ q x := by
    by_cases hx : p x = 0
    · simp [q, hx]
    exact mul_nonneg (h.2.1 _) (hw' x (hb x hx)).1
  have hwc (x y : E) (a b : ℝ) (hab : a + b = 1) :
      weight μ v s (a • x + b • y) = a * weight μ v s x + b * weight μ v s y := by
    simp only [weight, inner_sub_right, inner_add_right, real_inner_smul_right]
    linear_combination (s * ⟪v, mean μ⟫ - 1) * hab
  refine ⟨q, ⟨h.1.mul hw.measurable, hq, ?_⟩, ?_, fun x hx =>
    hb x (left_ne_zero_of_mul hx), ?_⟩
  · intro x y a ha ha'
    have ha₁ := sub_pos.mpr ha'
    by_cases hx : p x = 0
    · simpa [q, hx, Real.zero_rpow ha₁.ne'] using hq ((1-a) • x + a • y)
    by_cases hy : p y = 0
    · simpa [q, hy, Real.zero_rpow ha.ne'] using hq ((1-a) • x + a • y)
    have hx' := (hw' x (hb x hx)).1
    have hy' := (hw' y (hb y hy)).1
    change q x ^ (1 - a) * q y ^ a ≤ _
    unfold q
    rw [Real.mul_rpow (h.2.1 _) hx', Real.mul_rpow (h.2.1 _) hy', mul_mul_mul_comm,
      hwc _ _ _ _ (sub_add_cancel _ _)]
    exact mul_le_mul (h.2.2 x y a ha ha')
      (Real.geom_mean_le_arith_mean2_weighted ha₁.le ha.le hx' hy' (sub_add_cancel _ _))
      (by positivity) (h.2.1 _)
  · unfold tilt
    conv_lhs => lhs; rw [hm]
    rw [← withDensity_mul _ h.1.ennreal_ofReal hw.measurable.ennreal_ofReal]
    congr 1; ext x; simp [q, ENNReal.ofReal_mul (h.2.1 x)]
  · intro x y
    by_cases hx : p x = 0
    · simp [q, hx, sq_nonneg]
    by_cases hy : p y = 0
    · simp [q, hy, sq_nonneg]
    have ha := hw' x (hb x hx)
    have hb' := hw' y (hb y hy)
    have he := gain ha.1 hb'.1 ha.2 hb'.2 (k := cost w N e x y - cost t M d x y) (by
      rw [show weight μ v s x - weight μ v s y = s * ⟪v, x - y⟫ by
        simp only [weight, inner_sub_right]; ring]
      linarith [hc x y])
    unfold q
    rw [mul_pow, smul_add, hwc _ _ _ _ (by norm_num), ← smul_add,
      show (1/2:ℝ) * weight μ v s x + 1/2 * weight μ v s y =
        (weight μ v s x + weight μ v s y) / 2 by ring]
    refine le_trans ?_ (mul_le_mul (hd x y) he
      (mul_nonneg (mul_nonneg ha.1 hb'.1) (exp_pos _).le) (sq_nonneg _))
    rw [mul_mul_mul_comm (p x * p y), ← exp_add, add_sub_cancel]
    exact le_of_eq (by ring)

private lemma Law.inner_cov (v : E) {f : E → ℝ} (hf : Continuous f) :
    ⟪v, cov μ f⟫ = (∫ x, ⟪v, x⟫ * f x ∂μ) - (∫ x, f x ∂μ) * ⟪v, mean μ⟫ := by
  rw [cov, ← integral_inner (H.int (f := fun x => f x • (x - mean μ)) (by fun_prop)),
    ← integral_mul_const, ← integral_sub (H.int (by fun_prop)) (H.int (by fun_prop))]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by dsimp; rw [real_inner_smul_right, inner_sub_right]; ring

private lemma Law.mean_coord (k : Fin n) : mean μ k = ∫ x, x k ∂μ := by
  rw [← coord, mean, ← integral_inner (H.int (f := fun x => x) continuous_id)]
  simp_rw [coord]

private lemma Law.mid : MidpointBound μ 0 := by
  have := H.prob
  obtain ⟨p, hp, h, _⟩ := H.density
  have h0 : shellTilt (0 : E) 0 = 0 := by ext; simp [shellTilt]
  simpa [h0] using hp.midpointBound_tilted h 0 0

private def rate (μ : Measure E) (v : E) :=
  ∑ i, ∑ j, ⟪v, cov μ (fun x => x i * x j)⟫ ^ 2

private lemma Law.rate_sum {u : E} (hu : ‖u‖ = 1) :
    (∑ k, rate μ (frame u k)) ≤ 1154 * √(secondMass μ) * secondMass μ := by
  have := H.prob
  have hb : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R := by simpa using H.bounded
  refine le_trans ?_ (H.mid.sum_covariance_sq_le le_rfl (isCompact_closedBall _ R) hb)
  unfold rate
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [projected hu]
  refine (sub_le_self _ (sq_nonneg _)).trans_eq ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  refine sum_congr rfl fun k _ => ?_
  rw [← coord, H.inner_cov _ (by fun_prop), coord, H.mean_coord]
  simp_rw [coord]

private lemma Law.moment {u : E} (hu : ‖u‖ = 1) :
    (∫ x, ⟪u, x⟫ ^ 2 ∂μ) ≤ √(secondMass μ) := by
  have := H.prob
  have hb : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R := by simpa using H.bounded
  let f (x : E) := ⟪u, x⟫
  let m := ∫ x, f x • x ∂μ
  have hi := H.int (f := fun x => f x • x) (by unfold f; fun_prop)
  have he (k : Fin n) : m k = ∫ x, x k * f x ∂μ := by
    rw [← coord, ← integral_inner hi]
    simp_rw [real_inner_smul_right, coord, mul_comm (f _)]
  have hm : ‖m‖ ^ 2 ≤ √(secondMass μ) * ∫ x, f x ^ 2 ∂μ := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp_rw [he]
    exact weighted_firstMoment_sq_le (isCompact_closedBall _ R) hb (by unfold f; fun_prop)
  have hg : (∫ x, f x ^ 2 ∂μ) ≤ ‖m‖ := by
    have h := real_inner_le_norm u m
    rw [hu, one_mul, ← integral_inner hi] at h
    simpa [real_inner_smul_right, f, sq] using h
  change (∫ x, f x ^ 2 ∂μ) ≤ _
  nlinarith [Real.sqrt_nonneg (secondMass μ), integral_nonneg (μ := μ)
    (f := fun x => f x ^ 2) (fun _ => sq_nonneg _)]

private lemma Law.drift (hv : ‖v‖ ≤ 1) (hs : |s| * (2 * R) ≤ 1)
    {f : E → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂tilt μ v s) = (∫ x, f x ∂μ) + s * ⟪v, cov μ f⟫ :=
  H.change_integral hv hs (H.int hf) (H.int (by fun_prop))

private lemma Law.mass_pair (hv : ‖v‖ ≤ 1) (hs : |s| * (2 * R) ≤ 1) :
    secondMass (tilt μ v s) + secondMass (tilt μ v (-s)) =
      2 * (secondMass μ + s ^ 2 * rate μ v) := by
  have hs' : |-s| * (2 * R) ≤ 1 := by rwa [abs_neg]
  unfold secondMass rate
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [H.drift hv hs (by fun_prop), H.drift hv hs' (by fun_prop)]
  ring

private def fee (B : Set E) (k : ℝ) (d : E → ℝ) (μ : Measure E) :=
  k * μ.real B + ∫ x, d x ∂μ

variable {k a : ℝ} {u : EuclideanSpace ℝ (Fin n)}

private lemma Law.fee_pair (hv : ‖v‖ ≤ 1) (hs : |s| * (2 * R) ≤ 1)
    (hb : MeasurableSet B) {e : E → ℝ} (he : Continuous e) (k : ℝ) :
    fee B k e (tilt μ v s) + fee B k e (tilt μ v (-s)) = 2 * fee B k e μ := by
  have hs' : |-s| * (2 * R) ≤ 1 := by rwa [abs_neg]
  unfold fee
  rw [H.change_set hv hs hb, H.change_set hv hs' hb, H.drift hv hs he, H.drift hv hs' he]
  ring

private lemma Law.fee_pos (B : Set E) (hk : 0 ≤ k) : 0 ≤ fee B k d μ :=
  add_nonneg (mul_nonneg hk measureReal_nonneg) (integral_nonneg H.dp)

private def penalty (d : E → ℝ) (a : ℝ) (u : E) (x : E) := d x + 2 * a * ⟪u, x⟫ ^ 2

private lemma Law.penalty_le (B : Set E) (k : ℝ) (hu : ‖u‖ = 1) (ha : 0 ≤ a) :
    fee B k (penalty d a u) μ ≤ fee B k d μ + 2 * a * √(secondMass μ) := by
  unfold fee penalty
  rw [integral_add (H.int H.dc) (H.int (by fun_prop)), integral_const_mul, ← add_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (H.moment hu) (by positivity))

private lemma Law.advance (hu : ‖u‖ = 1) (i : Fin n) (hs : |s| * (2 * R) ≤ 1)
    (ha : 0 ≤ a) (he : s ^ 2 = 32 * n * a) :
    Law (tilt μ (frame u i) s) R (t + a) (M + a • errorStep u i) (penalty d a u) := by
  apply H.updated (frame_bound hu i) hs (by exact H.dc.add (by fun_prop))
    (fun x => add_nonneg (H.dp _) (by positivity))
  intro x y
  simp only [cost, inner_add_left, real_inner_smul_left, errorStep, inner_sub_left,
    sum_inner, rank_inner, projected hu, mul_pow, he]
  simp only [inner_sub_right]
  linarith only [mul_nonneg ha (sq_nonneg (⟪u, x⟫ + ⟪u, y⟫))]

private def scale (n : ℕ) : ℝ := 10000000000000000 * (n : ℝ) ^ 2

private def energy (B : Set E) (k : ℝ) (d : E → ℝ) (μ : Measure E) (M : F) :=
  n * fee B k d μ + secondMass μ + scale n * ‖M‖ ^ 2

-- Average over the frame to pick one direction. The cross terms with the old matrix
-- cancel, and the sum of the rates is bounded by the third moment estimate.
private lemma Law.choose (hn : 0 < n) (hu : ‖u‖ = 1) (ha : 0 ≤ a)
    (he : s ^ 2 = 32 * n * a) (hsmall : scale n * a * (2 * n) ^ 2 ≤ 1) (M₀ : F) :
    ∃ i, s ^ 2 * rate μ (frame u i) + scale n * ‖M₀ + a • errorStep u i‖ ^ 2 ≤
      32 * a * (1154 * √(secondMass μ) * secondMass μ) + scale n * ‖M₀‖ ^ 2 + a := by
  let instLocalAuto1 : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hm : 0 ≤ scale n := by unfold scale; positivity
  have hb (i : Fin n) : scale n * ‖M₀ + a • errorStep u i‖ ^ 2 ≤
      scale n * ‖M₀‖ ^ 2 + a + 2 * scale n * a * ⟪M₀, errorStep u i⟫ := by
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg ha, real_inner_smul_right]
    have hh := (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (error_bound hu i) 2) (mul_nonneg hm ha)).trans hsmall
    linarith [mul_le_mul_of_nonneg_left hh ha]
  by_contra! h
  have ht := sum_lt_sum_of_nonempty (univ_nonempty (α := Fin n)) (fun i _ => (h i).trans_le
    (add_le_add le_rfl (hb i)))
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_sum, ← inner_sum, error_cancel, inner_zero_right, mul_zero, add_zero] at ht
  rw [he] at ht
  linarith [mul_le_mul_of_nonneg_left (H.rate_sum hu) (by positivity : 0 ≤ 32 * n * a)]

private lemma Law.step (hn : 0 < n) (ha : 0 ≤ a) (hs : |s| * (2 * R) ≤ 1)
    (he : s ^ 2 = 32 * n * a) (hsmall : scale n * a * (2 * n) ^ 2 ≤ 1)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (k : ℝ) (hm : secondMass μ ≤ 5 * n) :
    ∃ ν N e, Law ν R (t + a) N e ∧ ν.real A = μ.real A ∧
      energy B k e ν N ≤ energy B k d μ M + 10000000 * n * √(n : ℝ) * a := by
  obtain ⟨u, hu, ho⟩ := orthogonal (μ := μ) (A := A) hn
  obtain ⟨i, hi⟩ := H.choose hn hu ha he hsmall M
  let v := frame u i
  have hv : ‖v‖ ≤ 1 := frame_bound hu _
  let e := penalty d a u
  let N := M + a • errorStep u i
  have hs' : |-s| * (2 * R) ≤ 1 := by rwa [abs_neg]
  have hcost := H.fee_pair hv hs hB (e := e) (H.dc.add (by fun_prop)) k
  have hsum := H.mass_pair hv hs
  have heq (z : ℝ) (hz : |z| * (2 * R) ≤ 1) : (tilt μ v z).real A = μ.real A := by
    rw [H.change_set hv hz hA, show ⟪v, cov μ (A.indicator 1)⟫ = 0 from ho i]
    ring
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr hn'
  have hr' : √(secondMass μ) ≤ 3 * √(n : ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (secondMass_nonneg _), mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  have hp := mul_le_mul hr' hm (secondMass_nonneg _) (by positivity)
  have hh : energy B k e (tilt μ v s) N + energy B k e (tilt μ v (-s)) N ≤
      2 * (energy B k d μ M + 10000000 * n * √(n : ℝ) * a) := by
    unfold energy
    change s ^ 2 * rate μ v + scale n * ‖N‖ ^ 2 ≤ _ at hi
    have hfee : fee B k e μ ≤ _ := H.penalty_le B k hu ha
    linarith only [hi, hsum, congrArg ((n : ℝ) * ·) hcost,
      mul_le_mul_of_nonneg_left hfee (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left hr' (by positivity : 0 ≤ (n : ℝ) * a),
      mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_right
        (one_le_mul_of_one_le_of_one_le hn' hr) ha, ha]
  rcases le_total (energy B k e (tilt μ v s) N) (energy B k e (tilt μ v (-s)) N) with h | h
  · exact ⟨_, _, _, H.advance hu i hs ha he, heq s hs,
      by change energy B k e (tilt μ v s) N ≤ _; linarith only [hh, h]⟩
  · exact ⟨_, _, _, H.advance hu i hs' ha (by rwa [neg_sq]), heq _ hs',
      by change energy B k e (tilt μ v (-s)) N ≤ _; linarith only [hh, h]⟩

omit H in
private lemma small_step (R : ℝ) (hn : 0 < n) :
    ∃ a s : ℝ, 0 < a ∧ |s| * (2 * R) ≤ 1 ∧ s ^ 2 = 32 * n * a ∧
      scale n * a * (2 * n) ^ 2 ≤ 1 ∧ 10000000 * √(n : ℝ) * a ≤ 1 := by
  have hc : Continuous (fun a : ℝ => |√(32 * n * a)| * (2 * R)) := by fun_prop
  have hd : Continuous (fun a : ℝ => scale n * a * (2 * n) ^ 2) := by fun_prop
  have he : Continuous (fun a : ℝ => 10000000 * √(n : ℝ) * a) := by fun_prop
  have h : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ |√(32 * n * a)| * (2 * R) ≤ 1 ∧
      scale n * a * (2 * n) ^ 2 ≤ 1 ∧ 10000000 * √(n : ℝ) * a ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin,
      (hc.continuousWithinAt (x := 0) (s := Ioi 0)).eventually (gt_mem_nhds (a := 1) (by simp)),
      (hd.continuousWithinAt (x := 0) (s := Ioi 0)).eventually (gt_mem_nhds (a := 1) (by simp)),
      (he.continuousWithinAt (x := 0) (s := Ioi 0)).eventually (gt_mem_nhds (a := 1) (by simp))]
      with a ha hb hc' hd' using ⟨ha, le_of_lt hb, le_of_lt hc', le_of_lt hd'⟩
  obtain ⟨a, ha, hb, hc', hd'⟩ := h.exists
  exact ⟨a, _, ha, hb, Real.sq_sqrt (by positivity), hc', hd'⟩

-- A fixed positive step is possible as long as the scaled time is below one.
-- Taking the supremum of reachable times avoids any compactness assumption on laws.
omit H in
private lemma localize (hn : 0 < n) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hk : 0 ≤ k) (H₀ : Law μ R 0 0 0) (h₀ : energy B k 0 μ 0 ≤ 3 * n) :
    ∃ ν t M d, Law ν R t M d ∧ ν.real A = μ.real A ∧ fee B k d ν ≤ 5 ∧
      1 ≤ 20000000 * √(n : ℝ) * (t - ‖M‖) := by
  obtain ⟨a, s, ha, hs, he, hl, hl'⟩ := small_step R hn
  have hn' : (0 : ℝ) < n := by positivity
  let L := 10000000 * √(n : ℝ)
  have hL : 0 < L := by unfold L; positivity
  let S := {z : ℝ | ∃ ν M d, Law ν R z M d ∧ ν.real A = μ.real A ∧
    energy B k d ν M ≤ 3 * n + n * (L * z) ∧ L * z ≤ 2}
  have hne : S.Nonempty := ⟨0, μ, 0, 0, H₀, rfl, by simpa, by simp⟩
  have hb : BddAbove S := by
    refine ⟨2 / L, ?_⟩
    rintro z ⟨_, _, _, _, _, _, hz⟩
    exact (le_div_iff₀' hL).mpr hz
  obtain ⟨z, hz, hx⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup S) ha)
  obtain ⟨ν, N, e, H, heq, hp, htime⟩ := hz
  have hq := hp.trans (show 3 * n + n * (L * z) ≤ 5 * n by
    linarith [mul_le_mul_of_nonneg_left htime hn'.le])
  have hm : 0 ≤ scale n * ‖N‖ ^ 2 := by unfold scale; positivity
  have hfee := mul_nonneg hn'.le (H.fee_pos B hk)
  have hmass := secondMass_nonneg ν
  unfold energy at hq
  have hz' : 1 ≤ L * z := by
    by_contra! h
    obtain ⟨ν', M', d', H', heq', hp'⟩ := H.step hn ha.le hs he hl hA hB k (by linarith)
    have hmem : z + a ∈ S := by
      refine ⟨ν', M', d', H', heq'.trans heq, ?_, ?_⟩
      · unfold L at *
        linarith
      · rw [mul_add]
        change L * a ≤ 1 at hl'
        linarith
    linarith [le_csSup hb hmem]
  refine ⟨ν, z, N, e, H, heq, le_of_mul_le_mul_left (by linarith) hn', ?_⟩
  have hN : 2 * L * ‖N‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    apply le_of_mul_le_mul_left _ hn'
    unfold L
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hn'.le]
    unfold scale at hq
    linarith
  unfold L at hz' hN
  linarith

private def spread (μ : Measure E) (v : E) := ∫ x, ⟪v, x - mean μ⟫ ^ 2 ∂μ

private lemma Law.stay (hv : ‖v‖ ≤ 1) (hs : |s| * (2 * R) ≤ 1) :
    Law (tilt μ v s) R t M d :=
  H.updated hv hs H.dc H.dp fun x y => le_add_of_nonneg_right (by positivity)

private lemma Law.shift (hv : ‖v‖ ≤ 1) (hs : |s| * (2 * R) ≤ 1) (w : E) :
    ⟪w, mean (tilt μ v s) - mean μ⟫ = s * ∫ x, ⟪v, x - mean μ⟫ * ⟪w, x - mean μ⟫ ∂μ := by
  have G := H.stay hv hs
  have := G.prob
  have := H.prob
  let f (x : E) := ⟪w, x - mean μ⟫
  have hf : Continuous f := by unfold f; fun_prop
  have eqn (ν : Measure E) (J : Law ν R t M d) :
      (∫ x, f x ∂ν) = ⟪w, mean ν - mean μ⟫ := by
    have := J.prob
    unfold f
    rw [integral_inner (J.int (by fun_prop)), integral_sub
      (J.int (f := fun x => x) continuous_id) (integrable_const _), integral_const,
      probReal_univ, one_smul, mean]
    rfl
  rw [← eqn _ G, H.drift hv hs hf, eqn _ H, sub_self, inner_zero_right, zero_add, cov,
    ← integral_inner (H.int (f := fun x => f x • (x - mean μ)) (by fun_prop))]
  simp only [real_inner_smul_right, f, mul_comm]

private lemma Law.shift_sq (hv : ‖v‖ ≤ 1) (hs : |s| * (2 * R) ≤ 1) :
    2 * ‖mean μ‖ ^ 2 + (s * spread μ v) ^ 2 ≤
      ‖mean (tilt μ v s)‖ ^ 2 + ‖mean (tilt μ v (-s))‖ ^ 2 := by
  have hs' : |-s| * (2 * R) ≤ 1 := by rwa [abs_neg]
  have h := H.shift hv hs v
  simp only [← sq] at h
  change _ = s * spread μ v at h
  have hl := (abs_real_inner_le_norm v (mean (tilt μ v s) - mean μ)).trans
    (mul_le_of_le_one_left (norm_nonneg _) hv)
  rw [h] at hl
  have hx := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [sq_abs, norm_sub_sq_real, real_inner_comm] at hx
  have hy := sq_nonneg ‖mean (tilt μ v (-s)) - mean μ‖
  rw [norm_sub_sq_real, real_inner_comm] at hy
  have h₁ := H.shift hv hs (mean μ)
  have h₂ := H.shift hv hs' (mean μ)
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at h₁ h₂
  linarith

-- Near a maximum of the squared mean minus the weighted cost, every mass-preserving
-- direction has small variance. Otherwise one sign of the tilt improves the objective.
private lemma Law.flatten (hn : 0 < n) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hk : 0 ≤ k) (hf : fee B k d μ ≤ 5) :
    ∃ ν u, Law ν R t M d ∧ ν.real A = μ.real A ∧ fee B k d ν ≤ 7 ∧ ‖u‖ = 1 ∧
      ∀ i, spread ν (frame u i) ≤ 1 / n := by
  obtain ⟨a, s, ha, hs, he, _⟩ := small_step R hn
  have hn' : (0 : ℝ) < n := by positivity
  have hsp : 0 < s ^ 2 := by rw [he]; positivity
  let L := R ^ 2 + 1
  let q (ν : Measure E) := ‖mean ν‖ ^ 2 - L * fee B k d ν
  let S := {x : ℝ | ∃ ν, Law ν R t M d ∧ ν.real A = μ.real A ∧ q ν = x}
  have hne : S.Nonempty := ⟨q μ, μ, H, rfl, rfl⟩
  have hL : 0 < L := by unfold L; positivity
  have hb : BddAbove S := by
    refine ⟨R ^ 2, ?_⟩
    rintro x ⟨ν, G, _, rfl⟩
    exact (sub_le_self _ (mul_nonneg hL.le (G.fee_pos B hk))).trans
      (pow_le_pow_left₀ (norm_nonneg _) G.mean_bound 2)
  let δ := min 1 (s ^ 2 * (1 / (n : ℝ)) ^ 2 / 2)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨_, ⟨ν, G, hν, rfl⟩, hq⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup S) hδ)
  obtain ⟨u, hu, ho⟩ := orthogonal (μ := ν) (A := A) hn
  refine ⟨ν, u, G, hν, ?_, hu, fun i => ?_⟩
  · have hq' := le_csSup hb (show q μ ∈ S from ⟨_, H, rfl, rfl⟩)
    apply le_of_mul_le_mul_left _ hL
    have hδ' : δ ≤ 1 := min_le_left _ _
    unfold q at hq hq'
    linarith [mul_le_mul_of_nonneg_left hf hL.le, sq_nonneg ‖mean μ‖,
      pow_le_pow_left₀ (norm_nonneg _) G.mean_bound 2, show L = R ^ 2 + 1 from rfl, sq_nonneg R]
  let v := frame u i
  have hv : ‖v‖ ≤ 1 := frame_bound hu _
  have hmax (w : ℝ) (hw : |w| * (2 * R) ≤ 1) : q (tilt ν v w) ≤ sSup S := by
    refine le_csSup hb ⟨_, G.stay hv hw, ?_, rfl⟩
    rw [G.change_set hv hw hA, show ⟪v, cov ν (A.indicator 1)⟫ = 0 from ho i, hν]
    ring
  have hp := hmax s hs
  have hm := hmax (-s) (by rwa [abs_neg])
  have hδ' : δ ≤ s ^ 2 * (1 / (n : ℝ)) ^ 2 / 2 := min_le_right _ _
  change spread ν v ≤ _
  by_contra! h
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h.le 2) hsp.le
  unfold q at hp hm hq
  linarith only [hp, hm, hq, hδ', hh, G.shift_sq hv hs,
    congrArg (L * ·) (G.fee_pair hv hs hB G.dc k)]

private lemma Law.compare {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x)
    (h : ∀ x y, f x * g y ≤ exp (cost t M d x y)) :
    (∫ x, f x ∂μ) * (∫ x, g x ∂μ) ≤ 1 := by
  have := H.prob
  obtain ⟨p, hp, hμ, _, hcost⟩ := H.density
  let P := fun x => ENNReal.ofReal (p x)
  let W (u : E → ℝ) := fun x => ENNReal.ofReal (p x * u x)
  have hw (u : E → ℝ) (hu : Continuous u) (hu₀ : ∀ x, 0 ≤ u x) :
      (∫⁻ x, W u x) = ENNReal.ofReal (∫ x, u x ∂μ) := by
    have hi := H.int hu
    have hn : ∀ᵐ x ∂μ, 0 ≤ u x := by
      exact ae_of_all _ hu₀
    rw [ofReal_integral_eq_lintegral_ofReal hi hn, hμ,
      lintegral_withDensity_eq_lintegral_mul _ hp.1.ennreal_ofReal hu.measurable.ennreal_ofReal]
    simp only [W, Pi.mul_apply, ENNReal.ofReal_mul (hp.2.1 _)]
  have ht : (0 : ℝ) < 1 / 2 := by norm_num
  have hpl := MathlibExt.MeasureTheory.Integral.PrekopaLeindlerWanted.prekopa_leindler ht
    (by norm_num) (hp.1.mul hf.measurable).ennreal_ofReal
    (hp.1.mul hg.measurable).ennreal_ofReal hp.1.ennreal_ofReal
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hle : (∫⁻ x, W f x) ^ (1/2 : ℝ) * (∫⁻ x, W g x) ^ (1/2 : ℝ) ≤ ∫⁻ x, P x := by
    rw [h1] at hpl
    apply hpl
    intro x y
    have hx := mul_nonneg (hp.2.1 x) (hf₀ x)
    have hy := mul_nonneg (hp.2.1 y) (hg₀ y)
    simp only [ENNReal.rpow_eq_pow, Pi.mul_apply, ← smul_add]
    rw [ENNReal.ofReal_rpow_of_nonneg hx ht.le, ENNReal.ofReal_rpow_of_nonneg hy ht.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hx _), ENNReal.ofReal_le_ofReal_iff (hp.2.1 _),
      ← sqrt_eq_rpow, ← sqrt_eq_rpow, ← sqrt_mul hx, sqrt_le_left (hp.2.1 _),
      mul_mul_mul_comm]
    exact (mul_le_mul_of_nonneg_left (h x y) (mul_nonneg (hp.2.1 x) (hp.2.1 y))).trans
      (hcost x y)
  have hP : (∫⁻ x, P x) = 1 := by
    have h0 : μ Set.univ = 1 := measure_univ
    rwa [hμ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h0
  have hn := integral_nonneg (μ := μ) (f := f) hf₀
  rw [hw f hf hf₀, hw g hg hg₀, hP, ENNReal.ofReal_rpow_of_nonneg hn ht.le,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg (μ := μ) (f := g) hg₀) ht.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hn _), ← ENNReal.ofReal_one,
    ENNReal.ofReal_le_ofReal_iff zero_le_one,
    ← sqrt_eq_rpow, ← sqrt_eq_rpow, ← sqrt_mul hn, sqrt_le_left zero_le_one, one_pow] at hle
  exact hle

-- Test the midpoint inequality on the two positive parts of a centred projection,
-- subtracting the pointwise loss from both. One of the two integrals is at most one.
private lemma Law.strip (hu : ‖u‖ = 1) (hr : 1 ≤ r) (ht : 1 ≤ r ^ 2 * (t - ‖M‖))
    (hd : (∫ x, d x ∂μ) ≤ 7) :
    (∫ x, |⟪u, x - mean μ⟫ / r| ∂μ) ≤ 16 := by
  have := H.prob
  have hr' : 0 < r := by linarith
  let w := fun x => ⟪u, x - mean μ⟫ / r
  have hw : Continuous w := by unfold w; fun_prop
  have hw₀ : (∫ x, w x ∂μ) = 0 := by
    unfold w
    rw [integral_div, integral_inner (H.int (by fun_prop)),
      integral_sub (H.int (f := fun x => x) continuous_id) (integrable_const _),
      integral_const, probReal_univ, one_smul]
    simp [mean]
  let f := fun x => max (w x - d x) 0
  let g := fun x => max (-w x - d x) 0
  have hf : Continuous f := (hw.sub H.dc).max continuous_const
  have hg : Continuous g := (hw.neg.sub H.dc).max continuous_const
  have hp : (∫ x, f x ∂μ) * (∫ x, g x ∂μ) ≤ 1 := by
    apply H.compare hf hg (fun _ => le_max_right _ _) (fun _ => le_max_right _ _)
    intro x y
    by_cases hx : w x - d x ≤ 0
    · simp [f, max_eq_right hx, (exp_pos _).le]
    by_cases hy : -w y - d y ≤ 0
    · simp [g, max_eq_right hy, (exp_pos _).le]
    have hl : w x - w y ≤ 1 + t * ‖x - y‖ ^ 2 + ⟪M, rankVec (x - y)⟫ := by
      unfold w
      rw [← sub_div, ← inner_sub_right, sub_sub_sub_cancel_right]
      have hi := (neg_le_abs _).trans (abs_real_inner_le_norm M (rankVec (x-y)))
      rw [rank_norm] at hi
      have hj := real_inner_le_norm u (x-y)
      rw [hu, one_mul] at hj
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr')
      rw [sq, mul_assoc, mul_div_cancel₀ _ hr'.ne']
      linarith only [mul_le_mul_of_nonneg_left hj hr'.le, sq_nonneg (r - ‖x-y‖),
        mul_le_mul_of_nonneg_right ht (sq_nonneg ‖x-y‖),
        mul_le_mul_of_nonneg_left hi (sq_nonneg r), sq_nonneg r, sq_nonneg ‖x-y‖]
    have hb : (f x + g y)/2 ≤ exp (cost t M d x y / 2) := by
      apply le_trans _ (Real.add_one_le_exp _)
      unfold f g cost
      rw [max_eq_left (le_of_not_ge hx), max_eq_left (le_of_not_ge hy)]
      linarith
    have hh := pow_le_pow_left₀ (by unfold f g; positivity) hb 2
    rw [sq (exp _), ← exp_add, add_halves] at hh
    nlinarith [sq_nonneg (f x - g y)]
  change (∫ x, |w x| ∂μ) ≤ _
  have ha : (∫ x, |w x| ∂μ) ≤ 2 * (∫ x, f x ∂μ) - (∫ x, w x ∂μ) + 2 * ∫ x, d x ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (H.int (by fun_prop)) (H.int hw),
      ← integral_add (H.int (by fun_prop))
        (H.int (f := fun x => 2 * d x) (by have := H.dc; fun_prop))]
    apply integral_mono (H.int hw.abs) (H.int (by have := H.dc; fun_prop))
    intro x
    dsimp [f]
    exact abs_le.mpr ⟨by linarith [H.dp x, le_max_right (w x - d x) 0],
      by linarith [le_max_left (w x - d x) 0]⟩
  have hb : (∫ x, |w x| ∂μ) ≤ 2 * (∫ x, g x ∂μ) + (∫ x, w x ∂μ) + 2 * ∫ x, d x ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (H.int (by fun_prop)) (H.int hw),
      ← integral_add (H.int (by fun_prop))
        (H.int (f := fun x => 2 * d x) (by have := H.dc; fun_prop))]
    apply integral_mono (H.int hw.abs) (H.int (by have := H.dc; fun_prop))
    intro x
    dsimp [g]
    exact abs_le.mpr ⟨by linarith [le_max_left (-w x - d x) 0],
      by linarith [H.dp x, le_max_right (-w x - d x) 0]⟩
  by_contra! h
  exact hp.not_gt (one_lt_mul_of_lt_of_le (by linarith) (by linarith))

private lemma Law.ball (hn : 0 < n) (hu : ‖u‖ = 1) (hr : 1 ≤ r)
    (ht : 1 ≤ r ^ 2 * (t - ‖M‖)) (hd : (∫ x, d x ∂μ) ≤ 7)
    (hv : ∀ i, spread μ (frame u i) ≤ 1 / n) :
    7 / 8 ≤ μ.real (Metric.closedBall (mean μ) (160 * r)) := by
  have := H.prob
  have hr' : 0 < r := by linarith
  let q (x : E) := ∑ i, ⟪frame u i, x - mean μ⟫ ^ 2
  let w (x : E) := |⟪u, x - mean μ⟫ / r|
  have hq : Continuous q := by unfold q; fun_prop
  have hw : Continuous w := by unfold w; fun_prop
  have hi : (∫ x, q x ∂μ) ≤ 1 := by
    unfold q
    rw [integral_finsetSum _ fun i _ => H.int (by fun_prop)]
    refine (sum_le_sum fun i _ => hv i).trans_eq ?_
    simp [hn.ne']
  have hh : (∫ x, w x ∂μ) ≤ 16 := H.strip hu hr ht hd
  have hi' := (H.int hq).add (H.int hw)
  have hm := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun x => by change 0 ≤ q x + w x; unfold q w; positivity) hi' 152
  simp only [Pi.add_apply] at hm
  rw [integral_add (H.int hq) (H.int hw)] at hm
  have hs : (Metric.closedBall (mean μ) (160 * r))ᶜ ⊆ {x | 152 ≤ q x + w x} := by
    intro x hx
    change 152 ≤ q x + w x
    simp only [mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le] at hx
    have h0 : 0 ≤ q x := by unfold q; positivity
    have h1 : ‖x - mean μ‖ ≤ q x + 1 + |⟪u, x - mean μ⟫| := by
      apply le_of_sq_le_sq _ (by positivity)
      have he : q x = ‖x - mean μ‖ ^ 2 - ⟪u, x - mean μ⟫ ^ 2 := projected hu _
      nlinarith [abs_nonneg ⟪u, x - mean μ⟫, sq_nonneg (q x),
        sq_abs ⟪u, x - mean μ⟫, mul_nonneg h0 (abs_nonneg ⟪u, x - mean μ⟫)]
    apply le_of_mul_le_mul_left _ hr'
    rw [mul_add, show r * w x = |⟪u, x - mean μ⟫| by
      unfold w; rw [abs_div, abs_of_pos hr', mul_div_cancel₀ _ hr'.ne']]
    nlinarith
  have h := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) hs)
    (by norm_num : (0 : ℝ) ≤ 152)).trans hm
  rw [measureReal_compl measurableSet_closedBall, probReal_univ] at h
  linarith

omit H in
private lemma bounded_expansion (hn : 0 < n) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hs : Apart A B ε) (hε : 0 < ε) (hr : 1 ≤ r) (he : ε ≤ r)
    (hr' : r ^ 2 = 100000000 * √(n : ℝ))
    (hμ : Law μ R 0 0 0) (hm : secondMass μ ≤ 2 * n)
    (ha : 0 < μ.real A) (ha' : μ.real A ≤ 2 / 3) :
    ε * μ.real A ≤ 327680 * r * μ.real (Aᶜ ∩ Bᶜ) := by
  let D := Aᶜ ∩ Bᶜ
  have hD := hA.compl.inter hB.compl
  let k := 327680 * r / (ε * μ.real A)
  have hr₀ : 0 < r := by linarith
  have hk : 0 < k := by unfold k; positivity
  by_contra! h
  have hk' : k * μ.real D ≤ 1 := by
    unfold k
    rw [div_mul_eq_mul_div,
      div_le_iff₀ (by positivity), one_mul]
    exact h.le
  have hp : energy D k 0 μ 0 ≤ 3 * n := by
    simp only [energy, fee, Pi.zero_apply, integral_zero, add_zero, norm_zero,
      zero_pow two_ne_zero, mul_zero]
    linarith [mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg (α := ℝ) n)]
  obtain ⟨ν, t, M, d, H, hν, hf, ht⟩ := localize hn hA hD hk.le hμ hp
  obtain ⟨ρ, u, G, hρ, hg, hu, hv⟩ := H.flatten hn hA hD hk.le hf
  have := G.prob
  unfold fee at hg
  have hb := G.ball hn hu hr (by rw [hr']; linarith)
    (by linarith [mul_nonneg hk.le (measureReal_nonneg (μ := ρ) (s := D))]) hv
  obtain ⟨p, h₁, h₂, _⟩ := G.density
  have eq := hρ.trans hν
  have hex := expansion (μ := ρ) ⟨p, h₁, h₂⟩ hA hB hs hε (by linarith : ε ≤ 160 * r)
    hb (by rwa [eq]) (by rwa [eq])
  rw [eq] at hex
  have hz : k * ρ.real D ≤ 7 := by linarith [integral_nonneg (μ := ρ) (f := d) G.dp]
  unfold k at hz
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hz
  change ε * μ.real A ≤ _ * ρ.real D at hex
  linarith [mul_pos hε ha]

omit H in
private lemma condition (hμ : IsIsotropicLogConcave μ)
    (hb : 0 < μ.real (Metric.closedBall 0 R)) :
    Law (ProbabilityTheory.cond μ (Metric.closedBall 0 R)) R 0 0 0 := by
  have := hμ.1
  let D := Metric.closedBall (0 : E) R
  have hD : MeasurableSet D := measurableSet_closedBall
  have hz : μ D ≠ 0 := by
    intro h
    change 0 < (μ D).toReal at hb
    simp [h] at hb
  let q := D.indicator (fun _ => (μ D)⁻¹.toReal)
  have hq : IsLogConcaveDensity q := isLogConcaveDensity_indicator_const
    (convex_closedBall _ _) hD (by rw [ENNReal.toReal_inv]; exact inv_pos.mpr hb)
  obtain ⟨p, hp, hm⟩ := hμ.2.1
  have hpq : IsLogConcaveDensity (p * q) := by
    refine ⟨hp.1.mul hq.1, fun x => mul_nonneg (hp.2.1 _) (hq.2.1 _), ?_⟩
    intro x y b hb hb'
    have hl := sub_pos.mpr hb'
    simp only [Real.rpow_eq_pow, Pi.mul_apply]
    rw [Real.mul_rpow (hp.2.1 _) (hq.2.1 _), Real.mul_rpow (hp.2.1 _) (hq.2.1 _),
      mul_mul_mul_comm]
    exact mul_le_mul (hp.2.2 x y b hb hb') (hq.2.2 x y b hb hb')
      (mul_nonneg (Real.rpow_nonneg (hq.2.1 x) _) (Real.rpow_nonneg (hq.2.1 y) _))
      (hp.2.1 _)
  change Law (ProbabilityTheory.cond μ D) R 0 0 0
  refine ⟨?_, ?_, continuous_const, fun _ => le_rfl, p * q, hpq, ?_, ?_, ?_⟩
  · constructor
    rw [ProbabilityTheory.cond, smul_apply, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, smul_eq_mul, ENNReal.inv_mul_cancel hz (measure_ne_top _ _)]
  · apply Measure.ae_smul_measure _ _
    filter_upwards [ae_restrict_mem hD] with x hx
    simpa [D] using hx
  · rw [cond_eq_withDensity_indicator μ hD hz]
    change μ.withDensity (fun x => ENNReal.ofReal (q x)) = _
    conv_lhs => lhs; rw [hm]
    rw [← withDensity_mul _ hp.1.ennreal_ofReal hq.1.ennreal_ofReal]
    congr 1
    ext x
    simp [ENNReal.ofReal_mul (hp.2.1 x)]
  · intro x hx
    by_contra h
    have h' : x ∉ D := by simpa [D] using h
    simp [q, h'] at hx
  · intro x y
    have hl := hpq.2.2 x y (1/2) (by norm_num) (by norm_num)
    rw [show (1:ℝ) - 1/2 = 1/2 by norm_num, ← smul_add, Real.rpow_eq_pow,
      Real.rpow_eq_pow, ← sqrt_eq_rpow, ← sqrt_eq_rpow, ← sqrt_mul (hpq.2.1 x),
      sqrt_le_left (hpq.2.1 _)] at hl
    simpa [cost] using hl

omit H in
private lemma full_expansion (hn : 0 < n) (hμ : IsIsotropicLogConcave μ)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hs : Apart A B ε)
    (hε : 0 < ε) (hr : 1 ≤ r) (he : ε ≤ r) (hr' : r ^ 2 = 100000000 * √(n : ℝ))
    (ha : 0 < μ.real A) (ha' : μ.real A ≤ 1 / 2) :
    ε * μ.real A ≤ 327680 * r * μ.real (Aᶜ ∩ Bᶜ) := by
  have := hμ.1
  let D (j : ℕ) := Metric.closedBall (0 : E) (j : ℝ)
  let ν (j : ℕ) := ProbabilityTheory.cond μ (D j)
  have lim {f : E → ℝ} (hi : Integrable f μ) :
      Tendsto (fun j => ∫ x in D j, f x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
    have hl := tendsto_setIntegral_of_monotone (s := D) (μ := μ)
      (fun _ => measurableSet_closedBall)
      (fun _ _ h => Metric.closedBall_subset_closedBall (by exact_mod_cast h)) hi.integrableOn
    simpa only [D, Metric.iUnion_closedBall_nat, setIntegral_univ] using hl
  have hD : Tendsto (fun j => μ.real (D j)) atTop (𝓝 1) := by
    simpa using lim (integrable_const (1 : ℝ))
  have hν {f : E → ℝ} (hi : Integrable f μ) :
      Tendsto (fun j => ∫ x, f x ∂ν j) atTop (𝓝 (∫ x, f x ∂μ)) := by
    simpa only [ν, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv,
      smul_eq_mul, Measure.real, inv_one, one_mul] using (hD.inv₀ one_ne_zero).mul (lim hi)
  have hset {S : Set E} (h : MeasurableSet S) :
      Tendsto (fun j => (ν j).real S) atTop (𝓝 (μ.real S)) := by
    simpa [integral_indicator h] using hν ((integrable_const (1 : ℝ)).indicator h)
  have hmass : Tendsto (fun j => secondMass (ν j)) atTop (𝓝 (secondMass μ)) := by
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (hν (hμ.2.2.2 i j).1).pow 2
  have hlt : secondMass μ < 2 * n := by
    have h : secondMass μ = n := by
      simp [secondMass, fun i j => (hμ.2.2.2 i j).2, ite_pow]
    rw [h]
    linarith [show (0 : ℝ) < n by positivity]
  refine le_of_tendsto_of_tendsto ((hset hA).const_mul ε)
    ((hset (hA.compl.inter hB.compl)).const_mul _) ?_
  filter_upwards [hD.eventually (lt_mem_nhds zero_lt_one), hmass.eventually (gt_mem_nhds hlt),
    (hset hA).eventually (lt_mem_nhds ha),
    (hset hA).eventually (gt_mem_nhds (by linarith : μ.real A < 2/3))] with j hj hm hp hu
  exact bounded_expansion hn hA hB hs hε hr he hr' (condition hμ hj) hm.le hp hu.le

end

/-- **Lee–Vempala bound on the KLS constant.** There are a real $C > 0$ and an integer $N \ge 3$
such that for every $n \ge N$ the dimensional KLS constant $\psi_n \in [0, \infty]$ satisfies
$\psi_n \le C n^{1/4}$.

Source: Lee and Vempala, Ann. of Math. 199 (2024), 1--104;
optimizationproblems `constants/20c.md`, LV2024 row. -/
public theorem leeVempala2024_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      dimensionalKlsConstant n ≤ ENNReal.ofReal (C * Real.rpow (n : ℝ) (1 / 4))
    := by
  refine ⟨327681 * 10000, by norm_num, 3, le_rfl, fun n hn => ?_⟩
  have hn' : 0 < n := by omega
  let r := 10000 * Real.rpow (n : ℝ) (1 / 4)
  have hr : 1 ≤ r := by
    have h := Real.one_le_rpow (show (1 : ℝ) ≤ n by exact_mod_cast hn')
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    unfold r
    rw [Real.rpow_eq_pow]
    linarith
  have hr' : r ^ 2 = 100000000 * √(n : ℝ) := by
    unfold r
    rw [Real.rpow_eq_pow, mul_pow, ← Real.rpow_mul_natCast (by positivity),
      Real.sqrt_eq_rpow]
    norm_num
  rw [mul_assoc]
  apply sSup_le
  rintro _ ⟨μ, hμ, rfl⟩
  have := hμ.1
  apply cheeger_of_expansion (r := r) (by linarith)
  exact fun _ _ _ hA hB hs hε he => full_expansion hn' hμ hA hB hs hε hr he hr'

end MathlibExt.Probability.KLS
