/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.EntireHeatThreshold.Similarity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted volumes of high sets

Integrate the dissipation estimate in the center of the cylinder. After exchanging the two
integrals the volume of possible centers is at most one cylinder volume. A dyadic induction
then bounds the full moment by its low part, the cost of the high sets and a Gaussian tail.
-/

noncomputable section

open Filter Topology Metric Set MeasureTheory
open MathlibExt.Analysis.PDE.HeatKernel

namespace MathlibExt.Analysis.PDE.EntireHeatThreshold

variable {N : ℕ} {w : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {C c p α L H T a : ℝ}
local notation "X" => EuclideanSpace ℝ (Fin N)
local notation "Z" => EuclideanSpace ℝ (Fin N) × ℝ

private def density (z : Z) := heatKernel X 1 z.1
private def momentDensity (w : Z → ℝ) (p : ℝ) := weighted (fun z => w z ^ p)
private def innerStrip (N : ℕ) (a L : ℝ) :=
  closedBall (0 : EuclideanSpace ℝ (Fin N)) L ×ˢ Icc (a - 2) a
private def high (w : Z → ℝ) (a L H : ℝ) := innerStrip N a L ∩ {z | H ≤ w z}
private def cutoffMoment (w : Z → ℝ) (p a L H : ℝ) :=
  ∫ z in innerStrip N a L, density z * min (w z ^ (p + 1)) (H ^ (p + 1))
private def volumeFactor (N : ℕ) := 2 * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1)
private def coefficient (N : ℕ) (p C c : ℝ) :=
  2 ^ (p + 1) * (Real.exp 1 * volumeFactor N * C ^ (N + 2)) / c

private lemma density_cont : Continuous (density (N := N)) := by
  unfold density heatKernel
  fun_prop

private lemma box_volume (z : Z) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (cylinder z r) = volumeFactor N * r ^ (N + 2) := by
  change (volume.prod volume).real (closedBall z.1 r ×ˢ Icc (z.2 - r ^ 2) (z.2 + r ^ 2)) = _
  rw [measureReal_prod_prod, Measure.addHaar_real_closedBall _ _ hr, finrank_euclideanSpace_fin,
    Real.volume_real_Icc, max_eq_left (by nlinarith [sq_nonneg r]), pow_add, volumeFactor]
  ring

private lemma box_average {S U : Set Z} (hS : IsCompact S) {F : Z → ℝ}
    (hi : IntegrableOn F U) (hn : ∀ z, 0 ≤ F z) {r : ℝ} (hr : 0 ≤ r)
    (hc : ∀ z ∈ S, cylinder z r ⊆ U) (A : ℝ)
    (h : ∀ z ∈ S, A * density z ≤ ∫ y in cylinder z r, F y) :
    A * (∫ z in S, density z) ≤ volumeFactor N * r ^ (N + 2) * ∫ y in U, F y := by
  let R := {p : Z × Z | p.2 ∈ cylinder p.1 r}
  have hR : MeasurableSet R := by
    have hclosed : IsClosed R := by
      change IsClosed ({p : Z × Z | p.2.1 ∈ closedBall p.1.1 r} ∩
        ({p : Z × Z | p.1.2 - r ^ 2 ≤ p.2.2} ∩ {p : Z × Z | p.2.2 ≤ p.1.2 + r ^ 2}))
      simp only [mem_closedBall]
      exact (isClosed_le (by fun_prop) continuous_const).inter
        ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))
    exact hclosed.measurableSet
  have hbox (z : Z) : IsCompact (cylinder z r) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  let G := fun z y : Z => (cylinder z r).indicator F y
  have hs : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hS.measure_lt_top.ne
  have hG : Integrable (Function.uncurry G) ((volume.restrict S).prod (volume.restrict U)) := by
    have eq : Function.uncurry G = R.indicator (fun p : Z × Z => F p.2) := by
      funext ⟨z, y⟩
      by_cases hy : y ∈ cylinder z r
      · have hp : (z, y) ∈ R := hy
        simp only [Function.uncurry_apply_pair, G, indicator_of_mem hy, indicator_of_mem hp]
      · have hp : (z, y) ∉ R := hy
        simp only [Function.uncurry_apply_pair, G, indicator_of_notMem hy, indicator_of_notMem hp]
    rw [eq]
    exact (Integrable.comp_snd hi (volume.restrict S)).indicator hR
  have symm (z y : Z) : y ∈ cylinder z r ↔ z ∈ cylinder y r := by
    simp only [cylinder, mem_prod, mem_closedBall, mem_Icc]
    rw [dist_comm]
    exact and_congr_right fun _ => by constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  calc
    _ ≤ ∫ z in S, ∫ y in U, G z y := by
      rw [← integral_const_mul]
      apply setIntegral_mono_on
        ((continuous_const.mul density_cont).continuousOn.integrableOn_compact hS)
        hG.integral_prod_left hS.measurableSet
      intro z hz
      change A * density z ≤ ∫ y in U, (cylinder z r).indicator F y
      rw [setIntegral_indicator (hbox z).measurableSet, inter_eq_right.mpr (hc z hz)]
      exact h z hz
    _ = ∫ y in U, ∫ z in S, G z y := integral_integral_swap hG
    _ ≤ _ := by
      rw [← integral_const_mul]
      apply integral_mono hG.integral_prod_right (Integrable.const_mul hi _)
      intro y
      have eq : (fun z => G z y) = (cylinder y r).indicator (fun _ => F y) := by
        funext z
        by_cases hy : y ∈ cylinder z r
        · simp only [G, indicator_of_mem hy, indicator_of_mem ((symm z y).mp hy)]
        · simp only [G, indicator_of_notMem hy, indicator_of_notMem (mt (symm z y).mpr hy)]
      change (∫ z in S, G z y) ≤ _
      rw [eq, setIntegral_indicator (hbox y).measurableSet, setIntegral_const, smul_eq_mul,
        ← box_volume y hr]
      exact mul_le_mul_of_nonneg_right (measureReal_mono inter_subset_right
        (hbox y).measure_lt_top.ne) (hn y)

private lemma density_ratio {z y : Z} {r : ℝ} (hz : ‖z.1‖ ≤ L) (hy : y ∈ cylinder z r)
    (hr : r ≤ 1) (hL : L * r ≤ 1) : density z ≤ Real.exp 1 * density y := by
  have hdist := mem_closedBall.mp hy.1
  have hpos := dist_nonneg.trans hdist
  have hnorm : ‖y.1‖ ≤ ‖z.1‖ + r := by
    have h := norm_sub_norm_le y.1 z.1
    rw [dist_eq_norm_sub] at hdist
    linarith
  have hsq : ‖y.1‖ ^ 2 ≤ ‖z.1‖ ^ 2 + 4 := by
    nlinarith [mul_le_mul_of_nonneg_right hz hpos,
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm]
  unfold density heatKernel
  rw [mul_left_comm (Real.exp 1), ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

private lemma level_scale (ha : 0 < α) (hp : α * (p - 1) = 2) (hH : 0 < H)
    (N : ℕ) (C : ℝ) :
    (2 * H) ^ (p + 1) * (C * H ^ (-α⁻¹)) ^ (N + 2) =
      2 ^ (p + 1) * C ^ (N + 2) * H ^ (1 - p) * H ^ ((2 * α + 2 - N) / α) := by
  have heq : p + 1 + -α⁻¹ * ((N + 2 : ℕ) : ℝ) =
      1 - p + (2 * α + 2 - N) / α := by
    push_cast
    field_simp
    linarith
  rw [Real.mul_rpow (by norm_num) hH.le, mul_pow C, ← Real.rpow_mul_natCast hH.le,
    mul_mul_mul_comm, ← Real.rpow_add hH, heq, Real.rpow_add hH]
  ring

private lemma level_cost (hw : Continuous w) (ha : 0 < α) (hp : α * (p - 1) = 2)
    (hC : 0 < C) (hc : 0 < c) (hH : 0 < H) (hr : C * H ^ (-α⁻¹) ≤ 1)
    (hL : L * (C * H ^ (-α⁻¹)) ≤ 1) {U : Set Z} (hi : IntegrableOn (weighted (speedSq w)) U)
    (hs : strip N (a - 3) (a + 1) ⊆ U)
    (hcost : ∀ z ∈ high w a L H, c * H ^ ((2 * α + 2 - N) / α) ≤
      dissipation w z (C * H ^ (-α⁻¹))) :
    (2 * H) ^ (p + 1) * (∫ z in high w a L H, density z) ≤
      coefficient N p C c * H ^ (1 - p) * ∫ y in U, weighted (speedSq w) y := by
  let r := C * H ^ (-α⁻¹)
  let q := (2 * α + 2 - N) / α
  have hr0 : 0 < r := by unfold r; positivity
  have hS : IsCompact (high w a L H) :=
    ((isCompact_closedBall _ _).prod isCompact_Icc).inter_right
      (isClosed_le continuous_const hw)
  have hbox (z) (hz : z ∈ high w a L H) : cylinder z r ⊆ U := by
    intro y hy
    apply hs
    have h₁ : z.2 ∈ Icc (a - 2) a := hz.1.2
    have h₂ : y.2 ∈ Icc (z.2 - r ^ 2) (z.2 + r ^ 2) := hy.2
    have h₃ : r ≤ 1 := hr
    exact ⟨mem_univ _, by nlinarith [h₁.1, h₂.1], by nlinarith [h₁.2, h₂.2]⟩
  have hnn (z) : 0 ≤ weighted (speedSq w) z :=
    mul_nonneg (heatKernel_pos zero_lt_one _).le (sq_nonneg _)
  have haux (z) (hz : z ∈ high w a L H) : c * H ^ q / Real.exp 1 * density z ≤
      ∫ y in cylinder z r, weighted (speedSq w) y := by
    have hK : IsCompact (cylinder z r) := (isCompact_closedBall _ _).prod isCompact_Icc
    have hz' : ‖z.1‖ ≤ L := by simpa using mem_closedBall.mp hz.1.1
    have hdz : 0 ≤ density z := (heatKernel_pos zero_lt_one _).le
    have hle : c * H ^ q ≤ ∫ y in cylinder z r, speedSq w y := hcost z hz
    rw [div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos _), mul_comm _ (density z),
      mul_comm _ (Real.exp 1)]
    apply (mul_le_mul_of_nonneg_left hle hdz).trans
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun y => mul_nonneg hdz (sq_nonneg _))
      ((hi.mono_set (hbox z hz)).const_mul _) ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    change density z * speedSq w y ≤ Real.exp 1 * (density y * speedSq w y)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (density_ratio hz' hy hr hL) (sq_nonneg _)
  have h := box_average hS hi hnn hr0.le hbox _ haux
  let V := ∫ z in high w a L H, density z
  let D := ∫ z in U, weighted (speedSq w) z
  apply le_of_mul_le_mul_left _ (show 0 < c * H ^ q / Real.exp 1 by positivity)
  calc
    _ = (2 * H) ^ (p + 1) * (c * H ^ q / Real.exp 1 * V) := by unfold V; ring
    _ ≤ (2 * H) ^ (p + 1) * (volumeFactor N * r ^ (N + 2) * D) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = ((2 * H) ^ (p + 1) * r ^ (N + 2)) * (volumeFactor N * D) := by ring
    _ = _ := by
      unfold r q coefficient D
      rw [level_scale ha hp hH]
      field_simp

private lemma cutoff_step (hw : Continuous w) (hn : ∀ z, 0 ≤ w z) (hp : 1 < p) (hH : 0 < H)
    (a L : ℝ) : cutoffMoment w p a L (2 * H) ≤ cutoffMoment w p a L H +
      (2 * H) ^ (p + 1) * ∫ z in high w a L H, density z := by
  let S := innerStrip N a L
  let E := {z | H ≤ w z}
  let f := fun t z => density z * min (w z ^ (p + 1)) (t ^ (p + 1))
  have hc : IsCompact S := (isCompact_closedBall _ _).prod isCompact_Icc
  have hm : MeasurableSet E := (isClosed_le continuous_const hw).measurableSet
  have hp' : 0 ≤ p + 1 := by linarith
  have hi (t : ℝ) : IntegrableOn (f t) S := (density_cont.mul
    ((hw.rpow_const fun _ => Or.inr hp').min continuous_const)).continuousOn.integrableOn_compact hc
  have hD : IntegrableOn (E.indicator density) S :=
    (density_cont.continuousOn.integrableOn_compact hc).indicator hm
  change (∫ z in S, f (2 * H) z) ≤ (∫ z in S, f H z) +
    (2 * H) ^ (p + 1) * ∫ z in S ∩ E, density z
  rw [← setIntegral_indicator hm, ← integral_const_mul, ← integral_add (hi H) (hD.const_mul _)]
  apply integral_mono (hi _) ((hi H).add (hD.const_mul _))
  intro z
  have hz : 0 ≤ density z := (heatKernel_pos zero_lt_one _).le
  change f (2 * H) z ≤ f H z + (2 * H) ^ (p + 1) * E.indicator density z
  unfold f
  by_cases h : H ≤ w z
  · rw [indicator_of_mem (show z ∈ E from h)]
    apply le_add_of_nonneg_of_le (mul_nonneg hz (le_min (Real.rpow_nonneg (hn z) _)
      (Real.rpow_nonneg hH.le _)))
    rw [mul_comm _ (density z)]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) hz
  · rw [indicator_of_notMem (show z ∉ E from h), mul_zero, add_zero,
      min_eq_left (Real.rpow_le_rpow (hn z) (not_le.mp h).le hp')]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) hz

private lemma dyadic (hp : 1 < p) (hT : 0 < T) {A : ℝ} (hA : 0 ≤ A) (f : ℝ → ℝ)
    (h : ∀ H ≥ T, f (2 * H) ≤ f H + A * H ^ (1 - p)) (M : ℝ) :
    ∃ H ≥ M, f H ≤ f T + A / (1 - 2 ^ (1 - p)) * T ^ (1 - p) := by
  let B := A / (1 - 2 ^ (1 - p))
  have hden : 0 < 1 - (2 : ℝ) ^ (1 - p) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hb : 0 ≤ B := div_nonneg hA hden.le
  have heq : A + B * 2 ^ (1 - p) = B := by
    have he : B * (1 - 2 ^ (1 - p)) = A := div_mul_cancel₀ _ hden.ne'
    linarith
  have step (H : ℝ) (ht : T ≤ H) : f (2 * H) + B * (2 * H) ^ (1 - p) ≤ f H + B * H ^ (1 - p) := by
    rw [Real.mul_rpow (by norm_num) (hT.le.trans ht)]
    linarith only [h H ht, congrArg (fun z => z * H ^ (1 - p)) heq]
  have bound (n : ℕ) : f (2 ^ n * T) + B * (2 ^ n * T) ^ (1 - p) ≤ f T + B * T ^ (1 - p) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact (step _ (le_mul_of_one_le_left hT.le (one_le_pow₀ (by norm_num)))).trans ih
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M / T) (by norm_num : (1 : ℝ) < 2)
  exact ⟨_, ((div_lt_iff₀ hT).mp hn).le, (le_add_of_nonneg_right (by positivity)).trans (bound n)⟩

private lemma low_part (hw : Continuous w) (hn : ∀ z, 0 ≤ w z) (hp : 1 < p) (hT : 0 < T)
    (hi : IntegrableOn (momentDensity w p) (strip N (a - 2) a)) (L : ℝ) :
    cutoffMoment w p a L T ≤ T * ∫ z in strip N (a - 2) a, momentDensity w p z := by
  have hs : innerStrip N a L ⊆ strip N (a - 2) a := Set.prod_mono (subset_univ _) Subset.rfl
  have hS : IsCompact (innerStrip N a L) := (isCompact_closedBall _ _).prod isCompact_Icc
  have hpow := zero_lt_one.trans hp
  have hi' : IntegrableOn (fun z => density z * min (w z ^ (p + 1)) (T ^ (p + 1)))
      (innerStrip N a L) := (density_cont.mul ((hw.rpow_const fun _ =>
        Or.inr (by linarith : 0 ≤ p + 1)).min continuous_const)).continuousOn.integrableOn_compact
          hS
  apply le_trans _ (mul_le_mul_of_nonneg_left (setIntegral_mono_set hi
    (Eventually.of_forall fun z => mul_nonneg (heatKernel_pos zero_lt_one _).le
      (Real.rpow_nonneg (hn z) _)) (Eventually.of_forall fun _ => @hs _)) hT.le)
  rw [← integral_const_mul]
  apply integral_mono hi' ((hi.mono_set hs).const_mul _)
  intro z
  change density z * min (w z ^ (p + 1)) (T ^ (p + 1)) ≤ T * (density z * w z ^ p)
  rw [mul_left_comm T]
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ density z from (heatKernel_pos zero_lt_one _).le)
  rcases le_total (w z) T with h | h
  · apply (min_le_left _ _).trans
    rw [Real.rpow_add_of_nonneg (hn z) hpow.le zero_le_one, Real.rpow_one, mul_comm]
    exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (hn z) _)
  · apply (min_le_right _ _).trans
    rw [Real.rpow_add hT, Real.rpow_one, mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT.le h hpow.le) hT.le

private lemma full_moment (hn : ∀ z, 0 ≤ w z) (hp : 1 < p)
    (hi : IntegrableOn (momentDensity w (p + 1)) (strip N (a - 2) a))
    (htail : ∀ z ∈ strip N (a - 2) a, L < ‖z.1‖ →
      momentDensity w (p + 1) z ≤ heatKernel X 2 z.1)
    (hB : ∀ z ∈ innerStrip N a L, w z ≤ H) :
    (∫ z in strip N (a - 2) a, momentDensity w (p + 1) z) ≤ cutoffMoment w p a L H + 2 := by
  let S := strip N (a - 2) a
  let A := innerStrip N a L
  let f := momentDensity w (p + 1)
  let g := fun z : Z => heatKernel X 2 z.1
  have hm : MeasurableSet A := measurableSet_closedBall.prod measurableSet_Icc
  have hsub : A ⊆ S := Set.prod_mono (subset_univ _) Subset.rfl
  have hi' : IntegrableOn (A.indicator f) S := hi.indicator hm
  have he : (volume : Measure Z).restrict S = volume.prod (volume.restrict (Icc (a - 2) a)) := by
    rw [← Measure.restrict_univ (μ := (volume : Measure X)), Measure.prod_restrict]
    rfl
  have hg : IntegrableOn g S := by
    unfold IntegrableOn
    rw [he]
    exact (integrable_heatKernel (by norm_num : (0 : ℝ) < 2)).comp_fst _
  have hgi : (∫ z in S, g z) = 2 := by
    rw [he, integral_prod_symm _ (he ▸ hg : Integrable g (volume.prod
      (volume.restrict (Icc (a - 2) a))))]
    simp only [g, integral_heatKernel (by norm_num : (0 : ℝ) < 2), setIntegral_const,
      Real.volume_real_Icc, smul_eq_mul, mul_one, show a - (a - 2) = 2 by ring,
      max_eq_left (by norm_num : (0 : ℝ) ≤ 2)]
  have hcut : (∫ z in S, A.indicator f z) = cutoffMoment w p a L H := by
    rw [setIntegral_indicator hm, inter_eq_right.mpr hsub]
    apply setIntegral_congr_fun hm
    intro z hz
    dsimp only
    rw [min_eq_left (Real.rpow_le_rpow (hn z) (hB z hz) (by linarith : 0 ≤ p + 1))]
    rfl
  change (∫ z in S, f z) ≤ cutoffMoment w p a L H + 2
  rw [← hcut, ← hgi, ← integral_add hi' hg]
  apply setIntegral_mono_on hi (hi'.add hg) (MeasurableSet.univ.prod measurableSet_Icc)
  intro z hz
  change f z ≤ A.indicator f z + g z
  by_cases h : z ∈ A
  · rw [indicator_of_mem h]
    exact le_add_of_nonneg_right (heatKernel_pos (by norm_num : (0 : ℝ) < 2) _).le
  · rw [indicator_of_notMem h, zero_add]
    exact htail _ hz (lt_of_not_ge fun hx =>
      h ⟨mem_closedBall.mpr (by rwa [dist_zero_right]), hz.2⟩)

/-- Let `p > 1`, `α > 0`, `α(p-1) = 2` and `C,c > 0`. There is a positive constant `B` such
that the following holds for every nonnegative continuous field and positive threshold `T`. On
the two-unit strip ending at `a`, assume the weighted `p` and `p+1` powers are integrable,
and beyond radius `L ≥ 0` the latter is bounded by the time-two heat kernel. Suppose the
squared time derivative is Gaussian integrable on a set containing the strip enlarged by one
on both sides. Assume `CT^(-1/α) ≤ 1` and `LCT^(-1/α) ≤ 1`. For every `H ≥ T`, at every
time and every point within radius `L` of height at least `H`, assume dissipation at least
`c H^((2α+2-N)/α)` on the cylinder of radius `C H^(-1/α)` centered there. Then the
weighted `p+1`-moment on the strip is bounded by two plus `T` times its weighted `p`-moment
and `BT^(1-p)` times the weighted dissipation on the larger set. -/
public theorem weighted_levels (hp : 1 < p) (ha : 0 < α) (hα : α * (p - 1) = 2)
    (hC : 0 < C) (hc : 0 < c) :
    ∃ B > (0 : ℝ), ∀ (w : Z → ℝ), Continuous w → (∀ z, 0 ≤ w z) →
      ∀ (a L T : ℝ), 0 ≤ L → 0 < T → C * T ^ (-α⁻¹) ≤ 1 → L * (C * T ^ (-α⁻¹)) ≤ 1 →
      ∀ U : Set Z, strip N (a - 3) (a + 1) ⊆ U → IntegrableOn (weighted (speedSq w)) U →
      IntegrableOn (weighted (fun z => w z ^ p)) (strip N (a - 2) a) →
      IntegrableOn (weighted (fun z => w z ^ (p + 1))) (strip N (a - 2) a) →
      (∀ z ∈ strip N (a - 2) a, L < ‖z.1‖ →
        weighted (fun z => w z ^ (p + 1)) z ≤ heatKernel X 2 z.1) →
      (∀ H ≥ T, ∀ z : Z, ‖z.1‖ ≤ L → H ≤ w z →
        c * H ^ ((2 * α + 2 - N) / α) ≤ dissipation w z (C * H ^ (-α⁻¹))) →
      (∫ z in strip N (a - 2) a, weighted (fun z => w z ^ (p + 1)) z) ≤
        2 + T * (∫ z in strip N (a - 2) a, weighted (fun z => w z ^ p) z) +
          B * T ^ (1 - p) * ∫ z in U, weighted (speedSq w) z := by
  have hV : 0 < volume.real (ball (0 : X) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  have hk : 0 < coefficient N p C c := by unfold coefficient volumeFactor; positivity
  have hden : 0 < 1 - (2 : ℝ) ^ (1 - p) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  refine ⟨coefficient N p C c / (1 - 2 ^ (1 - p)), by positivity, ?_⟩
  intro w hw hn a L T hL hT hr hLr U hs hi hi₁ hi₂ ht hcost
  let D := ∫ z in U, weighted (speedSq w) z
  have hd : 0 ≤ D := integral_nonneg fun z =>
    mul_nonneg (heatKernel_pos zero_lt_one _).le (sq_nonneg _)
  have step (H) (hH : T ≤ H) : cutoffMoment w p a L (2 * H) ≤ cutoffMoment w p a L H +
      coefficient N p C c * D * H ^ (1 - p) := by
    have hle := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hT hH
      (show -α⁻¹ ≤ 0 by exact neg_nonpos.mpr (by positivity))) hC.le
    have hbound := level_cost hw ha hα hC hc (hT.trans_le hH) (hle.trans hr)
      ((mul_le_mul_of_nonneg_left hle hL).trans hLr) hi hs (fun z hz =>
        hcost _ hH z (by simpa using mem_closedBall.mp hz.1.1) hz.2)
    apply (cutoff_step hw hn hp (hT.trans_le hH) a L).trans
    apply add_le_add le_rfl
    exact hbound.trans (le_of_eq (by unfold D; ring))
  have hcomp : IsCompact (innerStrip N a L) := (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hw.continuousOn
  obtain ⟨H, hH, hb⟩ := dyadic hp hT (mul_nonneg hk.le hd) _ step M
  have hf := full_moment hn hp hi₂ ht
    (fun z hz => (le_abs_self _).trans ((hM z hz).trans hH))
  refine hf.trans ((add_le_add (hb.trans (add_le_add (low_part hw hn hp hT hi₁ L)
    le_rfl)) le_rfl).trans (le_of_eq ?_))
  unfold D momentDensity
  ring

end MathlibExt.Analysis.PDE.EntireHeatThreshold
