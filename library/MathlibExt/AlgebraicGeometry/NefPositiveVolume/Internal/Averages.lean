/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.MeanValue
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Averages of functions with a lower bound on the Levi form

Let `U` be `C²` on `ℂⁿ` with `|U| ≤ C₀` and Levi form bounded below by `-C` on the closed ball of
radius `R > 0` about `x`. For `0 < 8r ≤ R`, let `p` be a continuous nonnegative kernel of mass one
supported in the closed radius-`r` ball about zero, with `p ≤ Λ / r^(2n)`. For fixed `A ≥ 1` and
nonnegative `C₀, C, Λ`, `mollify p U x` bounds `U` from above on the radius-`r` ball up to
`K / log (R/r) + C r²` and is attained within that error on the radius-`r/A` ball, with `K`
independent of `r, x, U, p` (`avg_compare`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open Complex Set Filter MeasureTheory
open scoped ContDiff Topology

variable {n : ℕ}

theorem secondDeriv_normSq (x z u : En n) :
    secondDeriv (fun w ↦ ‖w - x‖ ^ 2) z u = 2 * ‖u‖ ^ 2 := by
  have h1 : fderiv ℝ (fun w : En n ↦ ‖w - x‖ ^ 2) = fun w ↦ (2 : ℝ) • (innerSL ℝ (w - x)) := by
    funext w
    have h2 := (hasStrictFDerivAt_norm_sq (w - x)).hasFDerivAt.comp w
      ((hasFDerivAt_id (𝕜 := ℝ) w).sub_const x)
    have h3 : fderiv ℝ (fun w : En n ↦ ‖w - x‖ ^ 2) w = _ := h2.fderiv
    rw [h3]; ext v; simp [two_mul]
  have h4 : HasFDerivAt (fun w : En n ↦ (2 : ℝ) • (innerSL ℝ (w - x) : En n →L[ℝ] ℝ))
      ((2 : ℝ) • (innerSL ℝ : En n →L[ℝ] En n →L[ℝ] ℝ)) z := by
    have h5 := ((innerSL ℝ : En n →L[ℝ] En n →L[ℝ] ℝ).hasFDerivAt (x := z - x)).comp z
      ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const x)
    exact (h5.const_smul (2 : ℝ)).congr_fderiv (by ext v w; simp)
  rw [secondDeriv_eq, h1, h4.fderiv]
  exact congrArg (2 * ·) (real_inner_self_eq_norm_sq u)

theorem contDiff_normSq (x : En n) : ContDiff ℝ ∞ fun w : En n ↦ ‖w - x‖ ^ 2 :=
  (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)

theorem norm_I_smul (u : En n) : ‖I • u‖ = ‖u‖ := by rw [norm_smul]; simp

theorem avg_compare {Λ C0 C R A : ℝ} (hΛ : 0 ≤ Λ) (hC0 : 0 ≤ C0) (hC : 0 ≤ C) (hR : 0 < R)
    (hA : 1 ≤ A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (r : ℝ) (x : En n) (U : En n → ℝ) (p : En n → ℝ), 0 < r → 8 * r ≤ R →
      ContDiff ℝ 2 U → (∀ y ∈ Metric.closedBall x R, |U y| ≤ C0) →
      (∀ y ∈ Metric.closedBall x R, ∀ u,
        -C * ‖u‖ ^ 2 ≤ secondDeriv U y u + secondDeriv U y (I • u)) →
      Continuous p → (∀ y, 0 ≤ p y) → (∀ y, r < ‖y‖ → p y = 0) → (∫ y, p y = 1) →
      (∀ y, p y ≤ Λ / r ^ (2 * n)) →
      (∀ y ∈ Metric.closedBall x r,
        U y ≤ (∫ q, p q * U (x - q)) + K / Real.log (R / r) + C * r ^ 2) ∧
      ∃ y ∈ Metric.closedBall x (r / A),
        (∫ q, p q * U (x - q)) ≤ U y + K / Real.log (R / r) + C * r ^ 2 := by
  set B : ℝ := C0 + C * R ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlA : 0 ≤ Real.log A := Real.log_nonneg hA
  set K1 : ℝ := 9 ^ n * Λ * kernelMass n with hK1
  have hK10 : 0 ≤ K1 := by have := kernelMass_pos (n := n); positivity
  refine ⟨2 * B * (K1 * Real.log 4 + Real.log 4 + Real.log A), by positivity, ?_⟩
  intro r x U p hr h8 hU hUb hUL hpc hp0 hps hp1 hpΛ
  have hrR : r < R := by linarith
  have hlogpos : 0 < Real.log (R / r) := Real.log_pos (by rwa [lt_div_iff₀ hr, one_mul])
  let V : En n → ℝ := fun w ↦ U w + C / 4 * ‖w - x‖ ^ 2
  have cN : ContDiff ℝ 2 fun w : En n ↦ ‖w - x‖ ^ 2 := (contDiff_normSq x).of_le (by simp)
  have hV : ContDiff ℝ 2 V := hU.add (contDiff_const.mul cN)
  have hVL : ∀ y ∈ Metric.closedBall x R, ∀ u, 0 ≤ secondDeriv V y u + secondDeriv V y (I • u) :=
    fun y hy u ↦ by
    have e : ∀ u, secondDeriv V y u = secondDeriv U y u + C / 4 * (2 * ‖u‖ ^ 2) := fun u ↦ by
      have h1 : secondDeriv V y u = _ :=
        secondDeriv_add hU.contDiffAt (contDiff_const.mul cN).contDiffAt u
      rw [h1, secondDeriv_const_mul cN.contDiffAt, secondDeriv_normSq]
    rw [e, e, norm_I_smul]
    linarith [hUL y hy u]
  have hVub : ∀ y ∈ Metric.closedBall x R, |V y| ≤ B := fun y hy ↦ by
    have h1 := hUb y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have h2 : ‖y - x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
    have h3 : |C / 4 * ‖y - x‖ ^ 2| ≤ C * R ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith [sq_nonneg ‖y - x‖]
    exact (abs_add_le _ _).trans (add_le_add h1 h3)
  have hUV : ∀ y ∈ Metric.closedBall x r, U y ≤ V y ∧ V y ≤ U y + C * r ^ 2 := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have h2 : ‖y - x‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
    have h3 : 0 ≤ C / 4 * ‖y - x‖ ^ 2 := by positivity
    have h4 : C / 4 * ‖y - x‖ ^ 2 ≤ C * r ^ 2 := by nlinarith [sq_nonneg ‖y - x‖]
    simp only [V]
    exact ⟨by linarith, by linarith⟩
  -- growth between two radii
  have growth : ∀ (s t : ℝ), 0 < s → s ≤ t → t < R → s ≤ r → ∀ a : ℝ,
      (∀ w ∈ Metric.closedBall x s, V w ≤ a) → a ≤ B → -B ≤ a →
      ∀ w ∈ Metric.closedBall x t, V w ≤ a + 2 * B * (Real.log (t / s) / Real.log (R / r)) := by
    intro s t hs hst htR hsr a ha haB haB' w hw
    have hts : 1 ≤ t / s := by rwa [one_le_div hs]
    have hlts : 0 ≤ Real.log (t / s) := Real.log_nonneg hts
    by_cases hws : ‖w - x‖ ≤ s
    · have := ha w (by rwa [Metric.mem_closedBall, dist_eq_norm])
      have h1 : 0 ≤ 2 * B * (Real.log (t / s) / Real.log (R / r)) := by positivity
      linarith
    · push Not at hws
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      have hsR : s < R := by linarith
      have h1 := three_circle hs hsR (fun z _ ↦ hV.contDiffAt) hVL ha
        (fun z hz ↦ (abs_le.mp (hVub z hz)).2) haB
        (z := w) (by rw [Metric.mem_closedBall, dist_eq_norm]; linarith) hws.le
      have h2 : Real.log (‖w - x‖ / s) ≤ Real.log (t / s) :=
        Real.log_le_log (by have := hs.trans hws; positivity) (by gcongr)
      have h3 : Real.log (R / r) ≤ Real.log (R / s) :=
        Real.log_le_log (by positivity) (by gcongr)
      have h4 : Real.log (‖w - x‖ / s) / Real.log (R / s) ≤
          Real.log (t / s) / Real.log (R / r) := by gcongr
      have h5 : (B - a) * (Real.log (‖w - x‖ / s) / Real.log (R / s)) ≤
          (2 * B) * (Real.log (t / s) / Real.log (R / r)) := by
        have h6 : 0 ≤ Real.log (‖w - x‖ / s) / Real.log (R / s) := by
          have : 0 ≤ Real.log (‖w - x‖ / s) := Real.log_nonneg (by rw [one_le_div hs]; exact hws.le)
          have h7 : 0 ≤ Real.log (R / s) := hlogpos.le.trans h3
          positivity
        exact mul_le_mul (by linarith) h4 h6 (by positivity)
      linarith
  have hsub : ∀ {s : ℝ}, s ≤ R → Metric.closedBall x s ⊆ Metric.closedBall x R := fun h ↦
    Metric.closedBall_subset_closedBall h
  obtain ⟨y1, hy1, hmax1⟩ := (isCompact_closedBall x r).exists_isMaxOn
    ⟨x, Metric.mem_closedBall_self hr.le⟩ hV.continuous.continuousOn
  have hM1 : |V y1| ≤ B := hVub y1 (hsub hrR.le hy1)
  set b4 : ℝ := V y1 + 2 * B * (Real.log (4 * r / r) / Real.log (R / r)) with hb4
  have hV4 : ∀ w ∈ Metric.closedBall x (4 * r), V w ≤ b4 :=
    growth r (4 * r) hr (by linarith) (by linarith) le_rfl (V y1) (fun w hw ↦ hmax1 hw)
      (abs_le.mp hM1).2 (abs_le.mp hM1).1
  have h4r : 4 * r / r = 4 := by field_simp
  rw [h4r] at hb4
  set oo : ℝ := 2 * B * (Real.log 4 / Real.log (R / r)) with hoo
  have hoo0 : 0 ≤ oo := by positivity
  have hball1 : ∀ q : En n, ‖q‖ ≤ 1 → y1 + (3 * r) • q ∈ Metric.closedBall x (4 * r) :=
    fun q hq ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hy1 ⊢
    calc ‖y1 + (3 * r) • q - x‖ = ‖(y1 - x) + (3 * r) • q‖ := by congr 1; abel
      _ ≤ ‖y1 - x‖ + ‖(3 * r) • q‖ := norm_add_le _ _
      _ ≤ r + 3 * r * 1 := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          gcongr
      _ = 4 * r := by ring
  have mv := mean_value hV (z := y1) (s := 3 * r) (C := 0) (by positivity) le_rfl (fun y hy u ↦ by
    have h1 := hVL y (hsub (show 4 * r ≤ R by linarith) (by
      rw [Metric.mem_closedBall, dist_eq_norm] at hy hy1 ⊢
      calc ‖y - x‖ ≤ ‖y - y1‖ + ‖y1 - x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 4 * r := by linarith)) u
    simpa using h1)
  simp only [zero_mul, add_zero] at mv
  have int6 : ∀ g : En n → ℝ, Continuous g →
      Integrable fun y : En n ↦ 6 * truncParaboloid y ^ 2 * g y :=
    fun g hg ↦ by
      refine (integrable_truncParaboloid (n := n) (k := 2) (by norm_num) (g := fun y ↦ 6 * g y)
        (by fun_prop)).congr (Eventually.of_forall fun y ↦ by ring)
  have hVc : Continuous V := hV.continuous
  have hVl : Continuous fun q : En n ↦ V (y1 + (3 * r) • q) := hVc.comp (by fun_prop)
  have mv2 : ∫ q : En n, 6 * truncParaboloid q ^ 2 * (b4 - V (y1 + (3 * r) • q)) ≤
    kernelMass n * oo := by
    have h1 : ∫ q : En n, 6 * truncParaboloid q ^ 2 * (b4 - V (y1 + (3 * r) • q)) =
        kernelMass n * b4 - ∫ q : En n, 6 * truncParaboloid q ^ 2 * V (y1 + (3 * r) • q) := by
      rw [← integral_congr_ae (Eventually.of_forall fun q : En n ↦
        (mul_sub (6 * truncParaboloid q ^ 2) b4 (V (y1 + (3 * r) • q))).symm),
        integral_sub (int6 _ continuous_const) (int6 _ hVl), integral_mul_const, kernelMass]
    rw [h1, hb4]
    linarith
  have hpcs : HasCompactSupport p := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : En n) r) ?_
    intro y hy
    rw [mem_closedBall_zero_iff]
    by_contra h
    exact hy (hps y (not_le.mp h))
  have intp : ∀ g : En n → ℝ, Continuous g → Integrable fun y : En n ↦ p y * g y := fun g hg ↦
    (hpc.mul hg).integrable_of_hasCompactSupport hpcs.mul_right
  have hV2 : Continuous fun q : En n ↦ V (x - q) := hVc.comp (by fun_prop)
  have hU2 : Continuous fun q : En n ↦ U (x - q) := hU.continuous.comp (by fun_prop)
  have hmem : ∀ q, p q ≠ 0 → x - q ∈ Metric.closedBall x r := fun q hq ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_contra h
    exact hq (hps q (by simpa using h))
  have hpos : (0 : ℝ) < 3 * r := by positivity
  have hfin : Module.finrank ℝ (En n) = 2 * n := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
  have cov : ∫ q : En n, p q * (b4 - V (x - q)) =
      (3 * r) ^ (2 * n) * ∫ q : En n, p (x - (y1 + (3 * r) • q)) * (b4 - V (y1 + (3 * r) • q)) := by
    have h1 : ∫ q : En n, p q * (b4 - V (x - q)) = ∫ w : En n, p (x - w) * (b4 - V w) := by
      rw [← integral_sub_left_eq_self (fun q ↦ p q * (b4 - V (x - q))) volume x]
      simp
    have h2 : ∫ w : En n, p (x - w) * (b4 - V w) =
        ∫ w : En n, p (x - (y1 + w)) * (b4 - V (y1 + w)) :=
      (integral_add_left_eq_self (fun w ↦ p (x - w) * (b4 - V w)) y1).symm
    have h3 := Measure.integral_comp_smul (volume : Measure (En n))
      (fun w ↦ p (x - (y1 + w)) * (b4 - V (y1 + w))) (3 * r)
    rw [hfin, abs_of_nonneg (by positivity), smul_eq_mul] at h3
    rw [h1, h2, h3, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have le1 : ∫ q : En n, p (x - (y1 + (3 * r) • q)) * (b4 - V (y1 + (3 * r) • q)) ≤
      ∫ q : En n, Λ / r ^ (2 * n) * (6 * truncParaboloid q ^ 2 * (b4 - V (y1 + (3 * r) • q))) := by
    have hpc2 : Continuous fun q : En n ↦ p (x - (y1 + (3 * r) • q)) := hpc.comp (by fun_prop)
    refine integral_mono ?_ ((int6 _ (continuous_const.sub hVl)).const_mul _) fun q ↦ ?_
    · refine ((hpc2.mul (continuous_const.sub hVl))).integrable_of_hasCompactSupport
        (HasCompactSupport.mul_right ?_)
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : En n) 1) ?_
      intro q hq
      rw [mem_closedBall_zero_iff]
      have h1 : x - (x - (y1 + (3 * r) • q)) ∈ Metric.closedBall x r := hmem _ hq
      rw [sub_sub_cancel, Metric.mem_closedBall, dist_eq_norm] at h1
      rw [Metric.mem_closedBall, dist_eq_norm] at hy1
      have h2 : ‖(3 * r) • q‖ ≤ 2 * r := by
        calc ‖(3 * r) • q‖ = ‖(y1 + (3 * r) • q - x) - (y1 - x)‖ := by congr 1; abel
          _ ≤ ‖y1 + (3 * r) • q - x‖ + ‖y1 - x‖ := norm_sub_le _ _
          _ ≤ 2 * r := by linarith
      rw [norm_smul, Real.norm_of_nonneg hpos.le] at h2
      by_contra h
      push Not at h
      nlinarith
    · simp only
      by_cases hq : p (x - (y1 + (3 * r) • q)) = 0
      · rw [hq, zero_mul]
        by_cases hq1 : ‖q‖ ≤ 1
        · have := hV4 _ (hball1 q hq1)
          have : 0 ≤ b4 - V (y1 + (3 * r) • q) := by linarith
          positivity
        · rw [truncParaboloid_zero (not_le.mp hq1).le]; simp
      · have h1 := hmem _ hq
        rw [sub_sub_cancel, Metric.mem_closedBall, dist_eq_norm] at h1
        have hy1' := hy1
        rw [Metric.mem_closedBall, dist_eq_norm] at hy1'
        have h2 : ‖(3 * r) • q‖ ≤ 2 * r := by
          calc ‖(3 * r) • q‖ = ‖(y1 + (3 * r) • q - x) - (y1 - x)‖ := by congr 1; abel
            _ ≤ ‖y1 + (3 * r) • q - x‖ + ‖y1 - x‖ := norm_sub_le _ _
            _ ≤ 2 * r := by linarith
        rw [norm_smul, Real.norm_of_nonneg hpos.le] at h2
        have hq23 : ‖q‖ ≤ 2 / 3 := by
          by_contra h
          push Not at h
          nlinarith
        have h3 : 5 / 9 ≤ truncParaboloid q := by
          refine le_trans ?_ (le_max_right _ _)
          have : ‖q‖ ^ 2 ≤ (2 / 3) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hq23 2
          linarith
        have h4 : 1 ≤ 6 * truncParaboloid q ^ 2 := by nlinarith
        have h5 : 0 ≤ b4 - V (y1 + (3 * r) • q) := by
          have := hV4 _ (hball1 q (by linarith)); linarith
        calc p (x - (y1 + (3 * r) • q)) * (b4 - V (y1 + (3 * r) • q))
            ≤ Λ / r ^ (2 * n) * (b4 - V (y1 + (3 * r) • q)) :=
              mul_le_mul_of_nonneg_right (hpΛ _) h5
          _ ≤ Λ / r ^ (2 * n) * (6 * truncParaboloid q ^ 2 * (b4 - V (y1 + (3 * r) • q))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact le_mul_of_one_le_left h5 h4
  have key : ∫ q : En n, p q * (b4 - V (x - q)) ≤ K1 * oo := by
    rw [cov]
    calc (3 * r) ^ (2 * n) * ∫ q : En n, p (x - (y1 + (3 * r) • q)) * (b4 - V (y1 + (3 * r) • q))
        ≤ (3 * r) ^ (2 * n) * ∫ q : En n, Λ / r ^ (2 * n) *
            (6 * truncParaboloid q ^ 2 * (b4 - V (y1 + (3 * r) • q))) :=
          mul_le_mul_of_nonneg_left le1 (by positivity)
      _ = 9 ^ n * Λ * ∫ q : En n, 6 * truncParaboloid q ^ 2 * (b4 - V (y1 + (3 * r) • q)) := by
          rw [integral_const_mul]
          have h1 : r ^ (2 * n) ≠ 0 := by positivity
          have h2 : (3 * r) ^ (2 * n) = 9 ^ n * r ^ (2 * n) := by
            rw [mul_pow, pow_mul 3 2 n]; norm_num
          rw [h2, ← mul_assoc]
          congr 1
          field_simp
      _ ≤ 9 ^ n * Λ * (kernelMass n * oo) := mul_le_mul_of_nonneg_left mv2 (by positivity)
      _ = K1 * oo := by rw [hK1]; ring
  have key2 : ∫ q : En n, p q * (b4 - V (x - q)) = b4 - ∫ q : En n, p q * V (x - q) := by
    rw [← integral_congr_ae (Eventually.of_forall fun q : En n ↦
      (mul_sub (p q) b4 (V (x - q))).symm),
      integral_sub (intp _ continuous_const) (intp _ hV2), integral_mul_const, hp1, one_mul]
  have cmp1 : ∫ q : En n, p q * V (x - q) ≤ (∫ q : En n, p q * U (x - q)) + C * r ^ 2 := by
    have h1 : (∫ q : En n, p q * U (x - q)) + C * r ^ 2 =
        ∫ q : En n, p q * (U (x - q) + C * r ^ 2) := by
      rw [← integral_congr_ae (Eventually.of_forall fun q : En n ↦
        (mul_add (p q) (U (x - q)) (C * r ^ 2)).symm),
        integral_add (intp _ hU2) (intp _ continuous_const), integral_mul_const, hp1, one_mul]
    rw [h1]
    refine integral_mono (intp _ hV2) (intp _ (hU2.add continuous_const)) fun q ↦ ?_
    simp only
    by_cases hq : p q = 0
    · rw [hq]; simp
    · exact mul_le_mul_of_nonneg_left (hUV _ (hmem q hq)).2 (hp0 q)
  have cmp2 : ∫ q : En n, p q * U (x - q) ≤ ∫ q : En n, p q * V (x - q) := by
    refine integral_mono (intp _ hU2) (intp _ hV2) fun q ↦ ?_
    simp only
    by_cases hq : p q = 0
    · rw [hq]; simp
    · exact mul_le_mul_of_nonneg_left (hUV _ (hmem q hq)).1 (hp0 q)
  have cmp3 : ∫ q : En n, p q * V (x - q) ≤ b4 := by
    have h1 : 0 ≤ ∫ q : En n, p q * (b4 - V (x - q)) := by
      refine integral_nonneg fun q ↦ ?_
      simp only [Pi.zero_apply]
      by_cases hq : p q = 0
      · rw [hq]; simp
      · have := hV4 _ (Metric.closedBall_subset_closedBall (by linarith) (hmem q hq))
        exact mul_nonneg (hp0 q) (by linarith)
    linarith
  have hKoo : 2 * B * (K1 * Real.log 4 + Real.log 4 + Real.log A) / Real.log (R / r) =
      K1 * oo + oo + 2 * B * (Real.log A / Real.log (R / r)) := by rw [hoo]; ring
  have hooA : 0 ≤ 2 * B * (Real.log A / Real.log (R / r)) := by positivity
  rw [hKoo]
  constructor
  · intro y hy
    have h1 := (hUV y hy).1
    have h2 : V y ≤ V y1 := hmax1 hy
    linarith
  · have hrA : 0 < r / A := by positivity
    have hrA' : r / A ≤ r := div_le_self hr.le hA
    obtain ⟨y2, hy2, hmax2⟩ := (isCompact_closedBall x (r / A)).exists_isMaxOn
      ⟨x, Metric.mem_closedBall_self hrA.le⟩ hV.continuous.continuousOn
    have hM2 : |V y2| ≤ B := hVub y2 (hsub (by linarith) hy2)
    have h3 := growth (r / A) r hrA hrA' hrR hrA' (V y2) (fun w hw ↦ hmax2 hw)
      (abs_le.mp hM2).2 (abs_le.mp hM2).1 y1 hy1
    have h4 : r / (r / A) = A := by field_simp
    rw [h4] at h3
    have h5 := (hUV y2 (Metric.closedBall_subset_closedBall hrA' hy2)).2
    refine ⟨y2, hy2, ?_⟩
    have h6 : 0 ≤ K1 * oo := by positivity
    linarith

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
