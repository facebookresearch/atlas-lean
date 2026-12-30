/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.BallHessian
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

/-!
# Regularity of the envelope on the unit ball

On each smaller concentric ball the envelope is differentiable with Lipschitz derivative
(`BallProblem.envelope_C11`), and it has a second order Taylor expansion wherever its derivative is
differentiable (`BallProblem.envelope_taylor`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open Complex Set Filter MeasureTheory
open scoped ContDiff Topology Convolution

variable {n : ℕ}

theorem formOfHessian_continuous : Continuous
    (formOfHessian : (En n →L[ℝ] En n →L[ℝ] ℝ) → TwoForm n) :=
  (ContinuousLinearMap.continuous _).comp (continuous_const.clm_comp continuous_id)

theorem norm_formOfHessian_le :
    ∃ C, 0 ≤ C ∧ ∀ H : En n →L[ℝ] En n →L[ℝ] ℝ, ‖formOfHessian H‖ ≤ C * ‖H‖ := by
  refine ⟨2 * ‖dcHessian n‖, by positivity, fun H ↦ ?_⟩
  have h1 : ‖formOfHessian H‖ ≤ (((1 : ℕ) : ℝ) + 1) * ‖(dcHessian n).comp H‖ :=
    ContinuousAlternatingMap.norm_alternatizeUncurryFin_le (n := 1) ((dcHessian n).comp H)
  have h2 := (dcHessian n).opNorm_comp_le H
  have h3 : (((1 : ℕ) : ℝ) + 1) = 2 := by norm_num
  rw [h3] at h1
  linarith

theorem abs_formDet_le (A : TwoForm n) : |formDet A| ≤ n.factorial * (2 * ‖A‖) ^ n := by
  have h1 : ∀ i j, ‖formMat A i j‖ ≤ 2 * ‖A‖ := fun i j ↦ by
    have hb : ∀ i : Fin n, ‖(stdVec i : En n)‖ = 1 := fun i ↦ by simp [stdVec]
    have e1 := abs_two_apply_le A (stdVec i) (I • stdVec j)
    have e2 := abs_two_apply_le A (stdVec i) (stdVec j)
    rw [norm_I_smul, hb, hb, mul_one, mul_one] at e1
    rw [hb, hb, mul_one, mul_one] at e2
    calc ‖formMat A i j‖ ≤ |(formMat A i j).re| + |(formMat A i j).im| :=
      Complex.norm_le_abs_re_add_abs_im _
      _ ≤ ‖A‖ + ‖A‖ := add_le_add e1 e2
      _ = 2 * ‖A‖ := by ring
  let abv : AbsoluteValue ℂ ℝ :=
    ⟨⟨norm, norm_mul⟩, norm_nonneg, fun _ ↦ norm_eq_zero, norm_add_le⟩
  have h2 := Matrix.det_le (A := formMat A) (abv := abv) (x := 2 * ‖A‖) h1
  simp only [Fintype.card_fin, nsmul_eq_mul] at h2
  exact (Complex.abs_re_le_norm _).trans h2

theorem Pos.eventually {A : TwoForm n} (hA : Pos A) : ∀ᶠ B in 𝓝 A, OneOne B → Psd B := by
  set τ := formTrace A (stdForm n) + 1 with hτ
  have hτ0 : 0 < τ := by linarith [formTrace_nonneg hA stdForm_pos.psd]
  have h1 : ∀ᶠ B in 𝓝 A, ‖B - A‖ < 1 / τ := by
    have : ContinuousAt (fun B : TwoForm n ↦ ‖B - A‖) A := by fun_prop
    exact this.eventually (gt_mem_nhds (by simpa using hτ0))
  filter_upwards [h1] with B hB hB1
  refine ⟨hB1, fun u ↦ ?_⟩
  have k1 := hA.lower u
  have k2 := (abs_le.mp (abs_two_apply_I_le (B - A) u)).1
  rw [ContinuousAlternatingMap.sub_apply] at k2
  have k3 := mul_le_mul_of_nonneg_right hB.le (sq_nonneg ‖u‖)
  have k4 : 0 ≤ A ![u, I • u] := hA.psd.2 u
  have k5 : ‖u‖ ^ 2 ≤ τ * A ![u, I • u] := by rw [hτ, add_mul]; linarith
  have k6 : 1 / τ * ‖u‖ ^ 2 ≤ A ![u, I • u] := by
    calc 1 / τ * ‖u‖ ^ 2 ≤ 1 / τ * (τ * A ![u, I • u]) :=
          mul_le_mul_of_nonneg_left k5 (by positivity)
      _ = _ := by field_simp
  linarith

namespace BallProblem

variable (P : BallProblem n) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)

include hr0 hr1 in
theorem envelope_C11 : ∃ K : NNReal,
    LipschitzOnWith K (fderiv ℝ P.envelope) (Metric.ball 0 (r + 3 * radiusStep r)) ∧
    ∀ x ∈ Metric.ball (0 : En n) (r + 3 * radiusStep r), DifferentiableAt ℝ P.envelope x := by
  have hs := radiusStep_pos hr1
  have h8 := radiusStep_sum (r := r)
  obtain ⟨K, ρ₀, hK, hρ₀, hH⟩ := P.mollEnvelope_hess hr0 hr1
  obtain ⟨L, hL, hcl⟩ := P.mollEnvelope_close hr0 hr1
  set S := Metric.ball (0 : En n) (r + 3 * radiusStep r) with hS
  let m := min ρ₀ (radiusStep r / 2)
  have hm : 0 < m := by positivity
  let ρ : ℕ → ℝ := fun j ↦ m / (j + 2)
  have hρ : ∀ j, 0 < ρ j := fun j ↦ by positivity
  have hρm : ∀ j, ρ j < m := fun j ↦ by
    have : (1 : ℝ) < j + 2 := by have := Nat.cast_nonneg (α := ℝ) j; linarith
    exact div_lt_self hm this
  have hρ1 : ∀ j, ρ j < ρ₀ := fun j ↦ (hρm j).trans_le (min_le_left _ _)
  have hρ2 : ∀ j, ρ j ≤ radiusStep r := fun j ↦
    ((hρm j).le.trans (min_le_right _ _)).trans (by linarith)
  have hρt : Tendsto ρ atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ ↦ (j : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact h1.const_div_atTop m
  let g : ℕ → En n → ℝ := fun j ↦ P.mollEnvelope hr0 hr1 (ρ j) (hρ j)
  have hg : ∀ j, ContDiff ℝ 2 (g j) :=
    fun j ↦ (P.mollEnvelope_contDiff hr0 hr1 (hρ j)).of_le (by simp)
  have hgd : ∀ j x, HasFDerivAt (g j) (fderiv ℝ (g j) x) x := fun j x ↦
    ((hg j).differentiable (by norm_num) x).hasFDerivAt
  have hgd1 : ∀ j, ContDiff ℝ 1 (fderiv ℝ (g j)) := fun j ↦ (hg j).fderiv_right (by norm_num)
  have hcauchy : UniformCauchySeqOn (fun j x ↦ fderiv ℝ (g j) x) atTop S := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    set τ := min (radiusStep r) (ε / (4 * K + 1) / 2) with hτ
    have hτ0 : 0 < τ := by positivity
    have hτ1 : τ ≤ radiusStep r := min_le_left _ _
    have hτ2 : 2 * K * τ ≤ ε / 4 := by
      have : τ ≤ ε / (4 * K + 1) / 2 := min_le_right _ _
      calc 2 * K * τ ≤ 2 * K * (ε / (4 * K + 1) / 2) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = K * ε / (4 * K + 1) := by ring
        _ ≤ ε / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hev : ∀ᶠ j in atTop, 4 * L * ρ j / τ < ε / 4 := by
      have : Tendsto (fun j ↦ 4 * L * ρ j / τ) atTop (𝓝 (4 * L * 0 / τ)) :=
        (hρt.const_mul (4 * L)).div_const τ
      exact this.eventually (gt_mem_nhds (by simpa using hε))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    refine ⟨N, fun i hi j hj x hx ↦ ?_⟩
    have hx1 : ‖x‖ < r + 3 * radiusStep r := by simpa [hS] using hx
    have hy1 : ∀ y ∈ Metric.closedBall x τ, ‖y‖ ≤ r + 4 * radiusStep r := fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      calc ‖y‖ = ‖(y - x) + x‖ := by congr 1; abel
        _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    have hf : ContDiff ℝ 2 (fun y ↦ g i y - g j y) := (hg i).sub (hg j)
    have hfd : fderiv ℝ (fun y ↦ g i y - g j y) = fun y ↦ fderiv ℝ (g i) y - fderiv ℝ (g j) y := by
      funext y; exact ((hgd i y).sub (hgd j y)).fderiv
    have h1 := norm_fderiv_le_of_small hf (x := x) (τ := τ) (ε := L * (ρ i + ρ j)) (K := 2 * K) hτ0
      (by positivity) (by have := hρ i; have := hρ j; positivity) (fun y hy ↦ by
        rw [hfd]
        have e : fderiv ℝ (fun y ↦ fderiv ℝ (g i) y - fderiv ℝ (g j) y) y =
            fderiv ℝ (fderiv ℝ (g i)) y - fderiv ℝ (fderiv ℝ (g j)) y :=
          fderiv_fun_sub ((hgd1 i).differentiable (by norm_num) y)
            ((hgd1 j).differentiable (by norm_num) y)
        rw [e]
        have a1 := hH (ρ i) (hρ i) (hρ1 i) y (hy1 y hy)
        have a2 := hH (ρ j) (hρ j) (hρ1 j) y (hy1 y hy)
        have a3 := norm_sub_le (fderiv ℝ (fderiv ℝ (g i)) y) (fderiv ℝ (fderiv ℝ (g j)) y)
        have a4 := add_le_add a1 a2
        rw [← two_mul] at a4
        exact a3.trans a4)
      (fun y hy ↦ by
        have a1 := hcl (ρ i) (hρ i) (hρ2 i) y (hy1 y hy)
        have a2 := hcl (ρ j) (hρ j) (hρ2 j) y (hy1 y hy)
        have a3 : g i y - g j y = (g i y - P.envelope y) - (g j y - P.envelope y) := by ring
        rw [a3]
        exact (abs_sub _ _).trans (by rw [mul_add]; exact add_le_add a1 a2))
    rw [hfd] at h1
    simp only at h1
    rw [dist_eq_norm]
    have h2 := hN i hi
    have h3 := hN j hj
    have h4 : 2 * (L * (ρ i + ρ j)) / τ = (4 * L * ρ i / τ + 4 * L * ρ j / τ) / 2 := by
      field_simp; ring
    rw [h4] at h1
    linarith
  have hlim : ∀ x ∈ S, Tendsto (fun j ↦ fderiv ℝ (g j) x) atTop
      (𝓝 (limUnder atTop fun j ↦ fderiv ℝ (g j) x)) := fun x hx ↦
    (hcauchy.cauchySeq hx).tendsto_limUnder
  have hunif := hcauchy.tendstoUniformlyOn_of_tendsto hlim
  have hSo : IsOpen S := Metric.isOpen_ball
  have hder : ∀ x ∈ S, HasFDerivAt P.envelope (limUnder atTop fun j ↦ fderiv ℝ (g j) x) x :=
    fun x hx ↦ hasFDerivAt_of_tendstoUniformlyOn hSo hunif (fun j x _ ↦ hgd j x)
      (fun x hx ↦ by
        have hx1 : ‖x‖ ≤ r + 4 * radiusStep r := by
          have : ‖x‖ < r + 3 * radiusStep r := by simpa [hS] using hx
          linarith
        rw [tendsto_iff_dist_tendsto_zero]
        have h1 : Tendsto (fun j ↦ L * ρ j) atTop (𝓝 0) := by simpa using hρt.const_mul L
        refine squeeze_zero (fun j ↦ dist_nonneg) (fun j ↦ ?_) h1
        rw [Real.dist_eq]
        exact hcl (ρ j) (hρ j) (hρ2 j) x hx1) hx
  refine ⟨⟨K, hK⟩, ?_, fun x hx ↦ (hder x hx).differentiableAt⟩
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [(hder x hx).fderiv, (hder y hy).fderiv]
  refine le_of_tendsto ((hlim x hx).dist (hlim y hy)) (Eventually.of_forall fun j ↦ ?_)
  have hconv : Convex ℝ S := convex_ball _ _
  have h1 := hconv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ (g j)) (C := K)
    (fun z _ ↦ (hgd1 j).differentiable (by norm_num) z)
    (fun z hz ↦ hH (ρ j) (hρ j) (hρ1 j) z (by
      have : ‖z‖ < r + 3 * radiusStep r := by simpa [hS] using hz
      linarith)) hy hx
  rw [dist_eq_norm, dist_eq_norm]
  exact h1

-- The polynomial `y ↦ c + D (y - x₀) + H (y - x₀) (y - x₀) / 2` of degree at most two on `ℂⁿ`.
def taylorTwo (x₀ : En n) (c : ℝ) (D : En n →L[ℝ] ℝ) (H : En n →L[ℝ] En n →L[ℝ] ℝ) (y : En n) : ℝ :=
  c + D (y - x₀) + 1 / 2 * H (y - x₀) (y - x₀)

private theorem taylorTwo_fderiv {x₀ : En n} {c : ℝ} {D : En n →L[ℝ] ℝ}
    {H : En n →L[ℝ] En n →L[ℝ] ℝ} (hH : ∀ u v, H u v = H v u) (y : En n) :
    HasFDerivAt (taylorTwo x₀ c D H) (D + H (y - x₀)) y := by
  have h1 : HasFDerivAt (fun y : En n ↦ y - x₀) (ContinuousLinearMap.id ℝ (En n)) y :=
    (hasFDerivAt_id y).sub_const x₀
  have h2 : HasFDerivAt (fun y ↦ D (y - x₀)) (D.comp (ContinuousLinearMap.id ℝ (En n))) y :=
    D.hasFDerivAt.comp y h1
  have h3 : HasFDerivAt (fun y ↦ H (y - x₀)) (H.comp (ContinuousLinearMap.id ℝ (En n))) y :=
    H.hasFDerivAt.comp y h1
  have h4 := h3.clm_apply h1
  have h5 := (h2.const_add c).add (h4.const_mul (1 / 2 : ℝ))
  refine h5.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]
  rw [hH v (y - x₀)]; ring

theorem taylorTwo_contDiff {x₀ : En n} {c : ℝ} {D : En n →L[ℝ] ℝ} {H : En n →L[ℝ] En n →L[ℝ] ℝ} :
    ContDiff ℝ ∞ (taylorTwo x₀ c D H) := by
  have h1 : ContDiff ℝ ∞ fun y : En n ↦ y - x₀ := contDiff_id.sub contDiff_const
  exact (contDiff_const.add (D.contDiff.comp h1)).add
    (contDiff_const.mul ((H.contDiff.comp h1).clm_apply h1))

theorem taylorTwo_hess {x₀ : En n} {c : ℝ} {D : En n →L[ℝ] ℝ} {H : En n →L[ℝ] En n →L[ℝ] ℝ}
    (hH : ∀ u v, H u v = H v u) (y : En n) : fderiv ℝ (fderiv ℝ (taylorTwo x₀ c D H)) y = H := by
  have h1 : fderiv ℝ (taylorTwo x₀ c D H) = fun y ↦ D + H (y - x₀) := by
    funext y; exact (taylorTwo_fderiv hH y).fderiv
  rw [h1]
  have h2 : HasFDerivAt (fun y ↦ D + H (y - x₀)) (H.comp (ContinuousLinearMap.id ℝ (En n))) y :=
    (H.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x₀)).const_add D
  rw [h2.fderiv]; ext u v; rfl

theorem envelope_taylor {x₀ : En n} {U : Set (En n)} (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hd : ∀ x ∈ U, DifferentiableAt ℝ P.envelope x)
    (hd2 : DifferentiableAt ℝ (fderiv ℝ P.envelope) x₀) :
    (∀ u v, fderiv ℝ (fderiv ℝ P.envelope) x₀ u v = fderiv ℝ (fderiv ℝ P.envelope) x₀ v u) ∧
      ∀ η > 0, ∃ s > 0, ∀ y, ‖y - x₀‖ < s →
        |P.envelope y - taylorTwo x₀ (P.envelope x₀) (fderiv ℝ P.envelope x₀)
          (fderiv ℝ (fderiv ℝ P.envelope) x₀) y| ≤ η * ‖y - x₀‖ ^ 2 := by
  set D := fderiv ℝ P.envelope with hD
  set H := fderiv ℝ D x₀ with hH
  have hev : ∀ᶠ y in 𝓝 x₀, HasFDerivAt P.envelope (D y) y := by
    filter_upwards [hU.mem_nhds hx₀] with y hy using (hd y hy).hasFDerivAt
  have hsym : ∀ u v, H u v = H v u := fun u v ↦
    second_derivative_symmetric_of_eventually hev hd2.hasFDerivAt u v
  refine ⟨hsym, fun η hη ↦ ?_⟩
  have h1 := hd2.hasFDerivAt.isLittleO.def hη
  obtain ⟨s, hs, hsb⟩ := Metric.mem_nhds_iff.mp (h1.and hev)
  refine ⟨s, hs, fun y hy ↦ ?_⟩
  have hsub : Metric.closedBall x₀ ‖y - x₀‖ ⊆ Metric.ball x₀ s :=
    Metric.closedBall_subset_ball hy
  have h2 : ∀ z ∈ Metric.closedBall x₀ ‖y - x₀‖,
      HasFDerivWithinAt (fun z ↦ P.envelope z - taylorTwo x₀ (P.envelope x₀) (D x₀) H z)
        (D z - (D x₀ + H (z - x₀))) (Metric.closedBall x₀ ‖y - x₀‖) z := fun z hz ↦
    ((hsb (hsub hz)).2.sub (taylorTwo_fderiv hsym z)).hasFDerivWithinAt
  have h3 := (convex_closedBall x₀ ‖y - x₀‖).norm_image_sub_le_of_norm_hasFDerivWithin_le h2
    (C := η * ‖y - x₀‖) (fun z hz ↦ by
      have a1 := (hsb (hsub hz)).1
      have a2 : D z - (D x₀ + H (z - x₀)) = D z - D x₀ - H (z - x₀) := by abel
      rw [a2]
      refine a1.trans (mul_le_mul_of_nonneg_left ?_ hη.le)
      simpa [dist_eq_norm] using hz)
    (Metric.mem_closedBall_self (norm_nonneg _)) (by simp [dist_eq_norm] : y ∈ _)
  have h4 : taylorTwo x₀ (P.envelope x₀) (D x₀) H x₀ = P.envelope x₀ := by simp [taylorTwo]
  simp only [h4, sub_self, sub_zero, Real.norm_eq_abs] at h3
  rw [pow_two, ← mul_assoc]; exact h3

end BallProblem

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
