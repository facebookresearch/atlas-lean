/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.ThreeCircles
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# A mean value inequality on balls

A function of class `C²` on `ℂⁿ` whose Levi form is bounded below is at most its average against a
fixed kernel supported in a ball, up to an error term controlled by the lower bound (`mean_value`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open Complex Set Filter MeasureTheory
open scoped ContDiff Topology

variable {n : ℕ}

-- The truncated paraboloid `max 0 (1 - ‖y‖ ^ 2)` on `ℂⁿ`.
def truncParaboloid (y : En n) : ℝ := max 0 (1 - ‖y‖ ^ 2)

private theorem truncParaboloid_continuous : Continuous (truncParaboloid : En n → ℝ) :=
    by unfold truncParaboloid; fun_prop

private theorem truncParaboloid_nonneg (y : En n) : 0 ≤ truncParaboloid y := le_max_left _ _

theorem truncParaboloid_zero {y : En n} (h : 1 ≤ ‖y‖) : truncParaboloid y = 0 := by
  rw [truncParaboloid, max_eq_left]; nlinarith

private theorem truncParaboloid_pow_support (k : ℕ) (hk : k ≠ 0) :
    HasCompactSupport fun y : En n ↦ truncParaboloid y ^ k := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : En n) 1) ?_
  intro y hy
  rw [mem_closedBall_zero_iff]
  by_contra h
  exact hy (by simp only; rw [truncParaboloid_zero (not_le.mp h).le, zero_pow hk])

theorem integrable_truncParaboloid {k : ℕ} (hk : k ≠ 0) {g : En n → ℝ} (hg : Continuous g) :
    Integrable fun y : En n ↦ truncParaboloid y ^ k * g y :=
  ((truncParaboloid_continuous.pow k).mul hg).integrable_of_hasCompactSupport
    ((truncParaboloid_pow_support k hk).mul_right)

private theorem hasDerivAt_cube (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max 0 (1 - s)) ^ 3) (-3 * (max 0 (1 - s)) ^ 2) s := by
  rcases lt_trichotomy s 1 with h | h | h
  · have h1 : (fun s : ℝ ↦ (max 0 (1 - s)) ^ 3) =ᶠ[𝓝 s] fun s ↦ (1 - s) ^ 3 := by
      filter_upwards [gt_mem_nhds h] with t ht; rw [max_eq_right (by linarith)]
    rw [max_eq_right (by linarith)]
    refine HasDerivAt.congr_of_eventuallyEq ?_ h1
    have := ((hasDerivAt_id' s).const_sub 1).pow 3
    convert! this using 1; simp
  · subst h
    simp only [sub_self, max_self]
    norm_num
    rw [hasDerivAt_iff_isLittleO]
    have h2 : (fun x' : ℝ ↦ (max 0 (1 - x')) ^ 3 - (max 0 (1 - 1)) ^ 3 - (x' - 1) • (0 : ℝ)) =O[𝓝 1]
        fun x' : ℝ ↦ (x' - 1) ^ 3 := by
      refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x' ↦ ?_)
      simp only [sub_self, max_self, smul_eq_mul, mul_zero, sub_zero, one_mul, norm_pow,
        Real.norm_eq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 3
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le (abs_nonneg _) (by rw [abs_sub_comm]; exact le_abs_self _)
    refine h2.trans_isLittleO ?_
    have h3 : (fun x' : ℝ ↦ (x' - 1) ^ 3) = fun x' ↦ (x' - 1) ^ 2 * (x' - 1) := by
      funext x'; ring
    rw [h3]
    have h4 : (fun x' : ℝ ↦ (x' - 1) ^ 2) =o[𝓝 1] fun _ ↦ (1 : ℝ) := by
      rw [Asymptotics.isLittleO_one_iff]
      have : ContinuousAt (fun x' : ℝ ↦ (x' - 1) ^ 2) 1 := by fun_prop
      simpa using this.tendsto
    simpa using h4.mul_isBigO (Asymptotics.isBigO_refl (fun x' : ℝ ↦ x' - 1) (𝓝 1))
  · have h1 : (fun s : ℝ ↦ (max 0 (1 - s)) ^ 3) =ᶠ[𝓝 s] fun _ ↦ 0 := by
      filter_upwards [lt_mem_nhds h] with t ht; rw [max_eq_left (by linarith)]; norm_num
    rw [max_eq_left (by linarith)]
    norm_num
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq h1

private theorem hasFDerivAt_truncParaboloid_cube (y : En n) :
    HasFDerivAt (fun y : En n ↦ truncParaboloid y ^ 3)
      ((-3 * truncParaboloid y ^ 2) • ((2 : ℝ) • (innerSL ℝ y : En n →L[ℝ] ℝ))) y := by
  have h1 : HasFDerivAt (fun y : En n ↦ ‖y‖ ^ 2) ((2 : ℝ) • (innerSL ℝ y : En n →L[ℝ] ℝ)) y := by
    have := (hasStrictFDerivAt_norm_sq y).hasFDerivAt
    refine this.congr_fderiv ?_
    ext v; simp [two_mul]
  exact (hasDerivAt_cube (‖y‖ ^ 2)).comp_hasFDerivAt y h1

private theorem real_expand (y : En n) :
    y = ∑ j, (inner ℝ y (stdVec j) • stdVec j + inner ℝ y (I • stdVec j) • (I • stdVec j)) := by
  conv_lhs => rw [sum_stdVec y]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : inner ℝ y (stdVec j) = (y j).re := by
    rw [PiLp.inner_apply, Finset.sum_eq_single j]
    · simp [stdVec, Complex.inner]
    · intro i _ hi; simp [stdVec, hi]
    · simp
  have h2 : inner ℝ y (I • stdVec j) = (y j).im := by
    rw [PiLp.inner_apply, Finset.sum_eq_single j]
    · simp [stdVec, Complex.inner]
    · intro i _ hi; simp [stdVec, hi]
    · simp
  rw [h1, h2, ← smul_complex]

private theorem truncParaboloid_parts {G : En n → ℝ} (hG : ContDiff ℝ 2 G) (z u : En n) (t : ℝ) :
    ∫ y : En n, 6 * truncParaboloid y ^ 2 * inner ℝ y u * fderiv ℝ G (z + t • y) u =
      ∫ y : En n, truncParaboloid y ^ 3 * (t * secondDeriv G (z + t • y) u) := by
  have hd1 : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hline : ∀ y : En n, HasFDerivAt (fun y : En n ↦ z + t • y)
      (t • ContinuousLinearMap.id ℝ (En n)) y := fun y ↦
    ((hasFDerivAt_id y).const_smul t).const_add z
  let H : En n → ℝ := fun y ↦ fderiv ℝ G (z + t • y) u
  have hH : ∀ y, HasFDerivAt H (((fderiv ℝ (fderiv ℝ G) (z + t • y)).comp
      (t • ContinuousLinearMap.id ℝ (En n))).flip u) y := fun y ↦ by
    have h1 := ((hd1.differentiable (by norm_num)) (z + t • y)).hasFDerivAt.comp y (hline y)
    have h2 := h1.clm_apply (hasFDerivAt_const u y)
    refine h2.congr_fderiv ?_
    ext v; simp
  have hHd : ∀ y, fderiv ℝ H y u = t * secondDeriv G (z + t • y) u := fun y ↦ by
    rw [(hH y).fderiv]; simp [secondDeriv_eq]
  have cH : Continuous H := by
    have : Continuous fun y : En n ↦ fderiv ℝ G (z + t • y) := hd1.continuous.comp (by fun_prop)
    exact this.clm_apply continuous_const
  have cd2 : Continuous fun y : En n ↦ secondDeriv G (z + t • y) u := by
    have h1 : Continuous (fderiv ℝ (fderiv ℝ G)) := hd1.continuous_fderiv (by norm_num)
    have h2 : Continuous fun y : En n ↦ fderiv ℝ (fderiv ℝ G) (z + t • y) := h1.comp (by fun_prop)
    exact (h2.clm_apply continuous_const).clm_apply continuous_const
  have c3 : Continuous fun y : En n ↦ truncParaboloid y ^ 3 := truncParaboloid_continuous.pow 3
  have hf' : ∀ y : En n, fderiv ℝ (fun y : En n ↦ truncParaboloid y ^ 3) y u =
      -(6 * truncParaboloid y ^ 2 * inner ℝ y u) := fun y ↦ by
    rw [(hasFDerivAt_truncParaboloid_cube y).fderiv]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
  have i1 :
      Integrable fun y : En n ↦ fderiv ℝ (fun y : En n ↦ truncParaboloid y ^ 3) y u * H y := by
    refine (integrable_truncParaboloid (n := n) (k := 2) (by norm_num)
      (g := fun y ↦ -(6 * inner ℝ y u) * H y) (by fun_prop)).congr
      (Eventually.of_forall fun y ↦ ?_)
    simp only [hf']; ring
  have i2 : Integrable fun y : En n ↦ truncParaboloid y ^ 3 * fderiv ℝ H y u := by
    simp only [hHd]
    exact integrable_truncParaboloid (by norm_num) (continuous_const.mul cd2)
  have i3 : Integrable fun y : En n ↦ truncParaboloid y ^ 3 * H y :=
    integrable_truncParaboloid (by norm_num) cH
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun y : En n ↦ truncParaboloid y ^ 3) (g := H) (v := u) i1 i2 i3
    (fun y _ ↦ (hasFDerivAt_truncParaboloid_cube y).differentiableAt)
      (fun y _ ↦ (hH y).differentiableAt)
  simp only [hHd, hf'] at key
  rw [key, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [H]; ring

-- The integral over `ℂⁿ` of `6 * (max 0 (1 - ‖y‖ ^ 2)) ^ 2`, the total mass of the kernel in
-- `mean_value`.
def kernelMass (n : ℕ) : ℝ := ∫ y : En n, 6 * truncParaboloid y ^ 2

-- The integral over `ℂⁿ` of `(max 0 (1 - ‖y‖ ^ 2)) ^ 3`, the constant in the error term of
-- `mean_value`.
def kernelCube (n : ℕ) : ℝ := ∫ y : En n, truncParaboloid y ^ 3

theorem kernelCube_nonneg : 0 ≤ kernelCube n :=
    integral_nonneg fun y ↦ pow_nonneg (truncParaboloid_nonneg y) 3

theorem kernelMass_pos : 0 < kernelMass n := by
  have hc : Continuous fun y : En n ↦ 6 * truncParaboloid y ^ 2 :=
    continuous_const.mul (truncParaboloid_continuous.pow 2)
  refine hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    ((truncParaboloid_pow_support 2 (by norm_num)).mul_left) (fun y ↦ by positivity) (x := 0) ?_
  simp [truncParaboloid]

private theorem kmean_deriv {G : En n → ℝ} (hG : ContDiff ℝ 2 G) (z : En n) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∫ y : En n, 6 * truncParaboloid y ^ 2 * G (z + t • y))
      (∫ y : En n, 6 * truncParaboloid y ^ 2 * fderiv ℝ G (z + t • y) y) t := by
  have hd1 : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have cF : Continuous fun p : ℝ × En n ↦ fderiv ℝ G (z + p.1 • p.2) p.2 := by
    have : Continuous fun p : ℝ × En n ↦ fderiv ℝ G (z + p.1 • p.2) :=
      hd1.continuous.comp (by fun_prop)
    exact this.clm_apply continuous_snd
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := t - 1) (b := t + 1)).prod
    (isCompact_closedBall (0 : En n) 1)).exists_bound_of_continuousOn cF.continuousOn
  have hm : ∀ s : ℝ, Continuous fun y : En n ↦ 6 * truncParaboloid y ^ 2 * G (z + s • y) :=
    fun s ↦ by
    have h1 : Continuous fun y : En n ↦ G (z + s • y) := hG.continuous.comp (by fun_prop)
    exact (continuous_const.mul (truncParaboloid_continuous.pow 2)).mul h1
  have h6 : ∀ g : En n → ℝ, Continuous g →
      Integrable fun y : En n ↦ 6 * truncParaboloid y ^ 2 * g y :=
    fun g hg ↦ by
      refine (integrable_truncParaboloid (n := n) (k := 2) (by norm_num) (g := fun y ↦ 6 * g y)
        (by fun_prop)).congr (Eventually.of_forall fun y ↦ by ring)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun (t : ℝ) (y : En n) ↦ 6 * truncParaboloid y ^ 2 * G (z + t • y))
    (F' := fun (t : ℝ) (y : En n) ↦ 6 * truncParaboloid y ^ 2 * fderiv ℝ G (z + t • y) y)
    (bound := fun y ↦ 6 * truncParaboloid y ^ 2 * B) (s := Icc (t - 1) (t + 1))
    (Icc_mem_nhds (by linarith) (by linarith)) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun s ↦ (hm s).aestronglyMeasurable
  · exact h6 _ (hG.continuous.comp (by fun_prop))
  · have h1 : Continuous fun y : En n ↦ fderiv ℝ G (z + t • y) y := by
      have h2 : Continuous fun y : En n ↦ fderiv ℝ G (z + t • y) :=
        hd1.continuous.comp (by fun_prop)
      exact h2.clm_apply continuous_id
    exact ((continuous_const.mul (truncParaboloid_continuous.pow 2)).mul h1).aestronglyMeasurable
  · refine Eventually.of_forall fun y s hs ↦ ?_
    rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    by_cases hy : ‖y‖ ≤ 1
    · exact mul_le_mul_of_nonneg_left (hB (s, y) ⟨hs, by simpa using hy⟩) (by positivity)
    · rw [truncParaboloid_zero (not_le.mp hy).le]; simp
  · exact h6 _ continuous_const
  · refine Eventually.of_forall fun y s _ ↦ ?_
    have h1 : HasDerivAt (fun s : ℝ ↦ z + s • y) y s := by
      simpa using ((hasDerivAt_id s).smul_const y).const_add z
    have h2 := ((hG.differentiable (by norm_num)) (z + s • y)).hasFDerivAt.comp_hasDerivAt s h1
    exact h2.const_mul _

theorem mean_value {G : En n → ℝ} (hG : ContDiff ℝ 2 G) {z : En n} {s C : ℝ} (hs : 0 ≤ s)
    (hC : 0 ≤ C)
    (hL : ∀ y ∈ Metric.closedBall z s, ∀ u,
      -C * ‖u‖ ^ 2 ≤ secondDeriv G y u + secondDeriv G y (I • u)) :
    kernelMass n * G z ≤
      (∫ y : En n, 6 * truncParaboloid y ^ 2 * G (z + s • y)) + C * n * kernelCube n * s ^ 2 := by
  set φ : ℝ → ℝ := fun t ↦ ∫ y : En n, 6 * truncParaboloid y ^ 2 * G (z + t • y) with hφ
  have hd1 : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have h6 : ∀ g : En n → ℝ, Continuous g →
      Integrable fun y : En n ↦ 6 * truncParaboloid y ^ 2 * g y :=
    fun g hg ↦ by
      refine (integrable_truncParaboloid (n := n) (k := 2) (by norm_num) (g := fun y ↦ 6 * g y)
        (by fun_prop)).congr (Eventually.of_forall fun y ↦ by ring)
  have cfd : ∀ (t : ℝ) (u : En n), Continuous fun y : En n ↦ fderiv ℝ G (z + t • y) u :=
    fun t u ↦ by
      have h2 : Continuous fun y : En n ↦ fderiv ℝ G (z + t • y) :=
        hd1.continuous.comp (by fun_prop)
      exact h2.clm_apply continuous_const
  have cd2 : ∀ (t : ℝ) (u : En n), Continuous fun y : En n ↦ secondDeriv G (z + t • y) u :=
    fun t u ↦ by
    have h1 : Continuous (fderiv ℝ (fderiv ℝ G)) := hd1.continuous_fderiv (by norm_num)
    have h2 : Continuous fun y : En n ↦ fderiv ℝ (fderiv ℝ G) (z + t • y) := h1.comp (by fun_prop)
    exact (h2.clm_apply continuous_const).clm_apply continuous_const
  have hder : ∀ t ∈ Icc 0 s, -(2 * (C * n * kernelCube n) * t) ≤
      ∫ y : En n, 6 * truncParaboloid y ^ 2 * fderiv ℝ G (z + t • y) y := by
    intro t ht
    have e1 : ∫ y : En n, 6 * truncParaboloid y ^ 2 * fderiv ℝ G (z + t • y) y =
        ∑ j, ((∫ y : En n, 6 * truncParaboloid y ^ 2 * inner ℝ y (stdVec j) *
            fderiv ℝ G (z + t • y) (stdVec j)) +
          ∫ y : En n, 6 * truncParaboloid y ^ 2 * inner ℝ y (I • stdVec j) *
            fderiv ℝ G (z + t • y) (I • stdVec j)) := by
      have i1 : ∀ u : En n, Integrable fun y : En n ↦
          6 * truncParaboloid y ^ 2 * inner ℝ y u * fderiv ℝ G (z + t • y) u := fun u ↦
        (h6 (fun y ↦ inner ℝ y u * fderiv ℝ G (z + t • y) u)
          ((by fun_prop : Continuous fun y : En n ↦ inner ℝ y u).mul (cfd t u))).congr
          (Eventually.of_forall fun y ↦ by ring)
      have i2 : ∀ j : Fin n, Integrable fun y : En n ↦
          6 * truncParaboloid y ^ 2 * inner ℝ y (stdVec j) * fderiv ℝ G (z + t • y) (stdVec j) +
          6 * truncParaboloid y ^ 2 * inner ℝ y (I • stdVec j) * fderiv ℝ G (z + t • y)
            (I • stdVec j) :=
        fun j ↦ (i1 (stdVec j)).add (i1 (I • stdVec j))
      have e0 : ∀ y : En n, 6 * truncParaboloid y ^ 2 * fderiv ℝ G (z + t • y) y =
          ∑ j,
            (6 * truncParaboloid y ^ 2 * inner ℝ y (stdVec j) * fderiv ℝ G (z + t • y) (stdVec j) +
              6 * truncParaboloid y ^ 2 * inner ℝ y (I • stdVec j) *
                fderiv ℝ G (z + t • y) (I • stdVec j)) := by
        intro y
        generalize fderiv ℝ G (z + t • y) = L
        have h1 : L y = ∑ j, (inner ℝ y (stdVec j) * L (stdVec j) +
              inner ℝ y (I • stdVec j) * L (I • stdVec j)) := by
          conv_lhs => rw [real_expand y]
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have a := L.map_smul (inner ℝ y (stdVec j)) (stdVec j)
          have b := L.map_smul (inner ℝ y (I • stdVec j)) (I • stdVec j)
          rw [map_add, a, b]; rfl
        rw [h1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [integral_congr_ae (Eventually.of_forall e0), integral_finsetSum _ fun j _ ↦ i2 j]
      exact Finset.sum_congr rfl fun j _ ↦ integral_add (i1 _) (i1 _)
    have i3 : ∀ u : En n,
        Integrable fun y : En n ↦ truncParaboloid y ^ 3 * (t * secondDeriv G (z + t • y) u) :=
      fun u ↦ integrable_truncParaboloid (by norm_num) (continuous_const.mul (cd2 t u))
    have e2 : ∀ j : Fin n, -(C * t * kernelCube n) ≤
        (∫ y : En n, 6 * truncParaboloid y ^ 2 * inner ℝ y (stdVec j) *
            fderiv ℝ G (z + t • y) (stdVec j)) +
          ∫ y : En n, 6 * truncParaboloid y ^ 2 * inner ℝ y (I • stdVec j) *
            fderiv ℝ G (z + t • y) (I • stdVec j) := by
      intro j
      rw [truncParaboloid_parts hG, truncParaboloid_parts hG, ← integral_add (i3 _) (i3 _)]
      have e3 : -(C * t * kernelCube n) = ∫ y : En n, truncParaboloid y ^ 3 * (-(C * t)) := by
        rw [integral_mul_const, kernelCube]; ring
      rw [e3]
      refine integral_mono (integrable_truncParaboloid (by norm_num) continuous_const)
        ((i3 _).add (i3 _)) fun y ↦ ?_
      simp only
      rw [← mul_add]
      by_cases hy : ‖y‖ ≤ 1
      · refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (truncParaboloid_nonneg y) 3)
        have hmem : z + t • y ∈ Metric.closedBall z s := by
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg ht.1]
          calc t * ‖y‖ ≤ t * 1 := mul_le_mul_of_nonneg_left hy ht.1
            _ ≤ s := by linarith [ht.2]
        have := hL _ hmem (stdVec j)
        have hb : ‖(stdVec j : En n)‖ = 1 := by simp [stdVec]
        rw [hb] at this
        have := mul_le_mul_of_nonneg_left this ht.1
        linarith
      · rw [truncParaboloid_zero (not_le.mp hy).le]; simp
    rw [e1]
    calc -(2 * (C * n * kernelCube n) * t) ≤ ∑ j : Fin n, -(C * t * kernelCube n) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have : 0 ≤ C * n * kernelCube n * t :=
            mul_nonneg (mul_nonneg (by positivity) kernelCube_nonneg) ht.1
          linarith
      _ ≤ _ := Finset.sum_le_sum fun j _ ↦ e2 j
  have hmono : MonotoneOn (fun t ↦ φ t + C * n * kernelCube n * t ^ 2) (Icc 0 s) := by
    have hd : ∀ t, HasDerivAt (fun t ↦ φ t + C * n * kernelCube n * t ^ 2)
        ((∫ y : En n, 6 * truncParaboloid y ^ 2 * fderiv ℝ G (z + t • y) y) +
          C * n * kernelCube n * (2 * t)) t := fun t ↦ by
      refine (kmean_deriv hG z t).add ?_
      simpa using (hasDerivAt_pow 2 t).const_mul (C * n * kernelCube n)
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hd t).deriv]
    linarith [hder t ⟨ht.1.le, ht.2.le⟩]
  have h0 := hmono (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
  have e0 : φ 0 = kernelMass n * G z := by
    simp only [hφ, zero_smul, add_zero]
    rw [integral_mul_const, kernelMass]
  simp only [e0] at h0
  linarith

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
