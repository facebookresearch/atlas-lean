/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.CauchyGreen
public import MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal.MatrixEntries
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Splitting a matrix function near the identity

Cartan's lemma near the identity (`exists_splitting_near_one`): if `G E⁻¹ = 1 + g` with `g` small
near the overlap of two open sets, then `F₁ E = F₂ G` there, with `Fᵢ` holomorphic and invertible on
the `i`-th set. The two sets enter through a cutoff `χ`, equal to `0` near the first set minus the
second and to `1` near the second minus the first, and a compactly supported cutoff `κ` equal to `1`
on the overlap. With `Φ = 1 + χ κ g`, the matrix `X Φ` is holomorphic on the first set when
`∂X/∂z̄ = -X β` for `β = (∂χ/∂z̄) κ g Φ⁻¹`. That equation is solved by a Neumann series for the
Cauchy–Green transform.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal

open MeasureTheory Set Filter Complex
open scoped Topology
open MathlibExt.Analysis.Complex.HartogsWanted

/-! ### The equation `∂X/∂z̄ = -X β` near the identity -/

private theorem norm_kernel_le {t : ℂ} (ht : t ∉ Metric.closedBall (0 : ℂ) 1) :
    ‖cauchyGreenKernel t‖ ≤ Real.pi⁻¹ := by
  have h1 : 1 ≤ ‖t‖ := by
    rw [mem_closedBall_zero_iff, not_le] at ht
    exact ht.le
  rw [cauchyGreenKernel, norm_mul, norm_inv, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  exact mul_le_of_le_one_right (inv_nonneg.2 Real.pi_pos.le) (inv_le_one_of_one_le₀ h1)

/-- **Sup-norm bound.** For each radius `R` there is a constant `C` with `‖T g‖ ≤ C sup ‖g‖` for
every `g` vanishing off the closed disc of radius `R` about `0`. -/
private theorem exists_norm_cauchyGreenTransform_le (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : ℂ → ℂ) (M : ℝ), 0 ≤ M → (∀ w, ‖g w‖ ≤ M) →
      (∀ w, w ∉ Metric.closedBall (0 : ℂ) R → g w = 0) →
        ∀ z, ‖cauchyGreenTransform g z‖ ≤ C * M := by
  let k : ℂ → ℝ := (Metric.closedBall (0 : ℂ) 1).indicator fun t => ‖cauchyGreenKernel t‖
  have hk : Integrable k volume :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (locallyIntegrable_cauchyGreenKernel.integrableOn_isCompact
        (isCompact_closedBall (0 : ℂ) 1)).norm
  let v : ℝ := volume.real (Metric.closedBall (0 : ℂ) R)
  refine ⟨(∫ t, k t) + Real.pi⁻¹ * v, ?_, fun g M hM hg hgR z => ?_⟩
  · refine add_nonneg (integral_nonneg fun t => ?_)
      (mul_nonneg (inv_nonneg.2 Real.pi_pos.le) measureReal_nonneg)
    exact indicator_nonneg (fun _ _ => norm_nonneg _) t
  · let l : ℂ → ℝ := (Metric.closedBall z R).indicator fun _ => Real.pi⁻¹
    have hl : Integrable l volume :=
      (integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const (isCompact_closedBall z R).measure_lt_top.ne)
    have hlint : ∫ t, l t = Real.pi⁻¹ * v := by
      rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_comm]
      congr 1
      exact congrArg ENNReal.toReal (Measure.addHaar_closedBall_center volume z R)
    have hbound : ∀ t, ‖cauchyGreenKernel t * g (z - t)‖ ≤ (k t + l t) * M := by
      intro t
      rw [norm_mul, add_mul]
      have hl0 : 0 ≤ l t := indicator_nonneg (fun _ _ => inv_nonneg.2 Real.pi_pos.le) t
      have hk0 : 0 ≤ k t := indicator_nonneg (fun _ _ => norm_nonneg _) t
      by_cases ht : t ∈ Metric.closedBall (0 : ℂ) 1
      · have hkt : k t = ‖cauchyGreenKernel t‖ := indicator_of_mem ht _
        rw [hkt]
        exact (mul_le_mul_of_nonneg_left (hg _) (norm_nonneg _)).trans
          (le_add_of_nonneg_right (mul_nonneg hl0 hM))
      · by_cases htR : t ∈ Metric.closedBall z R
        · have hlt : l t = Real.pi⁻¹ := indicator_of_mem htR _
          rw [hlt]
          exact (mul_le_mul (norm_kernel_le ht) (hg _) (norm_nonneg _)
            (inv_nonneg.2 Real.pi_pos.le)).trans (le_add_of_nonneg_left (mul_nonneg hk0 hM))
        · have h0 : g (z - t) = 0 := by
            apply hgR
            rw [mem_closedBall_zero_iff, not_le]
            rw [Metric.mem_closedBall, dist_eq_norm, not_le] at htR
            rwa [← norm_neg, neg_sub]
          rw [h0, norm_zero, mul_zero]
          exact add_nonneg (mul_nonneg hk0 hM) (mul_nonneg hl0 hM)
    have hint : Integrable (fun t => (k t + l t) * M) volume := (hk.add hl).mul_const M
    calc ‖cauchyGreenTransform g z‖ = ‖∫ t, cauchyGreenKernel t * g (z - t)‖ := rfl
      _ ≤ ∫ t, (k t + l t) * M :=
          norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall hbound)
      _ = ((∫ t, k t) + Real.pi⁻¹ * v) * M := by
          rw [integral_mul_const, integral_add hk hl, hlint]

variable {r : ℕ}

/-- A bound for an entry of a product of matrices. -/
private theorem norm_mul_entry_le {P Q : Matrix (Fin r) (Fin r) ℂ} {p q : ℝ} {i j : Fin r}
    (hP : ∀ k, ‖P i k‖ ≤ p) (hQ : ∀ k, ‖Q k j‖ ≤ q) : ‖(P * Q) i j‖ ≤ r * (p * q) := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (p * q) fun k _ => ?_).trans
    (by simp))
  rw [norm_mul]
  exact mul_le_mul (hP k) (hQ k) (norm_nonneg _) ((norm_nonneg _).trans (hP k))

/-- The iterates of `Y ↦ -T (Y β)` at the identity matrix. -/
private def dbarIter (β : ℂ → Matrix (Fin r) (Fin r) ℂ) : ℕ → ℂ → Matrix (Fin r) (Fin r) ℂ
  | 0 => fun _ => 1
  | n + 1 => fun z => Matrix.of fun i j =>
      -cauchyGreenTransform (fun w => (dbarIter β n w * β w) i j) z

private theorem dbarIter_succ (β : ℂ → Matrix (Fin r) (Fin r) ℂ) (n : ℕ) (i j : Fin r) :
    (fun z => dbarIter β (n + 1) z i j) =
      fun z => -cauchyGreenTransform (fun w => (dbarIter β n w * β w) i j) z := rfl

section

variable {β : ℂ → Matrix (Fin r) (Fin r) ℂ} {R : ℝ}

private theorem hasCompactSupport_mul (hsupp : ∀ z, z ∉ Metric.closedBall (0 : ℂ) R → β z = 0)
    (Y : ℂ → Matrix (Fin r) (Fin r) ℂ) (i j : Fin r) :
    HasCompactSupport fun w => (Y w * β w) i j :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) R) fun z hz => by
    rw [hsupp z hz, mul_zero, Matrix.zero_apply]

private theorem contDiff_dbarIter (hβ : ∀ i j, ContDiff ℝ 1 fun z => β z i j)
    (hsupp : ∀ z, z ∉ Metric.closedBall (0 : ℂ) R → β z = 0) (n : ℕ) (i j : Fin r) :
    ContDiff ℝ 1 fun z => dbarIter β n z i j := by
  induction n generalizing i j with
  | zero => exact contDiff_const
  | succ n ih =>
    rw [dbarIter_succ]
    have hg : ContDiff ℝ 1 fun w => (dbarIter β n w * β w) i j := by
      simp only [Matrix.mul_apply]
      exact ContDiff.sum fun k _ => (ih i k).mul (hβ k j)
    exact (contDiff_cauchyGreenTransform (n := 1) (hasCompactSupport_mul hsupp _ i j) hg).neg

private theorem norm_dbarIter_le {C ε q : ℝ} (hε0 : 0 ≤ ε) (hq0 : 0 ≤ q)
    (hC : ∀ (g : ℂ → ℂ) (M : ℝ), 0 ≤ M → (∀ w, ‖g w‖ ≤ M) →
      (∀ w, w ∉ Metric.closedBall (0 : ℂ) R → g w = 0) → ∀ z, ‖cauchyGreenTransform g z‖ ≤ C * M)
    (hsupp : ∀ z, z ∉ Metric.closedBall (0 : ℂ) R → β z = 0)
    (hβε : ∀ z i j, ‖β z i j‖ ≤ ε) (hq : C * (r * ε) ≤ q) (n : ℕ) (z : ℂ) (i j : Fin r) :
    ‖dbarIter β n z i j‖ ≤ q ^ n := by
  induction n generalizing z i j with
  | zero =>
    change ‖(1 : Matrix (Fin r) (Fin r) ℂ) i j‖ ≤ q ^ 0
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ n ih =>
    have hg : ∀ w, ‖(dbarIter β n w * β w) i j‖ ≤ r * (q ^ n * ε) := fun w =>
      norm_mul_entry_le (ih w i) fun k => hβε w k j
    have h1 := hC (fun w => (dbarIter β n w * β w) i j) (r * (q ^ n * ε))
      (by positivity) hg (fun w hw => by rw [hsupp w hw, mul_zero, Matrix.zero_apply]) z
    calc ‖dbarIter β (n + 1) z i j‖ = ‖cauchyGreenTransform
          (fun w => (dbarIter β n w * β w) i j) z‖ := norm_neg _
      _ ≤ C * (r * (q ^ n * ε)) := h1
      _ = q ^ n * (C * (r * ε)) := by ring
      _ ≤ q ^ n * q := mul_le_mul_of_nonneg_left hq (pow_nonneg hq0 n)
      _ = q ^ (n + 1) := (pow_succ q n).symm

private theorem norm_fderiv_dbarIter_le {C ε D : ℝ} (hε0 : 0 ≤ ε) (hC0 : 0 ≤ C) (hD0 : 0 ≤ D)
    (hC : ∀ (g : ℂ → ℂ) (M : ℝ), 0 ≤ M → (∀ w, ‖g w‖ ≤ M) →
      (∀ w, w ∉ Metric.closedBall (0 : ℂ) R → g w = 0) → ∀ z, ‖cauchyGreenTransform g z‖ ≤ C * M)
    (hβ : ∀ i j, ContDiff ℝ 1 fun z => β z i j)
    (hsupp : ∀ z, z ∉ Metric.closedBall (0 : ℂ) R → β z = 0)
    (hβε : ∀ z i j, ‖β z i j‖ ≤ ε) (hq : C * (r * ε) ≤ 1 / 4)
    (hD : ∀ z i j, ‖fderiv ℝ (fun w => β w i j) z‖ ≤ D) (n : ℕ) (z : ℂ) (i j : Fin r) :
    ‖fderiv ℝ (fun w => dbarIter β n w i j) z‖ ≤ 4 * (C * (r * D)) * (1 / 2) ^ n := by
  have hA : 0 ≤ C * (r * D) := by positivity
  induction n generalizing z i j with
  | zero =>
    change ‖fderiv ℝ (fun _ : ℂ => (1 : Matrix (Fin r) (Fin r) ℂ) i j) z‖ ≤ _
    rw [fderiv_fun_const, Pi.zero_apply, norm_zero]
    positivity
  | succ n ih =>
    set g : ℂ → ℂ := fun w => (dbarIter β n w * β w) i j with hgdef
    have hYd : ∀ k w, DifferentiableAt ℝ (fun w => dbarIter β n w i k) w := fun k w =>
      ((contDiff_dbarIter hβ hsupp n i k).differentiable (by norm_num)) w
    have hβd : ∀ k w, DifferentiableAt ℝ (fun w => β w k j) w := fun k w =>
      ((hβ k j).differentiable (by norm_num)) w
    have hgC : ContDiff ℝ 1 g := by
      simp only [hgdef, Matrix.mul_apply]
      exact ContDiff.sum fun k _ => (contDiff_dbarIter hβ hsupp n i k).mul (hβ k j)
    have hgs : HasCompactSupport g := hasCompactSupport_mul hsupp _ i j
    have hgf : ∀ w, HasFDerivAt g (∑ k, (dbarIter β n w i k • fderiv ℝ (fun w => β w k j) w +
        β w k j • fderiv ℝ (fun w => dbarIter β n w i k) w)) w := by
      intro w
      have h := HasFDerivAt.fun_sum (u := Finset.univ) (x := w)
        (fun k (_ : k ∈ Finset.univ) => (hYd k w).hasFDerivAt.mul (hβd k w).hasFDerivAt)
      simpa only [hgdef, Matrix.mul_apply, Pi.mul_apply] using h
    set M : ℝ := r * ((1 / 4) ^ n * D + ε * (4 * (C * (r * D)) * (1 / 2) ^ n)) with hM
    have hM0 : 0 ≤ M := by positivity
    have hgM : ∀ w, ‖fderiv ℝ g w‖ ≤ M := by
      intro w
      rw [(hgf w).fderiv]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
        ((1 / 4) ^ n * D + ε * (4 * (C * (r * D)) * (1 / 2) ^ n)) fun k _ => ?_).trans
          (le_of_eq (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])))
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul]
        exact mul_le_mul (norm_dbarIter_le hε0 (by norm_num) hC hsupp hβε hq n w i k) (hD w k j)
          (norm_nonneg _) (by positivity)
      · rw [norm_smul]
        exact mul_le_mul (hβε w k j) (ih w i k) (norm_nonneg _) hε0
    have hg0 : ∀ w, w ∉ Metric.closedBall (0 : ℂ) R → fderiv ℝ g w = 0 := by
      intro w hw
      have hev : g =ᶠ[nhds w] fun _ => 0 := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hw] with y hy
        simp only [hgdef]
        rw [hsupp y hy, mul_zero, Matrix.zero_apply]
      rw [hev.fderiv_eq, fderiv_fun_const, Pi.zero_apply]
    rw [dbarIter_succ, fderiv_fun_neg, norm_neg]
    refine (ContinuousLinearMap.opNorm_le_bound _ (M := C * M) (by positivity) fun v => ?_).trans ?_
    · rw [fderiv_cauchyGreenTransform_apply hgs hgC z v, mul_assoc]
      refine hC _ (M * ‖v‖) (by positivity) (fun w => ?_) (fun w hw => by rw [hg0 w hw]; rfl) z
      exact ((fderiv ℝ g w).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hgM w) (norm_nonneg v))
    · have h1 : C * M = (C * (r * D)) * (1 / 4) ^ n +
          (C * (r * ε)) * (4 * (C * (r * D)) * (1 / 2) ^ n) := by rw [hM]; ring
      have h2 : ((1 : ℝ) / 4) ^ n ≤ (1 / 2) ^ n :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) n
      have h3 : (C * (r * ε)) * (4 * (C * (r * D)) * (1 / 2) ^ n) ≤
          1 / 4 * (4 * (C * (r * D)) * (1 / 2) ^ n) :=
        mul_le_mul_of_nonneg_right hq (by positivity)
      have h4 : (C * (r * D)) * (1 / 4) ^ n ≤ (C * (r * D)) * (1 / 2) ^ n :=
        mul_le_mul_of_nonneg_left h2 hA
      rw [h1, pow_succ]
      nlinarith

end

/-- **The matrix `∂̄`-equation near the identity.** For `R` and `η > 0` there is `ε > 0` such that,
for every `C¹` matrix function `β` vanishing off the closed disc of radius `R` with entries of norm
at most `ε`, the equation `∂X/∂z̄ = -X β` has a real differentiable solution on `ℂ` whose entries
are within `η` of those of the identity. -/
private theorem exists_dbar_near_one (r : ℕ) (R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ β : ℂ → Matrix (Fin r) (Fin r) ℂ, (∀ i j, ContDiff ℝ 1 fun z => β z i j) →
      (∀ z, z ∉ Metric.closedBall (0 : ℂ) R → β z = 0) → (∀ z i j, ‖β z i j‖ ≤ ε) →
        ∃ X : ℂ → Matrix (Fin r) (Fin r) ℂ,
          (∀ i j, Differentiable ℝ fun z => X z i j) ∧
          (∀ z i j, barDeriv (fun w => X w i j) z = -(X z * β z) i j) ∧
          ∀ z i j, ‖X z i j - (1 : Matrix (Fin r) (Fin r) ℂ) i j‖ ≤ η := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_cauchyGreenTransform_le R
  let q : ℝ := min (1 / 4) (η / 2)
  have hq0 : 0 < q := lt_min (by norm_num) (by positivity)
  have hq4 : q ≤ 1 / 4 := min_le_left _ _
  have hqη : q ≤ η / 2 := min_le_right _ _
  let ε : ℝ := q / (C * r + 1)
  have hden : 0 < C * r + 1 := by positivity
  have hε : 0 < ε := div_pos hq0 hden
  have hCq : C * (r * ε) ≤ q := by
    have h : C * (r * ε) = q * ((C * r) / (C * r + 1)) := by
      simp only [ε]
      field_simp
    rw [h]
    exact mul_le_of_le_one_right hq0.le ((div_le_one hden).2 (by linarith))
  refine ⟨ε, hε, fun β hβ hsupp hβε => ?_⟩
  obtain ⟨D, hD0, hD⟩ : ∃ D : ℝ, 0 ≤ D ∧ ∀ z i j, ‖fderiv ℝ (fun w => β w i j) z‖ ≤ D := by
    have h : ∀ i j, ∃ D : ℝ, ∀ z, ‖fderiv ℝ (fun w => β w i j) z‖ ≤ D := fun i j => by
      have hs : HasCompactSupport fun w => β w i j :=
        HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) R) fun z hz => by
          rw [hsupp z hz, Matrix.zero_apply]
      exact (hs.fderiv ℝ).exists_bound_of_continuous ((hβ i j).continuous_fderiv (by norm_num))
    choose D hD using h
    refine ⟨∑ i, ∑ j, |D i j|, by positivity, fun z i j =>
      (hD i j z).trans ((le_abs_self _).trans ?_)⟩
    exact (Finset.single_le_sum (f := fun j => |D i j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, |D i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have hY : ∀ n z i j, ‖dbarIter β n z i j‖ ≤ q ^ n := fun n z i j =>
    norm_dbarIter_le hε.le hq0.le hC hsupp hβε hCq n z i j
  have hY' : ∀ n z i j, ‖fderiv ℝ (fun w => dbarIter β n w i j) z‖ ≤
      4 * (C * (r * D)) * (1 / 2) ^ n := fun n z i j =>
    norm_fderiv_dbarIter_le hε.le hC0 hD0 hC hβ hsupp hβε (hCq.trans hq4) hD n z i j
  have hgeo : Summable fun n : ℕ => q ^ n :=
    summable_geometric_of_lt_one hq0.le (by linarith)
  have hsum : ∀ z i j, Summable fun n => dbarIter β n z i j := fun z i j =>
    Summable.of_norm_bounded hgeo fun n => hY n z i j
  have hu : Summable fun n : ℕ => 4 * (C * (r * D)) * (1 / 2 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hder : ∀ i j z, HasFDerivAt (fun w => ∑' n, dbarIter β n w i j)
      (∑' n, fderiv ℝ (fun w => dbarIter β n w i j) z) z := fun i j z =>
    hasFDerivAt_tsum (x₀ := 0) hu (fun n w =>
      ((contDiff_dbarIter hβ hsupp n i j).differentiable (by norm_num) w).hasFDerivAt)
      (fun n w => hY' n w i j) (hsum 0 i j) z
  refine ⟨fun z => Matrix.of fun i j => ∑' n, dbarIter β n z i j,
    fun i j z => (hder i j z).differentiableAt, fun z i j => ?_, fun z i j => ?_⟩
  · have hS : HasSum (fun n => fderiv ℝ (fun w => dbarIter β n w i j) z)
        (∑' n, fderiv ℝ (fun w => dbarIter β n w i j) z) :=
      (Summable.of_norm_bounded hu fun n => hY' n z i j).hasSum
    have hev : ∀ v : ℂ, HasSum (fun n => fderiv ℝ (fun w => dbarIter β n w i j) z v)
        ((∑' n, fderiv ℝ (fun w => dbarIter β n w i j) z) v) := fun v =>
      (ContinuousLinearMap.apply ℝ ℂ v).hasSum hS
    have h1 : HasSum (fun n => barDeriv (fun w => dbarIter β n w i j) z)
        (barDeriv (fun w => ∑' n, dbarIter β n w i j) z) := by
      unfold barDeriv
      rw [(hder i j z).fderiv]
      exact ((hev 1).add ((hev I).mul_left I)).mul_left _
    have h0 : barDeriv (fun w => dbarIter β 0 w i j) z = 0 := by
      change barDeriv (fun _ => (1 : Matrix (Fin r) (Fin r) ℂ) i j) z = 0
      unfold barDeriv
      rw [fderiv_fun_const]
      simp
    have h2 : HasSum (fun n => barDeriv (fun w => dbarIter β (n + 1) w i j) z)
        (barDeriv (fun w => ∑' n, dbarIter β n w i j) z) := by
      have h := (hasSum_nat_add_iff' 1).2 h1
      rwa [Finset.sum_range_one, h0, sub_zero] at h
    have h3 : ∀ n, barDeriv (fun w => dbarIter β (n + 1) w i j) z =
        -(dbarIter β n z * β z) i j := by
      intro n
      have hgC : ContDiff ℝ 1 fun w => (dbarIter β n w * β w) i j := by
        simp only [Matrix.mul_apply]
        exact ContDiff.sum fun k _ => (contDiff_dbarIter hβ hsupp n i k).mul (hβ k j)
      have h := barDeriv_cauchyGreenTransform (hasCompactSupport_mul hsupp (dbarIter β n) i j) hgC z
      rw [dbarIter_succ, ← h]
      unfold barDeriv
      rw [fderiv_fun_neg]
      simp only [neg_apply]
      ring
    have h4 : HasSum (fun n => -(dbarIter β n z * β z) i j)
        (-((Matrix.of fun i j => ∑' n, dbarIter β n z i j) * β z) i j) := by
      simp only [Matrix.mul_apply, Matrix.of_apply]
      exact (hasSum_sum fun k _ => (hsum z i k).hasSum.mul_right (β z k j)).neg
    simp only [h3] at h2
    exact h2.unique h4
  · change ‖(∑' n, dbarIter β n z i j) - (1 : Matrix (Fin r) (Fin r) ℂ) i j‖ ≤ η
    have h1 : ∑' n, dbarIter β n z i j =
        (1 : Matrix (Fin r) (Fin r) ℂ) i j + ∑' n, dbarIter β (n + 1) z i j :=
      (hsum z i j).tsum_eq_zero_add
    rw [h1, add_sub_cancel_left]
    have h2 : HasSum (fun n : ℕ => q ^ (n + 1)) (q * (1 - q)⁻¹) := by
      simpa only [pow_succ'] using (hasSum_geometric_of_lt_one hq0.le (by linarith)).mul_left q
    refine (tsum_of_norm_bounded h2 fun n => hY (n + 1) z i j).trans ?_
    have h3 : (1 - q)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    nlinarith

/-! ### Splitting -/

private theorem contDiffAt_det {A : ℂ → Matrix (Fin r) (Fin r) ℂ} {z : ℂ}
    (hA : ∀ i j, ContDiffAt ℝ 1 (fun w => A w i j) z) : ContDiffAt ℝ 1 (fun w => (A w).det) z := by
  simpa only [Matrix.det_apply'] using ContDiffAt.sum fun σ _ =>
    contDiffAt_const.mul (contDiffAt_prod fun i _ => hA (σ i) i)

private theorem contDiffAt_inv {A : ℂ → Matrix (Fin r) (Fin r) ℂ} {z : ℂ}
    (hA : ∀ i j, ContDiffAt ℝ 1 (fun w => A w i j) z) (hdet : (A z).det ≠ 0) (i j : Fin r) :
    ContDiffAt ℝ 1 (fun w => (A w)⁻¹ i j) z := by
  have h : (fun w => (A w)⁻¹ i j) = fun w => ((A w).det)⁻¹ * (A w).adjugate i j := by
    funext w
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  rw [h]
  refine ((contDiffAt_det hA).inv hdet).mul ?_
  simp only [Matrix.adjugate_apply]
  refine contDiffAt_det fun k l => ?_
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact contDiffAt_const
  · exact hA k l

/-- A matrix with entries close to those of the identity is invertible. -/
private theorem det_ne_zero_of_near_one {A : Matrix (Fin r) (Fin r) ℂ} {η : ℝ}
    (hη : η * (r + 1) < 1) (hη0 : 0 ≤ η)
    (hA : ∀ i j, ‖A i j - (1 : Matrix (Fin r) (Fin r) ℂ) i j‖ ≤ η) : A.det ≠ 0 := by
  refine det_ne_zero_of_sum_row_lt_diag fun k => ?_
  have h1 : ∑ j ∈ Finset.univ.erase k, ‖A k j‖ ≤ r * η := by
    refine (Finset.sum_le_card_nsmul _ _ η fun j hj => ?_).trans ?_
    · have h := hA k j
      rwa [Matrix.one_apply_ne (Finset.ne_of_mem_erase hj).symm, sub_zero] at h
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hη0
      exact_mod_cast (Finset.card_le_univ _).trans (by simp)
  have h2 : 1 - η ≤ ‖A k k‖ := by
    have h := hA k k
    rw [Matrix.one_apply_eq] at h
    have h3 : ‖(1 : ℂ)‖ ≤ ‖A k k‖ + ‖A k k - 1‖ := by
      have := norm_sub_le (A k k) (A k k - 1)
      rwa [sub_sub_cancel] at this
    rw [norm_one] at h3
    linarith
  nlinarith

private theorem barDeriv_mul_entry {X Y : ℂ → Matrix (Fin r) (Fin r) ℂ} {z : ℂ}
    (hX : ∀ i j, DifferentiableAt ℝ (fun w => X w i j) z)
    (hY : ∀ i j, DifferentiableAt ℝ (fun w => Y w i j) z) (i j : Fin r) :
    barDeriv (fun w => (X w * Y w) i j) z =
      ∑ k, (barDeriv (fun w => X w i k) z * Y z k j + X z i k * barDeriv (fun w => Y w k j) z) := by
  have h : HasFDerivAt (fun w => (X w * Y w) i j)
      (∑ k, (X z i k • fderiv ℝ (fun w => Y w k j) z + Y z k j • fderiv ℝ (fun w => X w i k) z))
      z := by
    have h' := HasFDerivAt.fun_sum (u := Finset.univ) (x := z)
      (fun k (_ : k ∈ Finset.univ) => (hX i k).hasFDerivAt.mul (hY k j).hasFDerivAt)
    simpa only [Matrix.mul_apply, Pi.mul_apply] using h'
  unfold barDeriv
  rw [h.fderiv]
  simp only [sum_apply, add_apply, smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem barDeriv_const_add_mul {f g : ℂ → ℂ} {z : ℂ} (c : ℂ) (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    barDeriv (fun w => c + f w * g w) z = barDeriv f z * g z + f z * barDeriv g z := by
  have h : HasFDerivAt (fun w => c + f w * g w) (f z • fderiv ℝ g z + g z • fderiv ℝ f z) z :=
    (hf.hasFDerivAt.mul hg.hasFDerivAt).const_add c
  unfold barDeriv
  rw [h.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- Entries of the inverse of a matrix near the identity are at most `2` in norm. -/
private theorem norm_inv_entry_le {H : Matrix (Fin r) (Fin r) ℂ} {δ : ℝ} (hδ : r * δ ≤ 1 / 2)
    (hH : ∀ i j, ‖H i j‖ ≤ δ) (hdet : (1 + H).det ≠ 0) (i j : Fin r) : ‖(1 + H)⁻¹ i j‖ ≤ 2 := by
  have hne : Nonempty (Fin r) := ⟨i⟩
  set Ψ := (1 + H)⁻¹ with hΨ
  obtain ⟨k₀, hk₀⟩ := Finite.exists_max fun k => ‖Ψ k j‖
  refine (hk₀ i).trans ?_
  have hmul : (1 + H) * Ψ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet)
  have h1 : Ψ k₀ j = (1 : Matrix (Fin r) (Fin r) ℂ) k₀ j - (H * Ψ) k₀ j := by
    rw [← hmul, add_mul, one_mul, Matrix.add_apply, add_sub_cancel_right]
  have h2 : ‖(1 : Matrix (Fin r) (Fin r) ℂ) k₀ j‖ ≤ 1 := by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  have h3 : ‖(H * Ψ) k₀ j‖ ≤ r * (δ * ‖Ψ k₀ j‖) := norm_mul_entry_le (hH k₀) hk₀
  have h4 : ‖Ψ k₀ j‖ ≤ 1 + r * (δ * ‖Ψ k₀ j‖) :=
    calc ‖Ψ k₀ j‖ = ‖(1 : Matrix (Fin r) (Fin r) ℂ) k₀ j - (H * Ψ) k₀ j‖ := by rw [← h1]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h2 h3)
  have h5 : r * (δ * ‖Ψ k₀ j‖) ≤ 1 / 2 * ‖Ψ k₀ j‖ := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hδ (norm_nonneg _)
  linarith

/-- The splitting for `1 + g`, with the smallness and smoothness of the cut-off `κ g`. -/
private theorem exists_splitting_of_small (r : ℕ) {U₁ U₂ : Set ℂ} (hU₁ : IsOpen U₁)
    (hU₂ : IsOpen U₂) {χ κ : ℂ → ℂ} (hχ : ContDiff ℝ 2 χ) {R M : ℝ}
    (hκs : ∀ z, z ∉ Metric.closedBall (0 : ℂ) R → κ z = 0) (hχM : ∀ z, ‖χ z‖ ≤ M)
    (hdχM : ∀ z, ‖barDeriv χ z‖ ≤ M) (hκ1 : ∀ z ∈ U₁ ∩ U₂, κ z = 1)
    (h1 : ∀ z ∈ U₁, z ∈ U₂ ∨ χ =ᶠ[𝓝 z] fun _ => 0)
    (h2 : ∀ z ∈ U₂, z ∈ U₁ ∨ χ =ᶠ[𝓝 z] fun _ => 1) :
    ∃ ε > 0, ∀ g : ℂ → Matrix (Fin r) (Fin r) ℂ,
      (∀ i j, ContDiff ℝ 1 fun z => κ z * g z i j) →
      (∀ i j, DifferentiableOn ℂ (fun z => g z i j) (U₁ ∩ U₂)) →
      (∀ z i j, ‖κ z * g z i j‖ ≤ ε) →
        ∃ F₁ F₂ : ℂ → Matrix (Fin r) (Fin r) ℂ,
          (∀ i j, DifferentiableOn ℂ (fun z => F₁ z i j) U₁) ∧
          (∀ i j, DifferentiableOn ℂ (fun z => F₂ z i j) U₂) ∧
          (∀ z ∈ U₁, (F₁ z).det ≠ 0) ∧ (∀ z ∈ U₂, (F₂ z).det ≠ 0) ∧
          (∀ z ∈ U₁ ∩ U₂, F₁ z = F₂ z * (1 + g z)) ∧
          ∃ C : ℝ, ∀ z i j, ‖F₂ z i j‖ ≤ C ∧ ‖(F₂ z)⁻¹ i j‖ ≤ C := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hχM 0)
  let η : ℝ := 1 / (2 * (r + 2))
  have hη : 0 < η := by positivity
  have hηr : η * (r + 1) < 1 := by
    simp only [η]
    rw [one_div, inv_mul_lt_one₀ (by positivity)]
    linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hrη : r * η ≤ 1 / 2 := by
    simp only [η]
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  obtain ⟨ε₀, hε₀, hsolve⟩ := exists_dbar_near_one r R hη
  let ε : ℝ := min (η / (M + 1)) (ε₀ / (2 * M * r + 1))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hMε : M * ε ≤ η := by
    have h : ε ≤ η / (M + 1) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have hεη : ε ≤ η := (min_le_left _ _).trans (div_le_self hη.le (by linarith))
  have hε₀' : M * (r * (ε * 2)) ≤ ε₀ := by
    have h : ε ≤ ε₀ / (2 * M * r + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  refine ⟨ε, hε, fun g hgC hgd hgε => ?_⟩
  let h : ℂ → Matrix (Fin r) (Fin r) ℂ := fun z => κ z • g z
  have hhg : ∀ z ∈ U₁ ∩ U₂, h z = g z := fun z hz => by simp only [h, hκ1 z hz, one_smul]
  let Φ : ℂ → Matrix (Fin r) (Fin r) ℂ := fun z => 1 + χ z • h z
  have hχh : ∀ z i j, ‖(χ z • h z) i j‖ ≤ M * ε := fun z i j => by
    change ‖χ z * (κ z * g z i j)‖ ≤ M * ε
    rw [norm_mul]
    exact mul_le_mul (hχM z) (hgε z i j) (norm_nonneg _) hM0
  have hΦdet : ∀ z, (Φ z).det ≠ 0 := fun z =>
    det_ne_zero_of_near_one hηr hη.le fun i j => by
      change ‖(1 + χ z • h z) i j - _‖ ≤ η
      rw [Matrix.add_apply, add_sub_cancel_left]
      exact (hχh z i j).trans hMε
  have hhdet : ∀ z, (1 + h z).det ≠ 0 := fun z =>
    det_ne_zero_of_near_one hηr hη.le fun i j => by
      rw [Matrix.add_apply, add_sub_cancel_left]
      exact (hgε z i j).trans hεη
  have hΦC : ∀ i j, ContDiff ℝ 1 fun z => Φ z i j := fun i j =>
    contDiff_const.add ((hχ.of_le (by norm_num)).mul (hgC i j))
  let β : ℂ → Matrix (Fin r) (Fin r) ℂ := fun z => barDeriv χ z • (h z * (Φ z)⁻¹)
  have hdχ : ContDiff ℝ 1 (barDeriv χ) := by
    have hf : ContDiff ℝ 1 (fderiv ℝ χ) := hχ.fderiv_right (by norm_num)
    exact contDiff_const.mul ((hf.clm_apply contDiff_const).add
      (contDiff_const.mul (hf.clm_apply contDiff_const)))
  have hβC : ∀ i j, ContDiff ℝ 1 fun z => β z i j := fun i j => by
    change ContDiff ℝ 1 fun z => barDeriv χ z * (h z * (Φ z)⁻¹) i j
    simp only [Matrix.mul_apply]
    exact hdχ.mul (ContDiff.sum fun k _ => (hgC i k).mul (contDiff_iff_contDiffAt.2 fun z =>
      contDiffAt_inv (fun i j => (hΦC i j).contDiffAt) (hΦdet z) k j))
  have hβs : ∀ z, z ∉ Metric.closedBall (0 : ℂ) R → β z = 0 := fun z hz => by
    simp only [β, h, hκs z hz, zero_smul, zero_mul, smul_zero]
  have hβε : ∀ z i j, ‖β z i j‖ ≤ ε₀ := fun z i j => by
    change ‖barDeriv χ z * (h z * (Φ z)⁻¹) i j‖ ≤ ε₀
    rw [norm_mul]
    exact (mul_le_mul (hdχM z) (norm_mul_entry_le (hgε z i) fun k => norm_inv_entry_le (δ := M * ε)
      ((mul_le_mul_of_nonneg_left hMε (Nat.cast_nonneg r)).trans hrη) (hχh z) (hΦdet z) k j)
        (norm_nonneg _) hM0).trans hε₀'
  obtain ⟨X, hXd, hXb, hX1⟩ := hsolve β hβC hβs hβε
  have hXdet : ∀ z, (X z).det ≠ 0 := fun z => det_ne_zero_of_near_one hηr hη.le (hX1 z)
  have hχd : ∀ z, DifferentiableAt ℝ χ z := hχ.differentiable (by norm_num)
  have hhd : ∀ z ∈ U₁ ∩ U₂, ∀ k l, DifferentiableAt ℂ (fun w => h w k l) z := fun z hz k l => by
    have hev : (fun w => h w k l) =ᶠ[𝓝 z] fun w => g w k l := by
      filter_upwards [(hU₁.inter hU₂).mem_nhds hz] with w hw
      rw [hhg w hw]
    exact ((hgd k l).differentiableAt ((hU₁.inter hU₂).mem_nhds hz)).congr_of_eventuallyEq hev
  have hβΦ : ∀ z, β z * Φ z = barDeriv χ z • h z := fun z => by
    simp only [β]
    rw [Matrix.smul_mul, Matrix.nonsing_inv_mul_cancel_right _ _
      (isUnit_iff_ne_zero.2 (hΦdet z))]
  have hF₁ : ∀ z ∈ U₁, ∀ i j, DifferentiableAt ℂ (fun w => (X w * Φ w) i j) z := by
    intro z hz i j
    have hzero : ∀ k l, χ z * barDeriv (fun w => h w k l) z = 0 := fun k l => by
      rcases h1 z hz with hz2 | hχ0
      · rw [barDeriv_eq_zero_of_differentiableAt (hhd z ⟨hz, hz2⟩ k l), mul_zero]
      · rw [show χ z = 0 from hχ0.eq_of_nhds, zero_mul]
    have hΦb : ∀ k l, barDeriv (fun w => Φ w k l) z = (barDeriv χ z • h z) k l := fun k l => by
      have hb := barDeriv_const_add_mul ((1 : Matrix (Fin r) (Fin r) ℂ) k l) (hχd z)
        (((hgC k l).differentiable (by norm_num)) z)
      have hb' : barDeriv (fun w => Φ w k l) z = barDeriv χ z * h z k l +
          χ z * barDeriv (fun w => h w k l) z := hb
      rw [hb', hzero k l, add_zero]
      rfl
    have hreal : DifferentiableAt ℝ (fun w => (X w * Φ w) i j) z := by
      simp only [Matrix.mul_apply]
      exact DifferentiableAt.fun_sum fun k _ =>
        (hXd i k z).mul (((hΦC k j).differentiable (by norm_num)) z)
    refine differentiableAt_of_barDeriv_eq_zero hreal ?_
    rw [barDeriv_mul_entry (fun i j => hXd i j z)
      (fun i j => ((hΦC i j).differentiable (by norm_num)) z)]
    have hmat : (-(X z * β z)) * Φ z + X z * (barDeriv χ z • h z) = 0 := by
      rw [neg_mul, mul_assoc, hβΦ, neg_add_cancel]
    have hent := congrFun (congrFun hmat i) j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib] at hent
    rw [Matrix.zero_apply] at hent
    rw [← hent]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hXb z i k, hΦb k j, Matrix.neg_apply]
  refine ⟨fun z => X z * Φ z, fun z => X z * Φ z * (1 + h z)⁻¹,
    fun i j z hz => (hF₁ z hz i j).differentiableWithinAt, fun i j z hz => ?_, fun z _ => ?_,
    fun z _ => ?_, fun z hz => ?_, ?_⟩
  · refine DifferentiableAt.differentiableWithinAt ?_
    rcases h2 z hz with hz1 | hχ1
    · have hinv := differentiableAt_inv (A := fun w => 1 + h w)
        (fun k l => (hhd z ⟨hz1, hz⟩ k l).const_add _) (hhdet z)
      have e : (fun w => (X w * Φ w * (1 + h w)⁻¹) i j) =
          fun w => ∑ k, (X w * Φ w) i k * (1 + h w)⁻¹ k j := by
        funext w
        exact Matrix.mul_apply
      change DifferentiableAt ℂ (fun w => (X w * Φ w * (1 + h w)⁻¹) i j) z
      rw [e]
      exact DifferentiableAt.fun_sum fun k _ => (hF₁ z hz1 i k).mul (hinv k j)
    · have hev : (fun w => (X w * Φ w * (1 + h w)⁻¹) i j) =ᶠ[𝓝 z] fun w => X w i j := by
        filter_upwards [hχ1] with w hw
        have hΦw : Φ w = 1 + h w := by simp only [Φ, hw, one_smul]
        rw [hΦw, Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.2 (hhdet w))]
      have hdχ0 : barDeriv χ z = 0 := by
        unfold barDeriv
        rw [hχ1.fderiv_eq, fderiv_fun_const]
        simp
      have hX : DifferentiableAt ℂ (fun w => X w i j) z := by
        refine differentiableAt_of_barDeriv_eq_zero (hXd i j z) ?_
        have hβ0 : β z = 0 := by simp only [β, hdχ0, zero_smul]
        rw [hXb z i j, hβ0, mul_zero, Matrix.zero_apply, neg_zero]
      exact hX.congr_of_eventuallyEq hev
  · change (X z * Φ z).det ≠ 0
    rw [Matrix.det_mul]
    exact mul_ne_zero (hXdet z) (hΦdet z)
  · change (X z * Φ z * (1 + h z)⁻¹).det ≠ 0
    rw [Matrix.det_mul, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero (hXdet z) (hΦdet z))
      (Matrix.isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.2 (hhdet z))).ne_zero
  · change X z * Φ z = X z * Φ z * (1 + h z)⁻¹ * (1 + g z)
    rw [← hhg z hz, Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.2 (hhdet z))]
  · have hone : ∀ i j : Fin r, ‖(1 : Matrix (Fin r) (Fin r) ℂ) i j‖ ≤ 1 := fun i j => by
      rw [Matrix.one_apply]
      split_ifs <;> simp
    have hη1 : η ≤ 1 := by
      simp only [η]
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have hX2 : ∀ z i j, ‖X z i j‖ ≤ 2 := fun z i j => by
      have e : X z i j = (1 : Matrix (Fin r) (Fin r) ℂ) i j +
          (X z i j - (1 : Matrix (Fin r) (Fin r) ℂ) i j) := by ring
      rw [e]
      exact (norm_add_le _ _).trans (by linarith [hone i j, hX1 z i j])
    have hΦ2 : ∀ z i j, ‖Φ z i j‖ ≤ 2 := fun z i j => by
      change ‖(1 : Matrix (Fin r) (Fin r) ℂ) i j + (χ z • h z) i j‖ ≤ 2
      exact (norm_add_le _ _).trans (by linarith [hone i j, hχh z i j])
    have hh2 : ∀ z i j, ‖(1 + h z) i j‖ ≤ 2 := fun z i j => by
      rw [Matrix.add_apply]
      exact (norm_add_le _ _).trans (by linarith [hone i j, show ‖h z i j‖ ≤ ε from hgε z i j])
    have hh2' : ∀ z i j, ‖(1 + h z)⁻¹ i j‖ ≤ 2 := fun z i j =>
      norm_inv_entry_le (δ := η) hrη (fun k l => (hgε z k l).trans hεη) (hhdet z) i j
    have hΦ2' : ∀ z i j, ‖(Φ z)⁻¹ i j‖ ≤ 2 := fun z i j =>
      norm_inv_entry_le (δ := η) hrη (fun k l => (hχh z k l).trans hMε) (hΦdet z) i j
    have hX2' : ∀ z i j, ‖(X z)⁻¹ i j‖ ≤ 2 := fun z i j => by
      have e : X z = 1 + (X z - 1) := by abel
      have hd := hXdet z
      rw [e] at hd ⊢
      exact norm_inv_entry_le (δ := η) hrη (fun k l => by
        rw [Matrix.sub_apply]
        exact hX1 z k l) hd i j
    refine ⟨r * (r * (2 * 2) * 2), fun z i j => ⟨?_, ?_⟩⟩
    · exact norm_mul_entry_le (fun k => norm_mul_entry_le (hX2 z i) (hΦ2 z · k)) (hh2' z · j)
    · have e : (X z * Φ z * (1 + h z)⁻¹)⁻¹ = (1 + h z) * (Φ z)⁻¹ * (X z)⁻¹ := by
        rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev,
          Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 (hhdet z)), mul_assoc]
      change ‖(X z * Φ z * (1 + h z)⁻¹)⁻¹ i j‖ ≤ _
      rw [e]
      exact norm_mul_entry_le (fun k => norm_mul_entry_le (hh2 z i) (hΦ2' z · k)) (hX2' z · j)

/-- Cartan's lemma near the identity: `F₁ E = F₂ G` on `U₁ ∩ U₂` if `G E⁻¹` is close to `1`. -/
theorem exists_splitting_near_one (r : ℕ) {K U₁ U₂ : Set ℂ} (hK : IsCompact K) (hU₁ : IsOpen U₁)
    (hU₂ : IsOpen U₂) (hUK : U₁ ∩ U₂ ⊆ K) {χ κ : ℂ → ℂ} (hχ : ContDiff ℝ 2 χ)
    (hκ : ContDiff ℝ 1 κ) (hκK : tsupport κ ⊆ K) {M : ℝ} (hχM : ∀ z, ‖χ z‖ ≤ M)
    (hdχM : ∀ z, ‖barDeriv χ z‖ ≤ M) (hκM : ∀ z, ‖κ z‖ ≤ 1) (hκ1 : ∀ z ∈ U₁ ∩ U₂, κ z = 1)
    (h1 : ∀ z ∈ U₁, z ∈ U₂ ∨ χ =ᶠ[𝓝 z] fun _ => 0)
    (h2 : ∀ z ∈ U₂, z ∈ U₁ ∨ χ =ᶠ[𝓝 z] fun _ => 1) :
    ∃ ε > 0, ∀ G E : ℂ → Matrix (Fin r) (Fin r) ℂ, (∀ z ∈ K, EntriesAnalyticAt G z) →
      (∀ z ∈ K, EntriesAnalyticAt E z) →
      (∀ z ∈ K, (E z).det ≠ 0 ∧ ∀ i j, ‖(G z * (E z)⁻¹ - 1) i j‖ ≤ ε) →
        ∃ F₁ F₂ : ℂ → Matrix (Fin r) (Fin r) ℂ,
          (∀ i j, DifferentiableOn ℂ (fun z => F₁ z i j) U₁) ∧
          (∀ i j, DifferentiableOn ℂ (fun z => F₂ z i j) U₂) ∧
          (∀ z ∈ U₁, (F₁ z).det ≠ 0) ∧ (∀ z ∈ U₂, (F₂ z).det ≠ 0) ∧
          (∀ z ∈ U₁ ∩ U₂, F₁ z * E z = F₂ z * G z) ∧
          ∃ C : ℝ, ∀ z i j, ‖F₂ z i j‖ ≤ C ∧ ‖(F₂ z)⁻¹ i j‖ ≤ C := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have hκ0 : ∀ z, z ∉ K → κ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (hκK h)
  obtain ⟨ε, hε, hsplit⟩ := exists_splitting_of_small r hU₁ hU₂ hχ (κ := κ)
    (fun z hz => hκ0 z fun h => hz (hR h)) hχM hdχM hκ1 h1 h2
  refine ⟨ε, hε, fun G E hG hE hEG => ?_⟩
  let g : ℂ → Matrix (Fin r) (Fin r) ℂ := fun z => G z * (E z)⁻¹ - 1
  have hg : ∀ z ∈ K, EntriesAnalyticAt g z := fun z hz =>
    ((hG z hz).mul ((hE z hz).inv (hEG z hz).1)).sub (entriesAnalyticAt_const 1 z)
  have hκg : ∀ i j, ContDiff ℝ 1 fun z => κ z * g z i j := fun i j =>
    contDiff_iff_contDiffAt.2 fun z => by
      by_cases hz : z ∈ tsupport κ
      · exact hκ.contDiffAt.mul (((hg z (hκK hz) i j).contDiffAt (n := 1)).restrict_scalars ℝ)
      · refine contDiffAt_const (c := (0 : ℂ)) |>.congr_of_eventuallyEq ?_
        filter_upwards [(isClosed_tsupport κ).isOpen_compl.mem_nhds hz] with w hw
        rw [image_eq_zero_of_notMem_tsupport hw, zero_mul]
  have hκε : ∀ z i j, ‖κ z * g z i j‖ ≤ ε := fun z i j => by
    by_cases hz : z ∈ K
    · rw [norm_mul]
      exact (mul_le_mul (hκM z) ((hEG z hz).2 i j) (norm_nonneg _) zero_le_one).trans
        (one_mul ε).le
    · rw [hκ0 z hz, zero_mul, norm_zero]
      exact hε.le
  obtain ⟨F₁, F₂, hF₁, hF₂, hd₁, hd₂, hF, hbd⟩ := hsplit g hκg
    (fun i j z hz => (hg z (hUK hz) i j).differentiableAt.differentiableWithinAt) hκε
  refine ⟨F₁, F₂, hF₁, hF₂, hd₁, hd₂, fun z hz => ?_, hbd⟩
  rw [hF z hz]
  change F₂ z * (1 + (G z * (E z)⁻¹ - 1)) * E z = _
  rw [add_sub_cancel, mul_assoc, Matrix.nonsing_inv_mul_cancel_right _ _
    (isUnit_iff_ne_zero.2 (hEG z (hUK hz)).1)]

end MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal
