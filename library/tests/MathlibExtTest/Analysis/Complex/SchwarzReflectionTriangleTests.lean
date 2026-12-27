/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.Complex.SchwarzReflectionTriangle

/-! # Tests for `Complex.triangleIntegral_schwarzReflection_eq_zero`

Exercises the theorem on:
1. A nondegenerate triangle straddling the real axis (`vertices -1 - i, 1 - i, i`) with the
   entire function `f(z) = z²` (real on the real axis, non-constant).
2. A nondegenerate triangle resting on the real axis (`vertices 0, 2, 1 + i`) with `σ = 1`
   and `f(z) = z²`, verifying both eventual vanishing and convergence of vertical shifts.
3. A reflected triangle in the lower half-plane (`vertices 0, 2, 1 - i`) with `σ = -1`.
4. Sharpness of `hreal`: `f(z) = I` (not real-valued on the real axis) gives a discontinuous
   Schwarz reflection `F` (`F(z) = I` for `im z ≥ 0`, `F(z) = -I` for `im z < 0`) whose boundary
   integral around `(-1 - i, 1 - i, i)` is `-2 I ≠ 0`.
-/

open Complex Filter Set MathlibExt.Analysis.Complex.ContinuousHolomorphicOffAxesEntireWanted
open scoped Topology

private def crossingTriangle : Affine.Triangle ℝ ℂ where
  points := ![(-1 : ℂ) - I, (1 : ℂ) - I, I]
  independent := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3)]
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g ⟨1, by decide⟩ • ((1 : ℂ) - I - ((-1 : ℂ) - I)) +
        g ⟨2, by decide⟩ • (I - ((-1 : ℂ) - I)) = 0 := by
      have hfin : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
          {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
      rw [hfin, Finset.sum_pair (by decide)] at hg
      simpa [vsub_eq_sub] using hg
    have hre := congrArg Complex.re hsum
    have him := congrArg Complex.im hsum
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im,
      Complex.ofReal_re, Complex.ofReal_im] at hre him
    intro ⟨i, hi⟩
    fin_cases i
    · exact absurd rfl hi
    · dsimp; linarith
    · dsimp; linarith

private def upperTriangle : Affine.Triangle ℝ ℂ where
  points := ![0, (2 : ℂ), (1 : ℂ) + I]
  independent := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3)]
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g ⟨1, by decide⟩ • ((2 : ℂ) - 0) +
        g ⟨2, by decide⟩ • ((1 : ℂ) + I - 0) = 0 := by
      have hfin : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
          {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
      rw [hfin, Finset.sum_pair (by decide)] at hg
      simpa [vsub_eq_sub] using hg
    have hre := congrArg Complex.re hsum
    have him := congrArg Complex.im hsum
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im] at hre him
    intro ⟨i, hi⟩
    fin_cases i
    · exact absurd rfl hi
    · dsimp; norm_num at hre him; linarith
    · dsimp; norm_num at hre him; linarith

private def lowerTriangle : Affine.Triangle ℝ ℂ where
  points := ![0, (2 : ℂ), (1 : ℂ) - I]
  independent := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3)]
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g ⟨1, by decide⟩ • ((2 : ℂ) - 0) +
        g ⟨2, by decide⟩ • ((1 : ℂ) - I - 0) = 0 := by
      have hfin : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
          {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
      rw [hfin, Finset.sum_pair (by decide)] at hg
      simpa [vsub_eq_sub] using hg
    have hre := congrArg Complex.re hsum
    have him := congrArg Complex.im hsum
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im] at hre him
    intro ⟨i, hi⟩
    fin_cases i
    · exact absurd rfl hi
    · dsimp; norm_num at hre him; linarith
    · dsimp; norm_num at hre him; linarith

-- Positive test 1: crossing triangle with f(z) = z² on U = ℂ.
example :
    let ω := fun z : ℂ ↦ (z ^ 2) • ContinuousLinearMap.id ℂ ℂ
    let p := crossingTriangle.points
    curveIntegral ω (.segment (p 0) (p 1)) + curveIntegral ω (.segment (p 1) (p 2)) +
      curveIntegral ω (.segment (p 2) (p 0)) = 0 := by
  have h := Complex.triangleIntegral_schwarzReflection_eq_zero (U := Set.univ) isOpen_univ
    isConnected_univ (fun _ _ => trivial) (f := fun z => z ^ 2) (F := fun z => z ^ 2)
    (by fun_prop) (by fun_prop)
    (by intro z ⟨_, hz⟩; simp [realAxis] at hz ⊢; simp [sq, hz])
    (fun _ _ => rfl)
    (fun z _ _ => by simp [sq])
    crossingTriangle (subset_univ _)
  have h1 := h.1
  dsimp only at h1
  have h0 : ∀ i, crossingTriangle.points i + 0 = crossingTriangle.points i := fun _ => add_zero _
  let q := crossingTriangle.points
  change curveIntegral _ (.segment (q 0 + 0) (q 1 + 0)) +
    curveIntegral _ (.segment (q 1 + 0) (q 2 + 0)) +
    curveIntegral _ (.segment (q 2 + 0) (q 0 + 0)) = 0 at h1
  rw [h0 0, h0 1, h0 2] at h1
  exact h1

-- Positive test 2: upper triangle resting on ℝ with σ = 1 and f(z) = z².
example :
    let ω := fun z : ℂ ↦ (z ^ 2) • ContinuousLinearMap.id ℂ ℂ
    let boundary (w : ℂ) :=
      let p := fun i ↦ upperTriangle.points i + w
      curveIntegral ω (.segment (p 0) (p 1)) + curveIntegral ω (.segment (p 1) (p 2)) +
        curveIntegral ω (.segment (p 2) (p 0))
    boundary 0 = 0 ∧
      Tendsto (fun ε : ℝ ↦ boundary (↑ε * I)) (𝓝[>] (0 : ℝ)) (𝓝 (boundary 0)) ∧
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), boundary (↑ε * I) = 0 := by
  intro ω boundary
  have h := Complex.triangleIntegral_schwarzReflection_eq_zero (U := Set.univ) isOpen_univ
    isConnected_univ (fun _ _ => trivial) (f := fun z => z ^ 2) (F := fun z => z ^ 2)
    (by fun_prop) (by fun_prop)
    (by intro z ⟨_, hz⟩; simp [realAxis] at hz ⊢; simp [sq, hz])
    (fun _ _ => rfl)
    (fun z _ _ => by simp [sq])
    upperTriangle (subset_univ _)
  have hsub : upperTriangle.closedInterior ⊆ {z : ℂ | 0 ≤ 1 * z.im} := by
    rintro z ⟨w, hwsum, hw01, rfl⟩
    rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hwsum 0]
    simp only [Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero,
      mem_ofPred_eq, one_mul, Complex.im_sum, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, upperTriangle]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw01 i).1 (by fin_cases i <;> simp)
  have hs := h.2 1 (Or.inl rfl) hsub
  have heq : (fun ε : ℝ => boundary (↑ε * I)) =
      fun ε : ℝ => boundary (↑((1 : ℝ) * ε) * I) := by
    funext ε; rw [one_mul]
  have hev : (∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), boundary (↑ε * I) = 0) =
      (∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), boundary (↑((1 : ℝ) * ε) * I) = 0) := by
    congr 1; funext ε; rw [one_mul]
  rw [heq, hev]
  exact ⟨h.1, hs⟩

-- Positive test 3: lower triangle resting on ℝ with σ = -1 and f(z) = z².
example :
    let ω := fun z : ℂ ↦ (z ^ 2) • ContinuousLinearMap.id ℂ ℂ
    let boundary (w : ℂ) :=
      let p := fun i ↦ lowerTriangle.points i + w
      curveIntegral ω (.segment (p 0) (p 1)) + curveIntegral ω (.segment (p 1) (p 2)) +
        curveIntegral ω (.segment (p 2) (p 0))
    boundary 0 = 0 ∧ ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), boundary (↑(-ε) * I) = 0 := by
  intro ω boundary
  have h := Complex.triangleIntegral_schwarzReflection_eq_zero (U := Set.univ) isOpen_univ
    isConnected_univ (fun _ _ => trivial) (f := fun z => z ^ 2) (F := fun z => z ^ 2)
    (by fun_prop) (by fun_prop)
    (by intro z ⟨_, hz⟩; simp [realAxis] at hz ⊢; simp [sq, hz])
    (fun _ _ => rfl)
    (fun z _ _ => by simp [sq])
    lowerTriangle (subset_univ _)
  have hsub : lowerTriangle.closedInterior ⊆ {z : ℂ | 0 ≤ (-1) * z.im} := by
    rintro z ⟨w, hwsum, hw01, rfl⟩
    rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hwsum 0]
    simp only [Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero,
      mem_ofPred_eq, neg_one_mul, Complex.im_sum, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, lowerTriangle]
    rw [neg_nonneg]
    exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw01 i).1
      (by fin_cases i <;> simp)
  have hs := h.2 (-1) (Or.inr rfl) hsub
  have hev : (∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), boundary (↑(-ε) * I) = 0) =
      (∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), boundary (↑((-1 : ℝ) * ε) * I) = 0) := by
    congr 1; funext ε; rw [neg_one_mul]
  rw [hev]
  exact ⟨h.1, hs.2⟩

-- Sharpness test for `hreal`: `f(z) = I` reflects to `F(z) = ±I`, whose integral around
-- `crossingTriangle` has imaginary part `-2 ≠ 0`.
example :
    let F : ℂ → ℂ := fun z => if 0 ≤ z.im then I else -I
    let ω := fun z : ℂ ↦ F z • ContinuousLinearMap.id ℂ ℂ
    let p := crossingTriangle.points
    curveIntegral ω (.segment (p 0) (p 1)) + curveIntegral ω (.segment (p 1) (p 2)) +
      curveIntegral ω (.segment (p 2) (p 0)) ≠ 0 := by
  intro F ω p
  have h01 : curveIntegral ω (.segment (p 0) (p 1)) = -2 * I := by
    rw [curveIntegral_segment]
    have hconst : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        ω (AffineMap.lineMap (p 0) (p 1) t) (p 1 - p 0) = -2 * I := fun t _ => by
      have him : (AffineMap.lineMap (p 0) (p 1) t).im = -1 := by
        simp [AffineMap.lineMap_apply_module, p, crossingTriangle, Complex.real_smul]
        ring
      change (if 0 ≤ (AffineMap.lineMap (p 0) (p 1) t).im then I else -I) * (p 1 - p 0) = -2 * I
      rw [him]
      have hnot : ¬ (0 : ℝ) ≤ -1 := by norm_num
      simp only [hnot, ↓reduceIte, p, crossingTriangle, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [intervalIntegral.integral_congr hconst, intervalIntegral.integral_const]
    simp
  have h12 : curveIntegral ω (.segment (p 1) (p 2)) = 0 := by
    rw [curveIntegral_segment]
    have heq : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        ω (AffineMap.lineMap (p 1) (p 2) t) (p 2 - p 1) =
          (if (1 / 2 : ℝ) ≤ t then I else -I) * ((-1 : ℂ) + 2 * I) := fun t _ => by
      have him : (AffineMap.lineMap (p 1) (p 2) t).im = 2 * t - 1 := by
        simp [AffineMap.lineMap_apply_module, p, crossingTriangle, Complex.real_smul]
        ring
      change (if 0 ≤ (AffineMap.lineMap (p 1) (p 2) t).im then I else -I) * (p 2 - p 1) = _
      have hiff : (0 : ℝ) ≤ 2 * t - 1 ↔ (1 / 2 : ℝ) ≤ t := by
        constructor <;> intro h <;> linarith
      rw [him]
      simp only [hiff]
      congr 1; simp [p, crossingTriangle]; ring
    rw [intervalIntegral.integral_congr heq]
    have hne : ∀ᵐ t : ℝ, t ≠ (1 / 2 : ℝ) := by
      rw [MeasureTheory.ae_iff]
      have : {t : ℝ | ¬t ≠ (1 / 2 : ℝ)} = {1 / 2} := by ext t; simp
      rw [this]; exact Real.volume_singleton
    have hleft_ae : ∀ᵐ t : ℝ, t ∈ Set.uIoc (0 : ℝ) (1 / 2) →
        (if (1 / 2 : ℝ) ≤ t then I else -I) * ((-1 : ℂ) + 2 * I) =
          -I * ((-1 : ℂ) + 2 * I) := by
      filter_upwards [hne] with t ht hmem
      rw [Set.uIoc_of_le (by norm_num)] at hmem
      rw [ite_eq_right (by linarith [lt_of_le_of_ne hmem.2 ht])]
    have hright_eq : ∀ t ∈ Set.uIoc (1 / 2 : ℝ) 1,
        (if (1 / 2 : ℝ) ≤ t then I else -I) * ((-1 : ℂ) + 2 * I) =
          I * ((-1 : ℂ) + 2 * I) := fun t ht => by
      rw [Set.uIoc_of_le (by norm_num)] at ht
      rw [ite_eq_left (by linarith [ht.1])]
    have hint1 : IntervalIntegrable
        (fun t : ℝ => (if (1 / 2 : ℝ) ≤ t then I else -I) * ((-1 : ℂ) + 2 * I))
        MeasureTheory.volume 0 (1 / 2) :=
      (intervalIntegrable_const (c := -I * ((-1 : ℂ) + 2 * I))).congr_ae
        ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
          (hleft_ae.mono fun _ ht h => (ht h).symm))
    have hint2 : IntervalIntegrable
        (fun t : ℝ => (if (1 / 2 : ℝ) ≤ t then I else -I) * ((-1 : ℂ) + 2 * I))
        MeasureTheory.volume (1 / 2) 1 :=
      (intervalIntegrable_const (c := I * ((-1 : ℂ) + 2 * I))).congr fun t ht =>
        (hright_eq t ht).symm
    have hleft : ∫ t in (0 : ℝ)..(1 / 2),
        (if (1 / 2 : ℝ) ≤ t then I else -I) * ((-1 : ℂ) + 2 * I) =
        (-I * ((-1 : ℂ) + 2 * I)) * (1 / 2 : ℂ) := by
      rw [intervalIntegral.integral_congr_ae hleft_ae, intervalIntegral.integral_const]
      simp only [Complex.real_smul]
      push_cast; ring
    have hright : ∫ t in (1 / 2 : ℝ)..1,
        (if (1 / 2 : ℝ) ≤ t then I else -I) * ((-1 : ℂ) + 2 * I) =
        (I * ((-1 : ℂ) + 2 * I)) * (1 / 2 : ℂ) := by
      rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hright_eq),
        intervalIntegral.integral_const]
      simp only [Complex.real_smul]
      push_cast; ring
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hleft, hright]
    ring
  have h20 : curveIntegral ω (.segment (p 2) (p 0)) = 0 := by
    rw [curveIntegral_segment]
    have heq : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        ω (AffineMap.lineMap (p 2) (p 0) t) (p 0 - p 2) =
          (if t ≤ (1 / 2 : ℝ) then I else -I) * ((-1 : ℂ) - 2 * I) := fun t _ => by
      have him : (AffineMap.lineMap (p 2) (p 0) t).im = 1 - 2 * t := by
        simp [AffineMap.lineMap_apply_module, p, crossingTriangle, Complex.real_smul]
        ring
      change (if 0 ≤ (AffineMap.lineMap (p 2) (p 0) t).im then I else -I) * (p 0 - p 2) = _
      have hiff : (0 : ℝ) ≤ 1 - 2 * t ↔ t ≤ (1 / 2 : ℝ) := by
        constructor <;> intro h <;> linarith
      rw [him]
      simp only [hiff]
      congr 1; simp [p, crossingTriangle]; ring
    rw [intervalIntegral.integral_congr heq]
    have hleft_eq : ∀ t ∈ Set.uIoc (0 : ℝ) (1 / 2),
        (if t ≤ (1 / 2 : ℝ) then I else -I) * ((-1 : ℂ) - 2 * I) =
          I * ((-1 : ℂ) - 2 * I) := fun t ht => by
      rw [Set.uIoc_of_le (by norm_num)] at ht
      rw [ite_eq_left ht.2]
    have hright_eq : ∀ t ∈ Set.uIoc (1 / 2 : ℝ) 1,
        (if t ≤ (1 / 2 : ℝ) then I else -I) * ((-1 : ℂ) - 2 * I) =
          -I * ((-1 : ℂ) - 2 * I) := fun t ht => by
      rw [Set.uIoc_of_le (by norm_num)] at ht
      rw [ite_eq_right (by linarith [ht.1])]
    have hint1 : IntervalIntegrable
        (fun t : ℝ => (if t ≤ (1 / 2 : ℝ) then I else -I) * ((-1 : ℂ) - 2 * I))
        MeasureTheory.volume 0 (1 / 2) :=
      (intervalIntegrable_const (c := I * ((-1 : ℂ) - 2 * I))).congr fun t ht =>
        (hleft_eq t ht).symm
    have hint2 : IntervalIntegrable
        (fun t : ℝ => (if t ≤ (1 / 2 : ℝ) then I else -I) * ((-1 : ℂ) - 2 * I))
        MeasureTheory.volume (1 / 2) 1 :=
      (intervalIntegrable_const (c := -I * ((-1 : ℂ) - 2 * I))).congr fun t ht =>
        (hright_eq t ht).symm
    have hleft : ∫ t in (0 : ℝ)..(1 / 2),
        (if t ≤ (1 / 2 : ℝ) then I else -I) * ((-1 : ℂ) - 2 * I) =
        (I * ((-1 : ℂ) - 2 * I)) * (1 / 2 : ℂ) := by
      rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hleft_eq),
        intervalIntegral.integral_const]
      simp only [Complex.real_smul]
      push_cast; ring
    have hright : ∫ t in (1 / 2 : ℝ)..1,
        (if t ≤ (1 / 2 : ℝ) then I else -I) * ((-1 : ℂ) - 2 * I) =
        (-I * ((-1 : ℂ) - 2 * I)) * (1 / 2 : ℂ) := by
      rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hright_eq),
        intervalIntegral.integral_const]
      simp only [Complex.real_smul]
      push_cast; ring
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hleft, hright]
    ring
  rw [h01, h12, h20]
  intro h
  have := congrArg Complex.im h
  norm_num at this
