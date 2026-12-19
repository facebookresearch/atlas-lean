/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CoordinatewiseMaxima
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith

/-!
# Tests for `MathlibExt.GameTheory.PotentialGameWanted.isPureNash_iff_forall_potential_le`
-/

namespace MathlibExtTest.GameTheory.CoordinatewiseMaxima

open MathlibExt.GameTheory.PotentialGame
open MathlibExt.GameTheory.PotentialGameWanted

/-- Positive test of `isPureNash_iff_forall_potential_le`: in a 2-player identical-interest game
on `[0, 2]²` with concave quadratic potential `F(z) = 4 - (z 0 - 1)² - (z 1 - 1)²`, the profile
`(1, 1)` is the unique pure Nash equilibrium and uniquely attains the global maximum `4`, while
`(0, 0)` is not a pure Nash equilibrium. -/
theorem quadratic_potential_game_nash :
    let S : Fin 2 → Set ℝ := fun _ ↦ Set.Icc 0 2
    let F : (Fin 2 → ℝ) → ℝ := fun z ↦ 4 - (z 0 - 1) ^ 2 - (z 1 - 1) ^ 2
    let Φ : (∀ i, ↥(S i)) → ℝ := fun x ↦ F (fun i ↦ (x i : ℝ))
    let u : Fin 2 → (∀ i, ↥(S i)) → ℝ := fun _ x ↦ Φ x
    let xStar : ∀ i, ↥(S i) := fun _ ↦ ⟨1, by simp [S]⟩
    let xZero : ∀ i, ↥(S i) := fun _ ↦ ⟨0, by simp [S]⟩
    IsPureNash (fun i y ↦ -u i y) xStar ∧
      Φ xStar = 4 ∧
      (∀ y : ∀ i, ↥(S i), Φ y = 4 → y = xStar) ∧
      (∀ y : ∀ i, ↥(S i), IsPureNash (fun i z ↦ -u i z) y → y = xStar) ∧
      ¬IsPureNash (fun i y ↦ -u i y) xZero := by
  intro S F Φ u xStar xZero
  have hNonempty : ∀ i, (S i).Nonempty := fun _ ↦ ⟨1, by simp [S]⟩
  have hConvex : ∀ i, Convex ℝ (S i) := fun _ ↦ convex_Icc 0 2
  have hC1 : ContDiffOn ℝ 1 F Set.univ := by
    have h0 : ContDiff ℝ 1 (fun z : Fin 2 → ℝ ↦ z 0) :=
      contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)
    have h1 : ContDiff ℝ 1 (fun z : Fin 2 → ℝ ↦ z 1) :=
      contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)
    exact ((contDiff_const.sub ((h0.sub contDiff_const).pow 2)).sub
      ((h1.sub contDiff_const).pow 2)).contDiffOn
  have hConcave : ConcaveOn ℝ (Set.pi Set.univ S) F := by
    refine ⟨convex_pi fun i _ ↦ hConvex i, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsq0 : 0 ≤ a * b * (x 0 - y 0) ^ 2 := by positivity
    have hsq1 : 0 ≤ a * b * (x 1 - y 1) ^ 2 := by positivity
    have hdiff : 4 - (a * x 0 + b * y 0 - 1) ^ 2 - (a * x 1 + b * y 1 - 1) ^ 2 -
        (a * (4 - (x 0 - 1) ^ 2 - (x 1 - 1) ^ 2) + b * (4 - (y 0 - 1) ^ 2 - (y 1 - 1) ^ 2)) =
        a * b * (x 0 - y 0) ^ 2 + a * b * (x 1 - y 1) ^ 2 := by
      have hb' : b = 1 - a := by linarith
      subst hb'
      ring
    linarith
  have hExact : IsExactPotential (fun i x ↦ -u i x) (fun x ↦ -Φ x) := fun _ _ _ ↦ rfl
  have hiff : ∀ z : ∀ i, ↥(S i),
      IsPureNash (fun i y ↦ -u i y) z ↔ ∀ y : ∀ i, ↥(S i), Φ y ≤ Φ z :=
    fun z ↦ isPureNash_iff_forall_potential_le S hNonempty hConvex u Φ F Set.univ
      isOpen_univ (Set.subset_univ _) hC1 (fun _ ↦ rfl) hConcave hExact z
  have huniq : ∀ y : ∀ i, ↥(S i), 4 ≤ Φ y → y = xStar := by
    intro y hy
    simp only [Φ, F] at hy
    have h0 : (y 0 : ℝ) = 1 := by
      nlinarith [sq_nonneg ((y 0 : ℝ) - 1), sq_nonneg ((y 1 : ℝ) - 1)]
    have h1 : (y 1 : ℝ) = 1 := by
      nlinarith [sq_nonneg ((y 0 : ℝ) - 1), sq_nonneg ((y 1 : ℝ) - 1)]
    funext i
    fin_cases i
    · exact Subtype.ext h0
    · exact Subtype.ext h1
  refine ⟨(hiff xStar).mpr fun y ↦ ?_, ?_, fun y hy ↦ huniq y hy.ge, fun y hy ↦ ?_, ?_⟩
  · simp only [Φ, F, xStar]
    nlinarith [sq_nonneg ((y 0 : ℝ) - 1), sq_nonneg ((y 1 : ℝ) - 1)]
  · simp only [Φ, F, xStar]; norm_num
  · have hmax := (hiff y).mp hy xStar
    simp only [Φ, F, xStar] at hmax
    exact huniq y (by linarith)
  · intro hNash
    have hle := (hiff xZero).mp hNash xStar
    simp only [Φ, F, xStar, xZero] at hle
    norm_num at hle

/-- Negative boundary test when `hConcave` is dropped: on `[-1, 1]²` with the non-concave
bilinear potential `F(z) = z 0 * z 1`, `(0, 0)` is a pure Nash equilibrium (a saddle point),
yet `Φ(1, 1) = 1 > 0 = Φ(0, 0)` so `(0, 0)` is not a global maximizer of `Φ`. -/
theorem saddle_point_nash_without_concavity :
    let S : Fin 2 → Set ℝ := fun _ ↦ Set.Icc (-1) 1
    let F : (Fin 2 → ℝ) → ℝ := fun z ↦ z 0 * z 1
    let Φ : (∀ i, ↥(S i)) → ℝ := fun x ↦ F (fun i ↦ (x i : ℝ))
    let u : Fin 2 → (∀ i, ↥(S i)) → ℝ := fun _ x ↦ Φ x
    let xZero : ∀ i, ↥(S i) := fun _ ↦ ⟨0, by simp [S]⟩
    let xOne : ∀ i, ↥(S i) := fun _ ↦ ⟨1, by simp [S]⟩
    IsPureNash (fun i y ↦ -u i y) xZero ∧ ¬(Φ xOne ≤ Φ xZero) := by
  intro S F Φ u xZero xOne
  constructor
  · intro i a
    fin_cases i <;> simp [u, Φ, F, xZero]
  · simp only [Φ, F, xZero, xOne]
    norm_num

end MathlibExtTest.GameTheory.CoordinatewiseMaxima
