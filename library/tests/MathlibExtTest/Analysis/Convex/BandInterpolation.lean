/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.BandInterpolation
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # Supporting lines, three-point obstructions, and sharp fitting errors -/

open Real Set

namespace ConvexBandInterpolationTest

-- Jiří Lebl, Basic Analysis I, v6.3, §3.6, Exercise 3.6.7, p. 153, https://www.jirka.org/ra/.
-- The supporting line at the left comparison point suffices; the interval can be any subset.
example (I : Set ℝ) (f : ℝ → ℝ)
    (h : ∀ c ∈ I, ∃ a b : ℝ, 0 < a ∧ (∀ t ∈ I, a * t + b ≤ f t) ∧ a * c + b = f c) :
    StrictMonoOn f I := by
  intro s hs t ht hst
  obtain ⟨a, b, ha, hl, he⟩ := h s hs
  rw [← he]; exact (add_lt_add_left (mul_lt_mul_of_pos_left hst ha) b).trans_le (hl t ht)

private lemma affine {a b : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    ConvexWithSlopes (-1) 1 (fun t ↦ a * t + b) := by
  refine ⟨⟨convex_univ, ?_⟩, ?_⟩
  · intro s _ t _ u v _ _ huv
    simp only [smul_eq_mul]; apply le_of_eq; linear_combination -b * huv
  · intro s t hst
    have h₁ := mul_le_mul_of_nonneg_right ha.1 (sub_nonneg.mpr hst)
    have h₂ := mul_le_mul_of_nonneg_right ha.2 (sub_nonneg.mpr hst)
    exact ⟨by linarith only [h₁], by linarith only [h₂]⟩

private def pos : Fin 3 → ℝ := ![0, 1, 2]
private def height : Fin 3 → ℝ := ![0, 1, 0]

-- Every pair of these three exact observations fits a line of slope 0, 1, or −1.
-- No convex function fits the triple. Thus the three-point test cannot use only pairs.
example : (∀ i j, ∃ f, ConvexWithSlopes (-1) 1 f ∧ f (pos i) = height i ∧
    f (pos j) = height j) ∧ ¬ ∃ f, ConvexWithSlopes (-1) 1 f ∧ ∀ i, f (pos i) = height i := by
  constructor
  · intro i j; fin_cases i <;> fin_cases j <;> first
      | (refine ⟨_, affine (a := 0) (b := 0) (by norm_num), ?_⟩; norm_num [pos, height]; done)
      | (refine ⟨_, affine (a := 1) (b := 0) (by norm_num), ?_⟩; norm_num [pos, height]; done)
      | (refine ⟨_, affine (a := -1) (b := 2) (by norm_num), ?_⟩; norm_num [pos, height])
  · rintro ⟨f, hf, hv⟩
    have H := (exists_convex_band_fit_iff (x := pos) (l := height) (u := height)
      (by norm_num : (-1 : ℝ) ≤ 1)).mp ⟨f, hf, fun i ↦ by simp [hv]⟩
    have hc := H.2 0 1 2 (by norm_num [pos]) (by norm_num [pos]); norm_num [pos, height] at hc

-- Thickening the three bands uniformly first makes the same data feasible at radius 1/2.
example (r : ℝ) : (∃ f, ConvexWithSlopes (-1) 1 f ∧
    ∀ i, f (pos i) ∈ Icc (height i - r) (height i + r)) ↔ 1/2 ≤ r := by
  constructor
  · intro hr
    have H := ((exists_convex_band_fit_iff (by norm_num : (-1 : ℝ) ≤ 1)).mp hr).2
      0 1 2 (by norm_num [pos]) (by norm_num [pos])
    norm_num [pos, height] at H; linarith
  · intro hr; apply (exists_convex_band_fit_iff_triples (by norm_num : (-1 : ℝ) ≤ 1)).mpr
    have hv (i : Fin 3) : 0 * pos i + 1 / 2 ∈ Icc (height i - r) (height i + r) := by
      fin_cases i <;> norm_num [height] <;> constructor <;> linarith
    exact fun i j k ↦ ⟨_, affine (a := 0) (b := 1/2) (by norm_num), hv i, hv j, hv k⟩

-- The pair test detects incompatible reports even when their abscissas coincide.
example : ¬ ∃ f, ConvexWithSlopes 0 1 f ∧ ∀ i : Bool,
    f 0 ∈ Icc (if i then (3 : ℝ) else 0) (if i then 5 else 2) := by
  intro h
  have hp := ((exists_convex_band_fit_iff (x := fun _ : Bool ↦ 0) (by norm_num : (0 : ℝ) ≤ 1)).mp
    h).1 true false le_rfl
  norm_num at hp

-- At a single location, observations occupy the whole open interval (0,2).
-- The optimal uniform radius is 1, although no pair has discrepancy 2.
private abbrev Idx := Ioo (0 : ℝ) 2

example : IsLeast {r : ℝ | ∃ f, ConvexWithSlopes 0 0 f ∧ ∀ i : Idx, |f 0 - (i : ℝ)| ≤ r} 1 := by
  let _ : Nonempty Idx := ⟨⟨1, by norm_num⟩⟩
  have H := isLeast_convex_uniform_error (m := 0) (M := 0) le_rfl
    (fun _ : Idx ↦ (0 : ℝ)) (fun i ↦ (i : ℝ))
  simp only [le_refl, true_and, sub_self, mul_zero, add_zero, sub_zero, lt_self_iff_false,
    false_and, exists_false, Set.ofPred_false, union_empty] at H
  let D := insert (0 : ℝ) {d | ∃ i j : Idx, d = (i : ℝ) - j ∨ d = (j : ℝ) - i}
  have hu : (2 : ℝ) ∈ upperBounds D := by
    rintro d (rfl | ⟨i,j, rfl | rfl⟩)
    · norm_num
    · linarith [i.2.2, j.2.1]
    · linarith [j.2.2, i.2.1]
  have hs : sSup D = 2 := by
    apply csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨0, Or.inl rfl⟩ (fun _ hd ↦ hu hd)
    intro w hw
    let e := min (1/2 : ℝ) ((2 - w)/4)
    have he : 0 < e := lt_min (by norm_num) (by linarith)
    have he₁ : e ≤ 1/2 := min_le_left ..
    have he₂ : e ≤ (2-w)/4 := min_le_right ..
    let i : Idx := ⟨2-e, by constructor <;> linarith⟩
    let j : Idx := ⟨e, by constructor <;> linarith⟩
    exact ⟨(i : ℝ) - j, Or.inr ⟨i,j,Or.inl rfl⟩, by dsimp [i,j]; linarith⟩
  have hl := H (show BddAbove D from ⟨2,hu⟩)
  change IsLeast _ (sSup D / 2) at hl
  simpa [hs] using hl

end ConvexBandInterpolationTest
