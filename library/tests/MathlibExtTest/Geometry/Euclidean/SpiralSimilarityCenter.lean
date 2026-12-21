/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.Euclidean.SpiralSimilarityCenter
import Mathlib.Tactic.NormNum

/-! Plain-import checks for a genuine second intersection and for the tangent homothety. -/

open Complex
open scoped ComplexConjugate

private def a₀ : ℂ := 1
private def b₀ : ℂ := ⟨0, 1⟩
private def c₀ : ℂ := 2
private def d₀ : ℂ := ⟨0, 3⟩
private noncomputable def o₀ : ℂ := ⟨2 / 5, -1 / 5⟩
private noncomputable def u₀ : ℂ := ⟨1 / 2, 1 / 2⟩
private noncomputable def v₀ : ℂ := ⟨1, 3 / 2⟩

private lemma frame₀ : (conj (a₀ - 0) * (b₀ - 0)).im ≠ 0 := by
  norm_num [a₀, b₀, mul_im, conj_re, conj_im, sub_re, sub_im]

/-- Two secants with real parameters two and three meet at the origin. The second intersection
of the two circles is `2/5 - i/5`, so it is the center of the two direct similarities. -/
example : (c₀ - o₀) * (b₀ - o₀) = (d₀ - o₀) * (a₀ - o₀) ∧
    o₀ + (c₀ - o₀) / (a₀ - o₀) * (b₀ - o₀) = d₀ := by
  have hc : c₀ - 0 = (2 : ℝ) • (a₀ - 0) := by
    apply Complex.ext <;> norm_num [a₀, c₀, sub_re, sub_im, Complex.smul_re, Complex.smul_im]
  have hd : d₀ - 0 = (3 : ℝ) • (b₀ - 0) := by
    apply Complex.ext <;> norm_num [b₀, d₀, sub_re, sub_im, Complex.smul_re, Complex.smul_im]
  have frame := spiral_similarity_center frame₀ hc hd (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h := frame.2.2.1 u₀ v₀ o₀
  have distCheck (z c : ℂ) : normSq (z - c) = normSq (0 - c) → dist z c = dist 0 c := by
    rw [← Complex.sq_norm, ← Complex.sq_norm, ← dist_eq_norm, ← dist_eq_norm,
      sq_eq_sq₀ dist_nonneg dist_nonneg]
    exact id
  have ho : o₀ ≠ 0 := by
    intro e
    have eq := congrArg Complex.re e
    norm_num [o₀] at eq
  obtain ⟨_, _, _, _, hprod, _, hmap, _, _⟩ := h
    (distCheck a₀ u₀ (by norm_num [a₀, u₀, normSq_apply, sub_re, sub_im]))
    (distCheck b₀ u₀ (by norm_num [b₀, u₀, normSq_apply, sub_re, sub_im]))
    (distCheck c₀ v₀ (by norm_num [c₀, v₀, normSq_apply, sub_re, sub_im]))
    (distCheck d₀ v₀ (by norm_num [d₀, v₀, normSq_apply, sub_re, sub_im]))
    (distCheck o₀ u₀ (by norm_num [o₀, u₀, normSq_apply, sub_re, sub_im]))
    (distCheck o₀ v₀ (by norm_num [o₀, v₀, normSq_apply, sub_re, sub_im])) ho
  exact ⟨hprod, hmap⟩

/-- With both radial parameters `-2`, the circle centers are on opposite sides of the contact
point. The resulting homothety still maps the directed segment by that negative factor. -/
example : ((-2 : ℝ) • b₀) - ((-2 : ℝ) • a₀) = (-2 : ℝ) • (b₀ - a₀) := by
  let c : ℂ := (-2 : ℝ) • a₀
  let d : ℂ := (-2 : ℝ) • b₀
  let v : ℂ := (-2 : ℝ) • u₀
  have hc : c - 0 = (-2 : ℝ) • (a₀ - 0) := by simp [c]
  have hd : d - 0 = (-2 : ℝ) • (b₀ - 0) := by simp [d]
  have frame := spiral_similarity_center frame₀ hc hd (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have distCheck (z c : ℂ) : normSq (z - c) = normSq (0 - c) → dist z c = dist 0 c := by
    rw [← Complex.sq_norm, ← Complex.sq_norm, ← dist_eq_norm, ← dist_eq_norm,
      sq_eq_sq₀ dist_nonneg dist_nonneg]
    exact id
  exact (frame.2.2.2 u₀ v
    (distCheck a₀ u₀ (by norm_num [a₀, u₀, normSq_apply, sub_re, sub_im]))
    (distCheck b₀ u₀ (by norm_num [b₀, u₀, normSq_apply, sub_re, sub_im]))
    (distCheck c v (by norm_num [c, v, a₀, u₀, normSq_apply, sub_re, sub_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]))
    (distCheck d v (by norm_num [d, v, b₀, u₀, normSq_apply, sub_re, sub_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]))
    ⟨-2, by simp [v]⟩).2.2.2

/-- With `α = -2` and tangent centers, the circle incidence of the fourth vertex forces the
otherwise unspecified radial parameter `β` to be `-2` as well. -/
example (β : ℝ) (hβ : β ≠ 0) (hβ₁ : β ≠ 1)
    (hD : dist (β • b₀) ((-2 : ℝ) • u₀) = dist 0 ((-2 : ℝ) • u₀)) : β = -2 := by
  let c : ℂ := (-2 : ℝ) • a₀
  let v : ℂ := (-2 : ℝ) • u₀
  have hc : c - 0 = (-2 : ℝ) • (a₀ - 0) := by simp [c]
  have hd : β • b₀ - 0 = β • (b₀ - 0) := by simp
  have frame := spiral_similarity_center frame₀ hc hd (by norm_num) hβ (by norm_num) hβ₁
  have distCheck (z c : ℂ) : normSq (z - c) = normSq (0 - c) → dist z c = dist 0 c := by
    rw [← Complex.sq_norm, ← Complex.sq_norm, ← dist_eq_norm, ← dist_eq_norm,
      sq_eq_sq₀ dist_nonneg dist_nonneg]
    exact id
  exact (frame.2.2.2 u₀ v
    (distCheck a₀ u₀ (by norm_num [a₀, u₀, normSq_apply, sub_re, sub_im]))
    (distCheck b₀ u₀ (by norm_num [b₀, u₀, normSq_apply, sub_re, sub_im]))
    (distCheck c v (by norm_num [c, v, a₀, u₀, normSq_apply, sub_re, sub_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul])) hD ⟨-2, by simp [v]⟩).1.symm
