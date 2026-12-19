/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.NormNum
import MathlibExt.Geometry.MonochromaticRectanglesAllAreas

open MathlibExt.Geometry.MonochromaticRectanglesAllAreasErdosProblem189Wanted

noncomputable section

private def a : ℂ := 0
private def b : ℂ := ⟨1, 1⟩
private def c : ℂ := ⟨1 / 2, 3 / 2⟩
private def d : ℂ := ⟨-1 / 2, 1 / 2⟩

-- These four points form a rotated unit-area rectangle, with edges (1, 1) and (-1/2, 1/2).
example : IsRectangleOfArea (Complex.orthonormalBasisOneI.repr a)
    (Complex.orthonormalBasisOneI.repr b) (Complex.orthonormalBasisOneI.repr c)
    (Complex.orthonormalBasisOneI.repr d) 1 := by
  let e := Complex.orthonormalBasisOneI.repr
  have hsum : b + d = c := by
    apply Complex.ext <;> norm_num [b, c, d, Complex.add_re, Complex.add_im]
  have hperp : inner ℝ (e b) (e d) = 0 := by
    rw [e.inner_map_map, Complex.inner]
    norm_num [b, d, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  have harea : ‖e b‖ * ‖e d‖ = 1 := by
    apply (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one).mp
    rw [mul_pow, e.norm_map, e.norm_map, Complex.sq_norm, Complex.sq_norm]
    norm_num [b, d, Complex.normSq_apply]
  have hadd : e b + e d = e c := by rw [← map_add, hsum]
  simpa only [a, map_zero, zero_add, hadd] using isRectangleOfArea_add (e a) (e b) (e d) hperp harea

private def scaledSquare (z : ℂ) : ℂ := (↑(3 / 2 : ℝ) : ℂ) * z ^ 2

-- Compute two floor pairs before taking residues, including a negative nonintegral coordinate.
-- The colours of b and d then differ: (0, 3) and (0, 4).
example : (⌊(scaledSquare b).re⌋ % 5, ⌊(scaledSquare b).im⌋ % 5) = ((0, 3) : ℤ × ℤ) ∧
    (⌊(scaledSquare d).re⌋ % 5, ⌊(scaledSquare d).im⌋ % 5) = ((0, 4) : ℤ × ℤ) := by
  have hbRe : ⌊(scaledSquare b).re⌋ = 0 := by
    rw [Int.floor_eq_iff]
    norm_num [scaledSquare, b, pow_two, Complex.mul_re, Complex.mul_im]
  have hbIm : ⌊(scaledSquare b).im⌋ = 3 := by
    rw [Int.floor_eq_iff]
    norm_num [scaledSquare, b, pow_two, Complex.mul_re, Complex.mul_im]
  have hdRe : ⌊(scaledSquare d).re⌋ = 0 := by
    rw [Int.floor_eq_iff]
    norm_num [scaledSquare, d, pow_two, Complex.mul_re, Complex.mul_im]
  have hdIm : ⌊(scaledSquare d).im⌋ = -1 := by
    rw [Int.floor_eq_iff]
    norm_num [scaledSquare, d, pow_two, Complex.mul_re, Complex.mul_im]
  rw [hbRe, hbIm, hdRe, hdIm]
  decide

example (h : colourClassContainsRectanglesOfEveryArea) : False :=
  colourClassContainsRectanglesOfEveryArea_refuted h

-- Kovač's colouring at `1`, `i` and `1 + i`, where `(3 / 10) z ^ 2` is `3 / 10`, `-3 / 10` (with
-- fractional part `7 / 10`) and `(3 / 5) i`; the imaginary part `3 / 5` is the closed end of the
-- fifth `[3 / 5, 4 / 5)`.
example : kovacSquareMapColouring 1 = (1, 0) := by
  rw [kovacSquareMapColouring_eq_iff]
  have hre : ((3 / 10 : ℂ) * 1 ^ 2).re = 3 / 10 := by norm_num
  have him : ((3 / 10 : ℂ) * 1 ^ 2).im = 0 := by norm_num
  have hfract : Int.fract (3 / 10 : ℝ) = 3 / 10 := Int.fract_eq_self.2 ⟨by norm_num, by norm_num⟩
  rw [hre, him, hfract]
  norm_num

example : kovacSquareMapColouring Complex.I = (3, 0) := by
  rw [kovacSquareMapColouring_eq_iff]
  have hre : ((3 / 10 : ℂ) * Complex.I ^ 2).re = -3 / 10 := by norm_num
  have him : ((3 / 10 : ℂ) * Complex.I ^ 2).im = 0 := by norm_num
  have hfract : Int.fract (-3 / 10 : ℝ) = 7 / 10 :=
    Int.fract_eq_iff.2 ⟨by norm_num, by norm_num, -1, by norm_num⟩
  rw [hre, him, hfract]
  norm_num

example : kovacSquareMapColouring (1 + Complex.I) = (0, 3) := by
  rw [kovacSquareMapColouring_eq_iff]
  have hre : ((3 / 10 : ℂ) * (1 + Complex.I) ^ 2).re = 0 := by
    norm_num [pow_two, Complex.mul_re, Complex.mul_im]
  have him : ((3 / 10 : ℂ) * (1 + Complex.I) ^ 2).im = 3 / 5 := by
    norm_num [pow_two, Complex.mul_re, Complex.mul_im]
  have hfract : Int.fract (3 / 5 : ℝ) = 3 / 5 := Int.fract_eq_self.2 ⟨by norm_num, by norm_num⟩
  rw [hre, him, hfract]
  norm_num
