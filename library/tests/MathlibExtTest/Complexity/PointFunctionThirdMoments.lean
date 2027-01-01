/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PointFunctionThirdMoments
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (a : BoolCube 3) :
    let f := fun x : BoolCube 3 => if x = a then (-1 : ℝ) else 1
    (𝔼 x, (∑ i : Fin 3, if f (flipCoord x i) ≠ f x then (1 : ℝ) else 0)^3) -
      (∑ S : Finset (Fin 3), (S.card : ℝ)^3 * boolFourierCoeff 3 f S^2) = 3 / 8 := by
  simpa using (point_function_third_moments a).2.2.1.trans (by norm_num)

-- The two ordinary third moments separately at `n = 3`: `15/4` and `27/8`.
example (a : BoolCube 3) :
    let f := fun x : BoolCube 3 => if x = a then (-1 : ℝ) else 1
    (𝔼 x, (∑ i : Fin 3, if f (flipCoord x i) ≠ f x then (1 : ℝ) else 0)^3) = 15 / 4 ∧
      (∑ S : Finset (Fin 3), (S.card : ℝ)^3 * boolFourierCoeff 3 f S^2) = 27 / 8 := by
  obtain ⟨hl, hs, -⟩ := point_function_third_moments a
  exact ⟨hl.trans (by norm_num), hs.trans (by norm_num)⟩

-- At `n = 0` both moments vanish.
example (a : BoolCube 0) :
    let f := fun x : BoolCube 0 => if x = a then (-1 : ℝ) else 1
    (𝔼 x, (∑ i : Fin 0, if f (flipCoord x i) ≠ f x then (1 : ℝ) else 0)^3) = 0 ∧
      (∑ S : Finset (Fin 0), (S.card : ℝ)^3 * boolFourierCoeff 0 f S^2) = 0 := by
  obtain ⟨hl, hs, -⟩ := point_function_third_moments a
  exact ⟨hl.trans (by norm_num), hs.trans (by norm_num)⟩

-- At `n = 2`, the last equality case, both moments equal `5/2`.
example (a : BoolCube 2) :
    let f := fun x : BoolCube 2 => if x = a then (-1 : ℝ) else 1
    (𝔼 x, (∑ i : Fin 2, if f (flipCoord x i) ≠ f x then (1 : ℝ) else 0)^3) = 5 / 2 ∧
      (∑ S : Finset (Fin 2), (S.card : ℝ)^3 * boolFourierCoeff 2 f S^2) = 5 / 2 := by
  obtain ⟨hl, hs, -⟩ := point_function_third_moments a
  exact ⟨hl.trans (by norm_num), hs.trans (by norm_num)⟩
