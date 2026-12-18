/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.SimpleSpectrumPerturbation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

open Module Module.End LinearMap

private abbrev E := Fin 2 → ℂ

-- A nonzero square-zero Jordan block, on the plane with the product (supremum) norm.
private def J : End ℂ E where
  toFun x := ![x 1, 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp

example : J ≠ 0 ∧ J ^ 2 = 0 := by
  constructor
  · intro h; exact one_ne_zero (α := ℂ) (congrArg (fun T : End ℂ E => T ![0, 1] 0) h)
  · ext x i; fin_cases i <;> rfl

-- Perturb even this defective block by an arbitrarily small amount to split its double zero root.
example (ε : ℝ) (hε : 0 < ε) : ∃ S : End ℂ E,
    0 < ‖LinearMap.toContinuousLinearMap (J - S)‖ ∧ ‖LinearMap.toContinuousLinearMap (J - S)‖ < ε ∧
      ∃ a b : ℂ, a ≠ b ∧ S.HasEigenvalue a ∧ S.HasEigenvalue b := by
  obtain ⟨S, hp, hsmall, e, μ, hinj, he⟩ := J.exists_simple_spectrum_approx hε
  have hn : finrank ℂ E = 2 := finrank_fin_fun ℂ
  let i : Fin (finrank ℂ E) := ⟨0, by omega⟩
  let j : Fin (finrank ℂ E) := ⟨1, by omega⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; contradiction
  exact ⟨S, hp, hsmall, μ i, μ j, hinj.ne hij,
    hasEigenvalue_of_hasEigenvector (he i), hasEigenvalue_of_hasEigenvector (he j)⟩

-- Even an operator on a line, which is already diagonalizable, gets a different approximant.
example {ε : ℝ} (hε : 0 < ε) : ∃ S : End ℂ ℂ, S ≠ 1 ∧
    ‖LinearMap.toContinuousLinearMap (1 - S)‖ < ε := by
  obtain ⟨S, hp, hsmall, _⟩ := (1 : End ℂ ℂ).exists_simple_spectrum_approx hε
  refine ⟨S, ?_, hsmall⟩
  rintro rfl; simp at hp
