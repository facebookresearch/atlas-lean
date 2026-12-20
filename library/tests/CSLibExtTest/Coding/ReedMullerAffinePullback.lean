/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.ReedMullerAffinePullback
import Mathlib.Algebra.Field.ZMod

/-! # Tests of shifted, rank-deficient affine pullback -/

namespace Cslib.CodingTheory.ReedMullerAffinePullbackTests

open ReedMuller MvPolynomial Matrix

private abbrev F := ZMod 3
private abbrev V := Fin 2 → F
private abbrev W := Fin 3 → F

-- This map ignores the second input coordinate: (u,v) ↦ (u+1,u,0).
private def M : Matrix (Fin 3) (Fin 2) F := !![1, 0; 1, 0; 0, 0]
private noncomputable def A : V →ᵃ[F] W :=
  (Matrix.toLin' M).toAffineMap + AffineMap.const F V ![1, 0, 0]

-- A nonconstant quadratic becomes the constant polynomial 1, not merely a table equal to 1.
example : affinePullback A ((X 0 - X 1) ^ 2) = 1 := by
  simp [affinePullback, A, M, Fin.sum_univ_two]

-- At (2,1), the shifted first coordinate wraps to zero in the ternary field.
example : eval (![2, 1] : V) (affinePullback A (X 0)) = 0 := by
  rw [eval_affinePullback, eval_X]
  decide

-- Pullback of every word, not just the displayed polynomial example.
example {d : ℕ} {w : W → F} (hw : w ∈ code F (Fin 3) d) : w ∘ A ∈ code F (Fin 2) d :=
  comp_affineMap_mem_code hw A

end Cslib.CodingTheory.ReedMullerAffinePullbackTests
