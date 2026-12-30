/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.LWECandidateResidual
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! # Tests for the residual spread of an LWE secret candidate -/

open Cslib.Crypto.PublicKey.Assumptions.RestrictedSecret
open scoped Matrix

namespace CSLibExtTest.ComputerScience.LWECandidateResidual

/-- For the true secret the residuals of the samples `(A, A *ᵥ s + e)` are the errors `e`. -/
example {n m q : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod q)) (s : Fin n → ZMod q)
    (e : Fin m → ZMod q) : candidateResidual A (A *ᵥ s + e) s = e := by
  funext i
  rw [candidateResidual_apply, Pi.add_apply, Matrix.mulVec]
  ring

/-- A one-row example modulo `7`: `5 - 3 * 2 = -1 = 6`. -/
example : candidateResidual (!![3] : Matrix (Fin 1) (Fin 1) (ZMod 7)) ![5] ![2] = ![6] := by
  funext i
  fin_cases i
  rw [candidateResidual_apply]
  decide

/-- The residual spread of `0` and `2` is `√2`. -/
example : residualSpread ![(0 : ℤ), 2] = Real.sqrt 2 := by
  rw [residualSpread_eq]
  norm_num [Fin.sum_univ_two]

end CSLibExtTest.ComputerScience.LWECandidateResidual
