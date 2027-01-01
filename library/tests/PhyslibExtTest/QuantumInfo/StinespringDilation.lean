/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.QuantumInfo.StinespringDilation

/-! # Tests for the finite-dimensional Stinespring dilation -/

namespace PhyslibExtTest.QuantumInfo.StinespringDilation

open PhyslibExt.QuantumInfo.Channels MathlibExt.LinearAlgebra.Matrix.PartialTrace

-- The dilating isometry makes `V * Vᴴ` a projection, and the channel sends `1` to its partial
-- trace.
example (Φ : CPTPMap (Fin 2) (Fin 3)) :
    ∃ (ε : Type) (_ : Fintype ε) (V : Matrix (Fin 3 × ε) (Fin 2) ℂ),
      V * V.conjTranspose * (V * V.conjTranspose) = V * V.conjTranspose ∧
        Φ.map 1 = partialTraceRight (V * V.conjTranspose) := by
  obtain ⟨ε, hε, -, V, hV, hΦ⟩ := exists_stinespring_dilation Φ
  refine ⟨ε, hε, V, ?_, by simpa using hΦ 1⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc V.conjTranspose, hV, Matrix.one_mul]

end PhyslibExtTest.QuantumInfo.StinespringDilation
