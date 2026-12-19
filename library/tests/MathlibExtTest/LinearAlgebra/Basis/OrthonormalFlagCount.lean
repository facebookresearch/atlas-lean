/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Basis.OrthonormalFlagCount

open Module Submodule InnerProductSpace

namespace MathlibExtTest.LinearAlgebra.Basis.OrthonormalFlagCount

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- Two independent vectors specify a line inside a plane; four ordered frames give that flag.
example (v : Fin 2 → E) (hv : LinearIndependent ℝ v) :
    Nat.card {w : Fin 2 → E // Orthonormal ℝ w ∧ ∀ j,
      span ℝ (w '' Set.Iic j) = span ℝ (v '' Set.Iic j)} = 4 := by
  simpa using card_orthonormal_frames_same_flag v hv

-- The count applies to an orthonormal reference family without a separate independence assumption.
example {m : ℕ} (e : Fin m → E) (he : Orthonormal ℝ e) :
    Nat.card {w : Fin m → E // Orthonormal ℝ w ∧ ∀ j,
      span ℝ (w '' Set.Iic j) = span ℝ (e '' Set.Iic j)} = 2 ^ m :=
  card_orthonormal_frames_same_flag e he.linearIndependent

end MathlibExtTest.LinearAlgebra.Basis.OrthonormalFlagCount
