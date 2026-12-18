/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.LiouvilleArnold

open MathlibExt.Geometry.LiouvilleArnoldWanted.Geometry.LiouvilleArnold

-- The coordinate `pᵢ` is coordinate number `i`, and `qᵢ` is coordinate number `n + i`.
example : (idxP (2 : Fin 3)).val = 2 ∧ (idxQ (2 : Fin 3)).val = 5 :=
  ⟨rfl, rfl⟩

-- The Poisson bracket of a function with itself vanishes.
example {n : ℕ} (F : E n → ℝ) (x : E n) : poissonBracket F F x = 0 := by
  simp [poissonBracket, mul_comm]

-- A joint level set is cut out by the given values.
example {n : ℕ} (F : Fin n → E n → ℝ) (c : Fin n → ℝ) (x : E n) :
    x ∈ levelSet F c ↔ ∀ i, F i x = c i :=
  Iff.rfl
