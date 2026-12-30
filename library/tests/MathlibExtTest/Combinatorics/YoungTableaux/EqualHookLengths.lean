/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.YoungTableaux.EqualHookLengths

open MathlibExt.Combinatorics.YoungTableaux.HookLength

-- Hook lengths do not determine a diagram up to transposition, for any large number of cells.
example : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ μ ν : YoungDiagram, μ.card = n ∧ ν.card = n ∧ ν ≠ μ ∧
    ν ≠ μ.transpose ∧ μ.cells.val.map (hookLength μ) = ν.cells.val.map (hookLength ν) := by
  obtain ⟨n₀, h⟩ := YoungDiagram.exists_injective_map_hookLength_eq 3
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨μ, hinj, hcard, hhook⟩ := h n hn
  by_cases h₁ : μ 1 = (μ 0).transpose
  · exact ⟨μ 0, μ 2, hcard 0, hcard 2, hinj.ne (by decide),
      fun h₂ => hinj.ne (by decide : (2 : Fin 3) ≠ 1) (h₂.trans h₁.symm), hhook 0 2⟩
  · exact ⟨μ 0, μ 1, hcard 0, hcard 1, hinj.ne (by decide), h₁, hhook 0 1⟩
