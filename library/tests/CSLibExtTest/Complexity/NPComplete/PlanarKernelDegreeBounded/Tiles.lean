/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PlanarKernelDegreeBounded.Tiles

open MetaMathlibExt.Complexity.NPComplete.PlanarKernelDegreeBounded.Tile

example : state 0 true false 25 = true ∧ state 0 true false 35 = false := by
  rw [(ports 0 true false).2.2.1, (ports 0 true false).2.2.2]
  decide

example : state 1 true false 35 = true ∧ state 2 true false 35 = false := by
  rw [(ports 1 true false).2.2.2, (ports 2 true false).2.2.2]
  decide

example {k : ℕ} {f : ℕ → Bool} (h : Gates k f) (h₀ : f 0 = true) (h₁ : f 1 = false) :
    f 25 = false ∧ f 35 = true := by
  have he := h.unique (x := false) (y := true) h₀ h₁
  rw [he 25 (by decide), he 35 (by decide), (ports k false true).2.2.1,
    (ports k false true).2.2.2]
  simp [east]
