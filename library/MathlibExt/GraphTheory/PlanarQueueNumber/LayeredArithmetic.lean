/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.SplitIfs

/-! # Arithmetic for ordering vertices by layer and coloring four kinds of edge -/

namespace PlanarQueueNumber

-- Ranks smaller than $b$ pack into a natural number in layer-major order.
public theorem packed_lt {b l m i j : ℕ} (hi : i < b) (hj : j < b) :
    l * b + i < m * b + j ↔ l < m ∨ l = m ∧ i < j := by
  have step (x y r : ℕ) (hr : r < b) (hxy : x < y) : x * b + r < y * b := by
    have h := Nat.mul_le_mul_right b hxy
    rw [Nat.succ_mul] at h
    omega
  rcases lt_trichotomy l m with h | rfl | h
  · have hh := step l m i hi h
    omega
  · omega
  · have hh := step m l j hj h
    omega

/-- **Queue blocks for a layered partition.** The last queue is for same-part edges; the other
three blocks separate same-layer, forward and backward edges. The endpoints must be supplied in
layout order. -/
@[expose] public def blockColor (k l m i j c : ℕ) : ℕ :=
  if i = j then 3 * k else if l = m then c else if i < j then k + c else 2 * k + c

-- A projected edge color below $k$ gives an edge color below $3k+1$; no projection is needed for
-- edges inside a part.
public theorem blockColor_lt {k l m i j c : ℕ} (hc : i ≠ j → c < k) :
    blockColor k l m i j c < 3 * k + 1 := by
  unfold blockColor
  split_ifs <;> omega

/-- **Separation of nested edges by queue blocks.** Nested edges in a layer-major order have
different block colors when nested projections have different colors, each edge spans at most one
layer, and the ranks order each layer. -/
public theorem blockColor_ne {k l₁ l₂ l₃ l₄ r₁ r₂ r₃ r₄ c d : ℕ}
    (h₁₂ : l₁ < l₂ ∨ l₁ = l₂ ∧ r₁ < r₂) (h₂₃ : l₂ < l₃ ∨ l₂ = l₃ ∧ r₂ < r₃)
    (h₃₄ : l₃ < l₄ ∨ l₃ = l₄ ∧ r₃ < r₄) (h₁₄ : l₄ ≤ l₁ + 1) (hspan : l₃ ≤ l₂ + 1)
    (hc : r₁ ≠ r₄ → c < k) (hd : r₂ ≠ r₃ → d < k)
    (hf : r₁ < r₂ → r₂ < r₃ → r₃ < r₄ → c ≠ d)
    (hr : r₃ < r₄ → r₄ < r₁ → r₁ < r₂ → c ≠ d) :
    blockColor k l₁ l₄ r₁ r₄ c ≠ blockColor k l₂ l₃ r₂ r₃ d := by
  unfold blockColor
  split_ifs <;> omega

end PlanarQueueNumber
