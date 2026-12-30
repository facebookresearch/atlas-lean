/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefullSums.ProductFibers

/-!
# Swapping the two supports does not double the bound
-/

open MathlibExt.NumberTheory.SquarefullSums

open Finset

example {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ∑ z ∈ ({({p}, {q}), ({q}, {p})} : Finset (Finset ℕ × Finset ℕ)),
      weight z.1 * weight z.2 ≤ (↑(p * q) : ℝ)⁻¹ := by
  refine (pairs_le_reciprocals ?_).trans_eq ?_
  · simp only [mem_insert, mem_singleton]
    rintro _ (rfl | rfl) r hr <;> simp only [mem_union, mem_singleton] at hr <;>
      rcases hr with rfl | rfl <;> assumption
  · simp [pairValue, mul_comm p q]
