/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PeriodicStabilizer.Boundary

/-! Two alternating turns of a balanced two-dart boundary must both be units. -/

open Equiv Equiv.Perm Monoid MathlibExt.GroupTheory.PeriodicStabilizer

example {K : Bool → Type} [∀ i, Group (K i)] (p w : Bool → CoprodI K)
    (h : Boundary (factor K) Finset.univ (swap false true) id p w) :
    w false = 1 ∧ w true = 1 := by
  have c : Circuit (swap false true) false [true] :=
    ⟨by decide, swap_apply_left _ _, swap_apply_right _ _⟩
  have e := c.product (h.balanced false (Finset.mem_univ _))
  obtain ⟨i, _, hi⟩ := h.unit
  cases i <;> simp_all
