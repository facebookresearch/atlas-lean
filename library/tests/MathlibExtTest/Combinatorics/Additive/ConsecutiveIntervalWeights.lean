/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Additive.ConsecutiveIntervalWeights

namespace MetaMathlibExt

-- With weights 1 and 2 modulo 5, all triples admit a block, even though not all pairs do.
-- Enumerate weights by adding one to each entry of a `Fin 2`-valued function.
set_option maxRecDepth 4096 in
example : ∀ x : Fin 3 → ZMod 5, ∃ s t : Fin 3, s ≤ t ∧ ∃ a : Fin 3 → Fin 2,
    ∑ i ∈ Finset.Icc s t, ((a i).val + 1 : ℕ) • x i = 0 := by
  decide

-- The all-ones pair witnesses that rounding 5 / 2 down does not suffice.
example : ¬ ∃ s t : Fin 2, s ≤ t ∧ ∃ a : Fin 2 → Fin 2,
    ∑ i ∈ Finset.Icc s t, ((a i).val + 1 : ℕ) • (1 : ZMod 5) = 0 := by
  decide

-- Client example using the public constant, with weights expressed as residues.
example (x : Fin 3 → ZMod 5) : ∃ s t : Fin 3, s ≤ t ∧ ∃ a : Fin 3 → ZMod 5,
    (∀ i ∈ Finset.Icc s t, a i ∈ (fun j : ℕ => (j : ZMod 5)) '' Set.Icc 1 2) ∧
    ∑ i ∈ Finset.Icc s t, a i • x i = 0 := by
  have h := (consecutive_interval_weights (n := 5) (r := 2) (by decide) (by decide) (by decide)).1
  have hceil : ⌈((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)⌉₊ = 3 := by
    rw [Nat.ceil_eq_iff (by decide : (3 : ℕ) ≠ 0)]
    norm_num
  rw [hceil] at h
  exact h.2 x

end MetaMathlibExt
