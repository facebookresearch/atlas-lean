/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Order.DicksonAnchoredFrontier

/-! # Slice minima need not be global minima -/

namespace MathlibExtTest.DicksonAnchoredFrontier

open DicksonFrontier

-- At anchor 2 on the number line, 1 is minimal in its own slice but dominated by 0 globally.
example : (fun _ : Unit => 1) ∈ candidates Set.univ (fun _ => 2) ∧
    ¬ Minimal (· ∈ (Set.univ : Set (Unit → ℕ))) (fun _ => 1) := by
  constructor
  · right
    refine ⟨(), by decide, ⟨⟨trivial, rfl⟩, ?_⟩⟩
    intro r hr _ j
    cases j
    exact hr.2.ge
  · intro h
    have he := h.eq_of_le (y := fun _ => 0) (by trivial) (fun _ => Nat.zero_le 1)
    exact (by decide : (0 : ℕ) ≠ 1) (congrFun he ())

-- At the origin no other minimal point survives, even in an infinite input set.
example {S : Set (ℕ × ℕ)} (h : (0,0) ∈ S) : {p | Minimal (· ∈ S) p}.ncard ≤ 1 :=
  ((sharp_planar_bound (0,0)).1 S h).2

-- The bound is achieved with nontrivial values on both axes.
example : ∃ S : Set (ℕ × ℕ), (2,4) ∈ S ∧ {p | Minimal (· ∈ S) p}.ncard = 7 :=
  (sharp_planar_bound (2,4)).2

-- When the index type is empty there are no lower slices.
example (S : Set (Fin 0 → ℕ)) (q : Fin 0 → ℕ) : candidates S q = {q} := by
  ext p
  simp [candidates]

end MathlibExtTest.DicksonAnchoredFrontier
