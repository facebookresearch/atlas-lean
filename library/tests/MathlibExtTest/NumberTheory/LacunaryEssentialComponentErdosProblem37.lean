/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LacunaryEssentialComponentErdosProblem37

/-!
# Tests for the absence of lacunary essential components
-/

open MathlibExt.NumberTheory.LacunaryEssentialComponentErdosProblem37Wanted

open scoped Pointwise Classical in
example : ∃ B : Set ℕ, 0 < schnirelmannDensity B ∧ schnirelmannDensity B < 1 ∧
    schnirelmannDensity (insert 0 (Set.range fun n : ℕ ↦ 2 ^ n) + insert 0 B) ≤
      schnirelmannDensity B := by
  have hlacunary : IsLacunarySet (Set.range fun n : ℕ ↦ 2 ^ n) := by
    refine ⟨_, fun n ↦ pow_pos (by decide) n, ⟨2, by norm_num, ?_⟩, rfl⟩
    intro n
    push_cast
    rw [pow_succ, mul_comm]
  have h : ¬ IsEssentialComponent (Set.range fun n : ℕ ↦ 2 ^ n) :=
    fun hessential ↦ lacunaryEssentialComponentExists_refuted ⟨_, hlacunary, hessential⟩
  simp only [IsEssentialComponent, not_forall, not_lt] at h
  obtain ⟨B, hpos, hlt, hsum⟩ := h
  exact ⟨B, hpos, hlt, hsum⟩
