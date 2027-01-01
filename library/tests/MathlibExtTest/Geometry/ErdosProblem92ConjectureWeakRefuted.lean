/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.ErdosProblem92ConjectureWeakRefuted

/-! # Tests for the weak form of Erdős Problem 92 -/

open Asymptotics Filter MathlibExt.Geometry.ErdosProblem92Wanted

-- Neither form of the problem holds.
example : disprovedForm := ⟨conjectureWeak_refuted, conjectureStrong_refuted⟩

-- Every exponent tending to zero is exceeded at some size.
example (o : ℕ → ℝ) (ho : o =o[atTop] (1 : ℕ → ℝ)) : ∃ n : ℕ, (n : ℝ) ^ o n < f n := by
  by_contra! h
  exact conjectureWeak_refuted ⟨o, ho, h⟩

-- Each end of a unit segment sees the other.
example : 1 ≤ f 2 := by
  classical
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hne : 0 ≠ e := by simp [e, eq_comm]
  have h := attained {0, e} (by simp) 1 1 fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.card_pos.mpr ⟨e, by simp [hne.symm, e]⟩
    · obtain rfl := Finset.mem_singleton.mp hx
      exact Finset.card_pos.mpr ⟨0, by simp [hne, e]⟩
  rwa [Finset.card_pair hne] at h

#print axioms MathlibExt.Geometry.ErdosProblem92Wanted.conjectureWeak_refuted
