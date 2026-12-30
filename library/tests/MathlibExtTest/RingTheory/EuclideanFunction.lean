/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.EuclideanFunction
import Mathlib.Algebra.EuclideanDomain.Int

open MathlibExt.RingTheory

-- The absolute value witnesses the classical Euclidean property of the integers.
example : ∃ d : {a : ℤ // a ≠ 0} → ℕ, IsEuclideanFunction d := by
  refine ⟨fun a => a.val.natAbs, ?_, ?_⟩
  · intro a b ha hb
    exact Int.natAbs_le_of_dvd_ne_zero ⟨b, rfl⟩ (mul_ne_zero ha hb)
  · intro x b hb
    exact ⟨x / b, x % b, (Int.mul_ediv_add_emod x b).symm, fun _ => EuclideanDomain.mod_lt x hb⟩

-- Multiplication by -1 cannot lower the value at -1.
example : ¬ IsEuclideanFunction (R := ℤ) (fun a => if a.val = -1 then 2 else a.val.natAbs) := by
  intro h
  exact absurd (h.1 (-1) (-1) (by decide) (by decide)) (by decide)

-- A constant function is monotone, but 1 has no exact quotient by 2.
example : ¬ IsEuclideanFunction (R := ℤ) (fun _ => 0) := by
  intro h
  obtain ⟨q, r, hx, hr⟩ := h.2 1 2 (by decide)
  exact Nat.not_lt_zero _ (hr (by omega))
