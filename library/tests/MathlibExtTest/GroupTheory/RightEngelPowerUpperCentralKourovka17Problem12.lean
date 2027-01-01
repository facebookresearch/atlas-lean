/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.RightEngelPowerUpperCentralKourovka17Problem12
import Mathlib.GroupTheory.SpecificGroups.Dihedral

namespace MathlibExtTest.GroupTheory.RightEngelPowerUpperCentralKourovka17Problem12

open MathlibExt.GroupTheory.RightEngelPowerUpperCentralKourovka17Problem12Wanted
open Subgroup
open scoped commutatorElement

-- Only the identity is a right 0-Engel element.
example {G : Type*} [Group G] (a : G) : IsRightEngel 0 a ↔ a = 1 :=
  ⟨fun h => h 1, fun h _ => h⟩

-- The right 1-Engel elements are the central ones.
example {G : Type*} [Group G] (a : G) : IsRightEngel 1 a ↔ a ∈ center G := by
  simp only [IsRightEngel, Function.iterate_one, mem_center_iff]
  refine forall_congr' fun x => ?_
  rw [mul_assoc, ← mul_inv_rev, inv_mul_eq_one]

-- In the dihedral group of order 8, the quarter turn is right 2-Engel, but not right 1-Engel.
example : IsRightEngel 2 (DihedralGroup.r 1 : DihedralGroup 4) := by
  unfold IsRightEngel
  decide

example : ¬ IsRightEngel 1 (DihedralGroup.r 1 : DihedralGroup 4) := by
  unfold IsRightEngel
  decide

-- The elements of the `k`-th term of the upper central series are right `k`-Engel, so the theorem
-- is a converse up to powers.
example {G : Type*} [Group G] (k : ℕ) (a : G) (ha : a ∈ upperCentralSeries G k) :
    IsRightEngel k a := by
  intro x
  induction k generalizing a with
  | zero => exact ha
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    have h := mem_upperCentralSeries_succ_iff.mp (inv_mem ha) x⁻¹
    simpa [commutatorElement_def] using h

-- If the elements of `H` have roots of all orders in `H`, then `H` itself lies in `ζ_{c(n)}(G)`.
example : ∃ c : ℕ → ℕ, ∀ (n : ℕ) (G : Type) [Group G] [Group.IsNilpotent G] (H : Subgroup G),
    H.Normal → (∀ a ∈ H, IsRightEngel n a) → (∀ m, 0 < m → ∀ x ∈ H, ∃ y ∈ H, x = y ^ m) →
      H ≤ upperCentralSeries G (c n) := by
  obtain ⟨e, c, he, h⟩ := rightEngelPowerUpperCentral_holds
  refine ⟨c, fun n G _ _ H hn hH hroot x hx => ?_⟩
  exact h n G H hn hH (subset_closure (hroot (e n) (he n) x hx))

end MathlibExtTest.GroupTheory.RightEngelPowerUpperCentralKourovka17Problem12
