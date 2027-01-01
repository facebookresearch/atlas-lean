/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.ProductFormCompatibility

/-!
# Tests for product form on dilated simplices

A product-form family satisfies both compatibility relations and keeps product form after
rescaling, and a family on two species that is constant except at one state violates relation (b),
so it does not have product form.
-/

namespace DomainsTest.Biology.Dynamics.ProductFormCompatibility

open Domains.Biology.Dynamics.ProductFormCompatibility

-- The family `π_l(x) = ∏ i, 2 ^ x_i` has product form with `f_i(a) = 2 ^ a` and `Z_l = 1`.
theorem isProductForm_two :
    IsProductForm 1 (fun _ (x : Fin 3 → ℕ) => ∏ i, (2 : ℝ) ^ x i) := by
  rw [isProductForm_iff]
  exact ⟨fun _ a => 2 ^ a, fun _ _ => pow_pos two_pos _, fun _ => 1, fun _ _ => one_pos,
    fun _ _ _ _ => by simp⟩

-- Hence it satisfies relations (a) and (b).
example : CompatibilityA 1 (fun _ (x : Fin 3 → ℕ) => ∏ i, (2 : ℝ) ^ x i) ∧
    CompatibilityB 1 (fun _ (x : Fin 3 → ℕ) => ∏ i, (2 : ℝ) ^ x i) :=
  compatibility_of_isProductForm isProductForm_two

-- Multiplying each `π_l` by `l + 1` keeps product form.
example : IsProductForm 1 (fun l (x : Fin 3 → ℕ) => ((l : ℝ) + 1) * ∏ i, (2 : ℝ) ^ x i) :=
  (isProductForm_congr (c := fun l => (l : ℝ) + 1) (fun l _ => Nat.cast_add_one_pos l)
    (fun _ _ _ _ => rfl)).2 isProductForm_two

-- On two species, the family equal to `2` at `(1, 1)` and to `1` elsewhere violates relation (b)
-- at `i = 2`, with `x = (1, 1)`, `y = (1, 2)`, `z = (2, 0)`, `w = (3, 0)`, so it does not have
-- product form.
example : ¬ IsProductForm 1
    (fun _ (x : Fin 2 → ℕ) => if x 0 = 1 ∧ x 1 = 1 then (2 : ℝ) else 1) := by
  intro h
  have hB := (compatibility_of_isProductForm h).2
  rw [compatibilityB_iff] at hB
  have := hB 2 (by norm_num) 0 1 ![1, 1] ![1, 2] ![2, 0] ![3, 0]
    (by simp [Finset.Nat.mem_antidiagonalTuple]) (by simp [Finset.Nat.mem_antidiagonalTuple])
    (by simp [Finset.Nat.mem_antidiagonalTuple]) (by simp [Finset.Nat.mem_antidiagonalTuple])
    rfl rfl
  simp at this

end DomainsTest.Biology.Dynamics.ProductFormCompatibility
