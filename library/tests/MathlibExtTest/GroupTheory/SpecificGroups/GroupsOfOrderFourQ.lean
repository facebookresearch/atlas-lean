/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.SpecificGroups.GroupsOfOrderFourQ
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for the orders and commutativity of the groups of order $4q$

An abelian listed group is not isomorphic to a nonabelian one, the semidirect product with the
inversion action of $C_4$ is finite, and for $q = 5$ and $z = 2$ the group
$C_5 \rtimes_{\varphi_3} C_4$ exists, has $20$ elements and is nonabelian.
-/

open MathlibExt.GroupTheory.GroupsOfOrderFourQ

namespace MathlibExtTest.GroupTheory.SpecificGroups.GroupsOfOrderFourQ

variable {q : ℕ} (hq : q.Prime) (hq3 : 3 < q)
  (φ₁ : Multiplicative (ZMod 4) →* MulAut (Multiplicative (ZMod q)))
  (hφ₁ : ∀ x, φ₁ (Multiplicative.ofAdd 1) x = x⁻¹)
  (φ₂ : Multiplicative (ZMod 2 × ZMod 2) →* MulAut (Multiplicative (ZMod q)))
  (hφ₂ : ∀ x, φ₂ (Multiplicative.ofAdd (1, 0)) x = x⁻¹ ∧
    φ₂ (Multiplicative.ofAdd (0, 1)) x = x⁻¹)
include hq hq3 hφ₁ hφ₂

-- The abelian group `C_q × C_4` is not isomorphic to the nonabelian `C_q ⋊[φ₁] C_4`.
example : IsEmpty (Multiplicative (ZMod q) × Multiplicative (ZMod 4) ≃*
    Multiplicative (ZMod q) ⋊[φ₁] Multiplicative (ZMod 4)) := by
  obtain ⟨-, -, -, -, hA, -, hS, -⟩ := card_eq_four_mul_and_isMulCommutative hq hq3 φ₁ hφ₁ φ₂ hφ₂
  exact ⟨fun e ↦ hS (e.isMulCommutative.mp hA)⟩

-- The semidirect product `C_q ⋊[φ₁] C_4` is finite, with `4 * q` elements.
example : Finite (Multiplicative (ZMod q) ⋊[φ₁] Multiplicative (ZMod 4)) := by
  obtain ⟨-, -, h, -⟩ := card_eq_four_mul_and_isMulCommutative hq hq3 φ₁ hφ₁ φ₂ hφ₂
  exact Nat.finite_of_card_ne_zero (by rw [h]; exact Nat.mul_ne_zero four_ne_zero hq.ne_zero)

omit hq hq3 hφ₁ hφ₂ in
-- For `q = 5` and `z = 2`, the action `φ₃` exists and `C_5 ⋊[φ₃] C_4` is nonabelian of order 20.
example : ∃ φ₃ : Multiplicative (ZMod 4) →* MulAut (Multiplicative (ZMod 5)),
    Nat.card (Multiplicative (ZMod 5) ⋊[φ₃] Multiplicative (ZMod 4)) = 20 ∧
      ¬IsMulCommutative (Multiplicative (ZMod 5) ⋊[φ₃] Multiplicative (ZMod 4)) := by
  obtain ⟨⟨φ₁, hφ₁⟩, ⟨φ₂, hφ₂⟩, h₃⟩ := exists_inversion_and_zpow_actions (q := 5)
  obtain ⟨φ₃, hφ₃⟩ := h₃ 2 (by decide)
  exact ⟨φ₃, (card_eq_four_mul_and_isMulCommutative (by norm_num) (by norm_num) φ₁ hφ₁ φ₂
    hφ₂).2.2.2.2.2.2.2.2 2 (by decide) φ₃ hφ₃⟩

end MathlibExtTest.GroupTheory.SpecificGroups.GroupsOfOrderFourQ
