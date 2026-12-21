/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZeckendorfNewInformationZone

open MetaMathlibExt

-- For shift 2, the exact sets of zero-based levels in orders 2, 3, 4 and 5 are
-- ∅, {0}, {1, 2} and {3, 4}, respectively. Compute both tower cutoffs on every
-- admissible prefix through digit 6, including the prefixes in the small towers.
example {x : ℕ → Bool} (hx : x ∈ zeckAdic) :
    x ∉ zeckNIZ 2 2 ∧
      (x ∈ zeckNIZ 2 3 ↔ zeckAdicPrefixValue 3 x = 0) ∧
      (x ∈ zeckNIZ 2 4 ↔ zeckAdicPrefixValue 4 x = 1 ∨ zeckAdicPrefixValue 4 x = 2) ∧
      (x ∈ zeckNIZ 2 5 ↔ zeckAdicPrefixValue 5 x = 3 ∨ zeckAdicPrefixValue 5 x = 4) := by
  have hn := (mem_zeckAdic_iff.mp hx).2.2
  have h₂₃ := hn 2 (by decide)
  have h₃₄ := hn 3 (by decide)
  have h₄₅ := hn 4 (by decide)
  have h₅₆ := hn 5 (by decide)
  simp only [mem_zeckNIZ_iff_prefix_values,
    show (2 : ℕ) - 1 = 1 by decide, show (3 : ℕ) - 1 = 2 by decide,
    show (4 : ℕ) - 1 = 3 by decide, show (5 : ℕ) - 1 = 4 by decide,
    zeckAdicPrefixValue_succ 4 x, zeckAdicPrefixValue_succ 3 x,
    zeckAdicPrefixValue_succ 2 x, zeckAdicPrefixValue_succ 1 x,
    zeckAdicPrefixValue_succ 0 x, zeckAdicPrefixValue_zero]
  cases h₂ : x 2 <;> cases h₃ : x 3 <;> cases h₄ : x 4 <;> cases h₅ : x 5 <;> cases h₆ : x 6 <;>
    simp [h₂, h₃, h₄, h₅, h₆] at h₂₃ h₃₄ h₄₅ h₅₆ ⊢ <;> decide

-- The public theorem with the least possible ℓ and shift, on the all-zero word.
example : (fun _ : ℕ => false) ∈ zeckNIZ 1 2 := by
  have h := zeckNIZ_levels (ℓ := 2) (r := 1) (x := fun _ => false)
    le_rfl (by decide) (by decide) (mem_zeckAdic_iff.mpr ⟨rfl, rfl, fun _ _ _ => rfl⟩)
  apply h.2.1.mpr
  rw [zeckAdicPrefixValue_succ 1, zeckAdicPrefixValue_succ 0, zeckAdicPrefixValue_zero]
  decide
