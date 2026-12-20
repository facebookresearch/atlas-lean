/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.WheelCriticalGroup

namespace WheelCriticalGroupTest
open SimpleGraph.WheelCritical Matrix

-- Index by the rim, not by all vertices. The three-rim wheel is K₄, not a triangle.
noncomputable example : Critical 3 ≃+ ZMod 4 × ZMod 4 := oddEquiv (by decide) (by decide)
noncomputable example : Critical 4 ≃+ ZMod 3 × ZMod 15 := evenEquiv (by decide) (by decide)
noncomputable example : Critical 5 ≃+ ZMod 11 × ZMod 11 := oddEquiv (by decide) (by decide)
noncomputable example : Critical 6 ≃+ ZMod 8 × ZMod 40 := evenEquiv (by decide) (by decide)
example : Nat.card (Critical 3) = 16 := (cardinality (n := 3) (by decide)).trans (by decide)
example : Nat.card (Critical 6) = 320 := (cardinality (n := 6) (by decide)).trans (by decide)

private def oneChip {n : ℕ} (i : Fin n) : Fin n → ℤ := Pi.single i 1
private def fire : Fin 4 → ℤ := (3 : ℤ) • oneChip 0 - oneChip 3 - oneChip 1

-- The returned verdict concerns integer firing at the actual wheel Laplacian.
example : (reduced 4).col 0 = fire := column_eq (by decide) 0
example : equivalent fire 0 = true := by decide +kernel
example : ∃ z : Fin 4 → ℤ, (reduced 4) *ᵥ z = fire - 0 :=
  (equivalent_iff (by decide) _ _).mp (by decide +kernel)

-- Checking only mod 3 would miss this: three copies of chip 0 have residues (0,6).
example : equivalent ((3 : ℤ) • oneChip (0 : Fin 4)) 0 = false := by decide +kernel
example : equivalent ((15 : ℤ) • oneChip (0 : Fin 4)) 0 = true := by decide +kernel
example : evenEquiv (n := 4) (by decide) (by decide)
    (QuotientAddGroup.mk ((3 : ℤ) • oneChip 0)) = (0, 6) := by
  rw [evenEquiv_apply]; decide +kernel

-- Both factors have order four in the odd case. A single chip at 1 has coordinates (2,1).
example : oddEquiv (n := 3) (by decide) (by decide)
    (QuotientAddGroup.mk (oneChip 1)) = (2, 1) := by
  rw [oddEquiv_apply]; decide +kernel
example : equivalent ((4 : ℤ) • oneChip (1 : Fin 3)) 0 = true := by decide +kernel

-- With only two rim vertices the two cyclic neighbors coincide. The simple graph counts
-- their edge once, so this genuine firing column is rejected by the total residue function.
private def shortFire : Fin 2 → ℤ := (2 : ℤ) • oneChip 0 - oneChip 1
example : (reduced 2).col 0 = shortFire ∧ equivalent shortFire 0 = false := by
  constructor
  · funext i; revert i; decide +kernel
  · decide +kernel

end WheelCriticalGroupTest
