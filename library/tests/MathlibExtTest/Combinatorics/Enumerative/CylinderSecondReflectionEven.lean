/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CylinderSecondReflectionEven

/-! # Tests for the second reflection of an even-height cylinder -/

open MetaMathlibExt

private def step (c : ZMod 3 × ZMod 2) := cellR2F 3 2 (c.1 + 1, c.2)

-- A single orbit contains all six cells and first returns on its sixth step.
private theorem orbitIsSixCycle : (∀ c, ∃ k : Fin 6, step^[k.val] (0, 0) = c) ∧
    (∀ k : Fin 6, step^[k.val] (0, 0) = (0, 0) ↔ k = 0) ∧ step^[6] (0, 0) = (0, 0) := by
  decide +kernel

-- Directly count the six-cycle assignments. They are constant for the identity and alternate
-- for the swap; in neither case are there three independent pairs.
private theorem identityOnSixCycle : fixedTilingCount step (1 : Equiv.Perm (Fin 2)) = 2 := by decide +kernel

private theorem swapOnSixCycle : fixedTilingCount step (Equiv.swap (0 : Fin 2) 1) = 2 := by decide +kernel

private theorem alternatingAssignment : let F : ZMod 3 × ZMod 2 → Fin 2 := fun c => if c.2 = 0 then 0 else 1
    (∀ c, F (step c) = Equiv.swap 0 1 (F c)) ∧ ¬(∀ c, F (step c) = F c) := by
  decide +kernel

-- The sum includes the zero shift (eight assignments) and both order-three shifts (two each).
private theorem threeByTwoSum : cylinderShiftSum 3 2 (cellR2F 3 2) (Equiv.swap (0 : Fin 2) 1) = 12 := by
  rw [cylinderShiftSum]
  decide +kernel

-- A fixed middle row at odd height invalidates the even-height formula: zero versus one.
private theorem oddHeightCounterexample : cylinderShiftSum 1 1 (cellR2F 1 1) (Equiv.swap (0 : Fin 2) 1) ≠
    ∑ d ∈ (1 : ℕ).divisors, Nat.totient d * 2 ^ (1 * 1 / Nat.lcm d 2) := by
  rw [cylinderShiftSum]
  decide +kernel

-- No designs and a nonempty cylinder give no assignments.
private theorem emptyTiles : cylinderShiftSum 3 2 (cellR2F 3 2) (1 : Equiv.Perm (Fin 0)) = 0 := by
  rw [cylinderShiftSum]
  decide +kernel

-- On a row pair a tile three-cycle is not an involution: two steps fix no design.
private theorem tileActionNeedsInvolution : cylinderShiftSum 1 2 (cellR2F 1 2)
    (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) = 0 := by
  rw [cylinderShiftSum]
  decide +kernel

-- At width three the divisor formula has two terms and works with any tile involution.
private theorem threeByTwoClosed {T : Type*} [Fintype T] [DecidableEq T]
    (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1) :
    cylinderShiftSum 3 2 (cellR2F 3 2) σ = Fintype.card T ^ 3 + 2 * Fintype.card T := by
  rw [cylinder_r2f_even 3 2 σ hσ (by decide), show (3 : ℕ).divisors = {1, 3} by decide]
  simp [show Nat.totient 3 = 2 by decide, show Nat.lcm 3 2 = 6 by decide]

-- At width four a shift of order four makes two four-cycles, not one eight-cycle.
private theorem orderFourShift :
    fixedTilingCount (fun c => cellR2F 4 2 (c.1 + 1, c.2)) (Equiv.swap (0 : Fin 2) 1) = 4 := by
  decide +kernel
