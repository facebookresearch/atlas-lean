/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.WeightedEnvyFreenessDefs
import Mathlib.Tactic.NormNum.Ineq

/-!
# Tests for weighted envy-freeness

A singleton good with zero value is WEF even with infinitely many agents.

A two-agent, three-good instance with distinct positive values and common entitlement `2`:
the allocation is EF1, hence WEF1, and the equivalence is exercised in both directions.
-/

namespace MathlibExtTest.GameTheory.WeightedEnvyFreeness

open MathlibExt.GameTheory.FairDivision.Indivisible

/-- Finitely many goods suffice even with infinitely many agents. -/
example : IsWEF (ι := ℕ) (γ := Unit) (fun _ _ => 0) (fun _ => 1) (fun _ => 0) := by
  simp [IsWEF, bundleValue, value]

/-- Values `(i + 1) * (g + 1)`: agent `0` sees `1, 2, 3`, agent `1` sees `2, 4, 6`. -/
private def v : Fin 2 → Fin 3 → ℝ := fun i g => ((i.val + 1) * (g.val + 1) : ℕ)

/-- Goods `0, 1` go to agent `0`; good `2` goes to agent `1`. -/
private def alloc : Fin 3 → Fin 2 := fun g => if g = 2 then 1 else 0

/-- Equal entitlements, deliberately not `1`. -/
private def wgt : Fin 2 → ℝ := fun _ => 2

private theorem bundle_zero : bundle alloc 0 = {0, 1} := by decide

private theorem bundle_one : bundle alloc 1 = {2} := by decide

private theorem erase_zero : ({0, 1} : Finset (Fin 3)).erase 0 = {1} := by decide

private theorem erase_one : ({2} : Finset (Fin 3)).erase 2 = ∅ := by decide

private theorem hv : ∀ i g, 0 ≤ v i g := fun _ _ => Nat.cast_nonneg _

private theorem hw : ∀ i, 0 < wgt i := fun i => by simp [wgt]

private theorem h_equal : ∀ i j, wgt i = wgt j := fun _ _ => rfl

private theorem hEF1 : IsEF1 v alloc := by
  simp only [IsEF1, Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro _
    refine ⟨0, by decide, ?_⟩
    norm_num [bundle_zero, erase_zero, bundleValue, value, v, Finset.sum_insert,
      Finset.sum_singleton]
  · intro _
    refine ⟨2, by decide, ?_⟩
    norm_num [bundle_one, erase_one, bundle_zero, bundleValue, value, v,
      Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  · intro _
    refine ⟨0, by decide, ?_⟩
    norm_num [bundle_zero, erase_zero, bundle_one, bundleValue, value, v,
      Finset.sum_insert, Finset.sum_singleton]
  · intro _
    refine ⟨2, by decide, ?_⟩
    norm_num [bundle_one, erase_one, bundleValue, value, v, Finset.sum_insert,
      Finset.sum_singleton, Finset.sum_empty]

-- Forward use: EF1 implies WEF1 for the equal-entitlement instance.
example : IsWEF1 v wgt alloc :=
  (isWEF1_iff_isEF1_of_equal_entitlements v wgt alloc hv hw h_equal).mpr hEF1

-- Backward use: WEF1 implies EF1 for the equal-entitlement instance.
example (h : IsWEF1 v wgt alloc) : IsEF1 v alloc :=
  (isWEF1_iff_isEF1_of_equal_entitlements v wgt alloc hv hw h_equal).mp h

-- The specialized equivalence on the concrete instance.
example : IsWEF1 v wgt alloc ↔ IsEF1 v alloc :=
  isWEF1_iff_isEF1_of_equal_entitlements v wgt alloc hv hw h_equal

end MathlibExtTest.GameTheory.WeightedEnvyFreeness
