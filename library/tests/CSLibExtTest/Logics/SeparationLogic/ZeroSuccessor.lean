/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.SeparationLogic.ZeroSuccessor

namespace Cslib.SeparationLogic.ZeroSuccessor.Tests

open Cslib.IMP Formula
open Cslib.Logic.WS1S (WS1STerm)

private def zeros : State := fun _ => 0
private def cells : Heap := Finmap.insert 0 0 (Finmap.singleton 1 2)

example : ¬ (pointsTo .zero .zero).Holds zeros ∅ := by
  simp [Holds]

-- The cell at address zero coexists with a second binding.
example : (pointsTo .zero .zero).Holds zeros cells :=
  Finmap.lookup_insert _

example : (pointsTo (.succ .zero) (.succ (.succ .zero))).Holds zeros cells := by
  change cells.lookup 1 = some 2
  rw [cells, Finmap.lookup_insert_of_ne _ (by decide : 1 ≠ 0), Finmap.lookup_singleton_eq]

example : HAssertion.star (fun _ _ => True) (HAssertion.pointsTo 0 0) zeros cells :=
  (holds_pointsTo_iff_star .zero .zero zeros cells).mp (Finmap.lookup_insert _)

-- The empty heap has empty domain and range. The witness 1 is still available.
example : (ex 0 (.eq (.var 0) (.succ .zero))).Holds zeros ∅ := by
  rw [Holds, HAssertion.hexists]
  exact ⟨1, by simp [Holds, WS1STerm.eval]⟩

example : ¬ (all 1 (.neg (.eq (.var 1) .zero))).Holds zeros ∅ := by
  rw [Holds]
  intro h
  simpa [Holds, WS1STerm.eval] using h 0

-- Reusing a name shadows the outer witness only inside the second quantifier.
example : (ex 1 (.and (.ex 1 (.eq (.var 1) (.succ .zero))) (.eq (.var 1) .zero))).Holds
    zeros ∅ := by
  rw [Holds, HAssertion.hexists]
  refine ⟨0, ?_⟩
  rw [Holds, HAssertion.hand]
  exact ⟨⟨1, by simp [Holds, WS1STerm.eval]⟩, by simp [Holds, WS1STerm.eval]⟩

-- Quantifying over all addresses reaches beyond both allocated cells.
example : ¬ (all 0 (.ex 1 (.pointsTo (.var 0) (.var 1)))).Holds zeros cells := by
  obtain ⟨a, ha⟩ := valid_fresh 0 1 (by decide) zeros cells
  exact fun h => ha (h a)

example : (((pointsTo .zero .zero).and (pointsTo .zero (.var 1))).imp
    (.eq .zero (.var 1))).Valid :=
  valid_pointsTo_functional .zero .zero (.var 1)

example : ((pointsTo .zero .zero).imp (pointsTo .zero .zero)).Holds zeros cells :=
  (valid_imp_iff_entails _ _).mpr (HAssertion.entails_refl _) zeros cells

example : (eq (.var 0) (.var 0)).Holds (fun _ => (-3 : ℤ).toNat) cells :=
  (valid_iff_heapAssertion_valid (.eq (.var 0) (.var 0))).mp
    (fun _ _ => rfl) (fun _ => -3) cells

end Cslib.SeparationLogic.ZeroSuccessor.Tests
