/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.KnockoutSecondPlaceCertificates
public meta import CSLibExt.Complexity.BooleanFunctions.KnockoutSecondPlaceCertificates

open RunnerUp
private def target (_ : Fin 3) : Fin 3 := 2
example : Fits 2 target ∅ Fin.val := by unfold Fits; refine ⟨Fin.val_injective,?_,by simp⟩; decide
example : Second 2 (1 : Fin 3) Fin.val := by unfold Second; decide
example : ∃ E : Finset (Fin 3 × Fin 3),E.card=1 ∧ (∀ e ∈ E,e.1.val<e.2.val) ∧
    ∀ j,(∃ v,Fits 2 target E v ∧ Second 2 j v) ↔ j=1 := by
  let good : Fits 2 target ∅ Fin.val := ⟨Fin.val_injective,by decide,by simp⟩
  have best := ((certificates 2 target Fin.val good).2 1 (by unfold Second; decide)).1
  exact best
