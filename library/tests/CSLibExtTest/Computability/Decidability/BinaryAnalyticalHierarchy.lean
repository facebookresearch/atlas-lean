/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.BinaryAnalyticalHierarchy

/-! Tests for Boolean witnesses, number quantification and many-one hardness. -/

open Cslib.Decidability

-- The sole free function supplies the bits of the sequence, in order.
private def bitAtThree (i : ℕ) : Bool := i == 3

example : tupleOracle (fun _ : Fin 1 ↦ fun i ↦ (bitAtThree i).toNat) (Nat.pair 0 3) = some 1 := by
  exact tupleOracle_pair _ (0 : Fin 1) 3

example : tupleOracle (fun _ : Fin 1 ↦ fun i ↦ (bitAtThree i).toNat) (Nat.pair 0 2) = some 0 := by
  exact tupleOracle_pair _ (0 : Fin 1) 2

-- The predicate x = 0 is equivalent to ∃ y, pair x y = 0.
example : IsBinaryAnalyticalSigmaOne (fun x ↦ x = 0) := by
  apply IsBinaryAnalyticalSigmaOne.of_arithmetical
  rw [IsAnalyticalSigma]
  refine ⟨1, ?_⟩
  rw [IsSigma]
  refine ⟨fun z ↦ z = 0, ?_, ?_⟩
  · rw [IsPi]
    refine ComputablePred.computable_iff.mpr
      ⟨fun z ↦ z == 0, Primrec.beq.to_comp.comp Computable.id (Computable.const 0), ?_⟩
    funext z
    simp
  · intro x
    constructor
    · rintro rfl
      exact ⟨0, rfl⟩
    · rintro ⟨y, hy⟩
      simpa using congrArg (fun n ↦ Nat.unpair n |>.1) hy

private theorem allInputs : IsBinaryAnalyticalSigmaOne (fun _ ↦ True) := by
  apply IsBinaryAnalyticalSigmaOne.of_arithmetical
  rw [IsAnalyticalSigma]
  refine ⟨0, ?_⟩
  rw [IsSigma]
  exact ComputablePred.computable_iff.mpr ⟨fun _ ↦ true, Computable.const _, by simp⟩

-- A constant reduction works even though every valid reduction must collapse 0 and 1.
example : ManyOneReducible (fun _ : ℕ ↦ True) (fun n : ℕ ↦ n = 0) ∧
    ¬ OneOneReducible (fun _ : ℕ ↦ True) (fun n : ℕ ↦ n = 0) := by
  refine ⟨⟨fun _ ↦ 0, Computable.const 0, fun _ ↦ by simp⟩, ?_⟩
  rintro ⟨f, _, hinj, hf⟩
  exact Nat.zero_ne_one (hinj (((hf 0).mp trivial).trans ((hf 1).mp trivial).symm))

-- Hardness would in particular have to accommodate the all-true Boolean problem.
example : ¬ IsBinaryAnalyticalSigmaOneComplete (fun _ ↦ False) := by
  rintro ⟨_, h⟩
  obtain ⟨_, _, hf⟩ := (isBinaryAnalyticalSigmaOneHard_iff_bool _).mp h
    (fun _ ↦ true) (by simpa using allInputs)
  exact (hf 0).mp rfl
