/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PACLearning.ComputableERM

open Cslib.MachineLearning.PACLearning

-- The empty class has none: the program for the empty list would have to compute a member.
example : ¬ HasComputableERM (∅ : ConceptClass ℕ Bool) := by
  rintro ⟨f, -, g, -, hg, -⟩
  exact hg []

-- The class of the constant hypothesis `false` has one: always return the program of `0`.
example : HasComputableERM ({fun _ => false} : ConceptClass ℕ Bool) := by
  refine ⟨fun _ => Nat.Partrec.Code.zero, Computable.const _, fun _ _ => false, ?_, ?_, ?_⟩
  · intro S x
    simp only [Nat.Partrec.Code.eval]
    rfl
  · intro S
    rfl
  · intro m _ S
    refine ⟨rfl, ?_⟩
    rintro h' rfl
    exact le_rfl
