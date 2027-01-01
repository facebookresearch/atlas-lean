/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PACLearning.ComputableFamily

/-! Examples of repeated codes, silent steps and the nonemptiness requirement. -/

open Cslib.MachineLearning.PACLearning
open Nat.Partrec (Code)

namespace CSLibExtTest.MachineLearning.PACLearning.ComputableFamily

private def zeros : ConceptClass ℕ Bool := {fun _ => false}

-- All natural numbers name the same hypothesis.
private def decoder : HypothesisDecoder zeros where
  decode _ _ := false
  range_eq := by simp [zeros]
  index _ := Code.const 0
  computable_index := Computable.const _
  computes _ x := by simp [Code.eval_const]

-- Step zero prints nothing. Every later step repeats the class number as a code.
private theorem zeros_family : IsComputableFamily decoder (fun _ => zeros) := by
  apply (isComputableFamily_iff_uniform _ _).mpr
  refine ⟨fun _ => ⟨Set.singleton_nonempty _, Set.Subset.rfl⟩,
    fun j n => if n = 0 then none else some j, ?_, ?_⟩
  · have h : Computable₂ fun (_ : ℕ) (n : ℕ) => decide (n = 0) :=
      Primrec.eq.decide.to_comp.comp Computable.snd (Computable.const 0)
    simpa [Computable₂, Function.uncurry] using Computable.cond h
      (Computable.const none) (Computable.option_some.comp Computable.fst)
  · intro j f
    constructor
    · rintro rfl
      exact ⟨1, j, rfl, rfl⟩
    · rintro ⟨_, _, _, rfl⟩
      rfl

example : ∃ D : HypothesisDecoder (⋃ _ : ℕ, zeros),
    IsComputableFamily D (fun _ => zeros) :=
  (hasUniformProgramEnumeration_iff _).mp zeros_family.hasUniformProgramEnumeration

example : ¬ IsComputableFamily decoder (fun _ => ∅) :=
  fun h => Set.not_nonempty_empty (h.1 0).1

example : Computable (fun _ : ℕ => true) :=
  (computable_iff_exists_computesBinary _).mpr ⟨Code.const 1, fun x => by
    simp [Code.eval_const]⟩

end CSLibExtTest.MachineLearning.PACLearning.ComputableFamily
