/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Rel
public import CSLibExt.Foundations.RelationAlgebra.Tests

/-!
# Forward rules for sequencing, choice and tests

## Main results

`Cslib.StrongestPostcondition.sp_seq_choice_test` gives the strongest postcondition
of sequential composition, nondeterministic choice and a diagonal test for arbitrary
relations and assertions.

Source: F. Pfenning, *Weakest Preconditions and Strongest Postconditions*, CMU 15-414,
lecture 11 (2022), §5, "Sequential composition", "Nondeterministic choice" and "Guard",
pp. L11.6–L11.7, <https://www.cs.cmu.edu/~15414/s23/s22/lectures/11-post.pdf>.
-/

@[expose] public section

namespace Cslib.StrongestPostcondition

open scoped SetRel

/-- **Forward rules for sequencing, choice and tests.** The strongest postcondition
(`SetRel.image`) of `P` under a sequencing `c;d` is the image under `d` of the image of `P`
under `c`; under a nondeterministic choice `c∪d` it is the union of the two images; and under a
test `?B` it is `P ∩ B`.

Source: F. Pfenning, *Weakest Preconditions and Strongest Postconditions*, CMU 15-414,
lecture 11 (2022), §5, "Sequential composition", "Nondeterministic choice" and "Guard",
pp. L11.6–L11.7, <https://www.cs.cmu.edu/~15414/s23/s22/lectures/11-post.pdf>. -/
public theorem sp_seq_choice_test {Store : Type*} (c d : SetRel Store Store)
    (B P : Set Store) :
    (SetRel.image (c ○ d) P = SetRel.image d (SetRel.image c P)) ∧
      (SetRel.image (c ∪ d) P = SetRel.image c P ∪ SetRel.image d P) ∧
      (SetRel.image (Cslib.RelationAlgebra.testSet B) P = P ∩ B)
    := by
  refine ⟨SetRel.image_comp c d P, ?_, ?_⟩
  · apply Set.ext
    intro t
    simp only [SetRel.mem_image, Set.mem_union, and_or_left, exists_or]
  · apply Set.ext
    intro t
    simp only [SetRel.mem_image, Cslib.RelationAlgebra.mem_testSet, Set.mem_inter_iff]
    constructor
    · rintro ⟨s, hP, rfl, hB⟩
      exact ⟨hP, hB⟩
    · rintro ⟨hP, hB⟩
      exact ⟨t, hP, rfl, hB⟩

end Cslib.StrongestPostcondition
