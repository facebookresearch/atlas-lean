/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GroupTheory.OrderableWordProblem.DoubleCosets

namespace MathlibExt.GroupTheory.OrderableWordProblem

-- The test on the designated conjugates must take both truth values.
example : ∃ (A C E : Type) (_ : Finite A) (_ : Finite C) (_ : Finite E)
    (j : FreeGroup C →* FreeGroup A × FreeGroup A)
    (d : FreeGroup E →* FreeGroup A × FreeGroup A) (b x : A),
    let hit := fun n => ∃ c e,
      (FreeGroup.of b ^ address n * FreeGroup.of x * (FreeGroup.of b ^ address n)⁻¹, 1) =
        j c * d e
    (∃ n, hit n) ∧ ∃ n, ¬ hit n := by
  obtain ⟨A, C, E, hA, hC, hE, j, d, b, x, h⟩ := exists_double_coset_test
  refine ⟨A, C, E, hA, hC, hE, j, d, b, x, ?_⟩
  intro hit
  change ¬ ComputablePred hit at h
  constructor
  · by_contra hn
    apply h
    exact ⟨fun n => isFalse (fun e => hn ⟨n, e⟩), Computable.const false⟩
  · by_contra hn
    apply h
    exact ⟨fun n => isTrue (Classical.byContradiction (fun e => hn ⟨n, e⟩)),
      Computable.const true⟩

end MathlibExt.GroupTheory.OrderableWordProblem
