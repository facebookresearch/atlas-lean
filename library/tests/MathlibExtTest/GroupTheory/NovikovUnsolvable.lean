/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.NovikovUnsolvable
import Mathlib.Computability.Reduce

/-!
# Undecidability under a change of generators
-/

namespace MathlibExtTest.GroupTheory.NovikovUnsolvable

open MathlibExt.GroupTheory.WordProblemSolvableShared
open MathlibExt.GroupTheory.NovikovUnsolvableWanted.GroupTheory.NovikovUnsolvableProblem

example : ∃ (n : ℕ) (R : Set (FreeGroup (Fin n))), R.Finite ∧
    ∀ (m : ℕ) (ψ : FreeGroup (Fin m) →* PresentedGroup R),
      Function.Surjective ψ → ¬ WordProblemSolvable ψ := by
  obtain ⟨n, R, hR, h⟩ := novikov_unsolvable
  refine ⟨n, R, hR, fun _ ψ hψ hs => h ?_⟩
  obtain ⟨f, hf, he⟩ := exists_computable_word_translation (PresentedGroup.mk R) hψ
  unfold WordProblemSolvable at *
  exact ComputablePred.computable_of_manyOneReducible ⟨f, hf, fun w => by rw [he]⟩ hs

end MathlibExtTest.GroupTheory.NovikovUnsolvable
