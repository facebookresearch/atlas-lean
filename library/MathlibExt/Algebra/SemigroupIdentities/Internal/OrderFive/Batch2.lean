/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.SemigroupIdentities.Internal.Classification
meta import MathlibExt.Algebra.SemigroupIdentities.Internal.Certificate
meta import MathlibExt.Algebra.SemigroupIdentities.Internal.Classification
import Mathlib.Tactic.Eval

/-!
# Semigroups with five elements: batches 6 to 11

The case distinction over multiplication tables of order five for the partial tables in six of the
batches. The steps are found by a search and checked by the kernel.
-/

public section

namespace MathlibExt.Algebra.SemigroupIdentities.Internal

private theorem good_batch6 : ∀ c ∈ frontBatches.getD 6 [], Good 5 (cells 5) c :=
  good_of_run (K := knownTables) (F := [])
    (l := eval% Certificate.steps 5 (frontBatches.getD 6 [])) (by omega) tableGood_knownTables
    (by simp) (by decide +kernel)

private theorem good_batch7 : ∀ c ∈ frontBatches.getD 7 [], Good 5 (cells 5) c :=
  good_of_run (K := knownTables) (F := [])
    (l := eval% Certificate.steps 5 (frontBatches.getD 7 [])) (by omega) tableGood_knownTables
    (by simp) (by decide +kernel)

private theorem good_batch8 : ∀ c ∈ frontBatches.getD 8 [], Good 5 (cells 5) c :=
  good_of_run (K := knownTables) (F := [])
    (l := eval% Certificate.steps 5 (frontBatches.getD 8 [])) (by omega) tableGood_knownTables
    (by simp) (by decide +kernel)

private theorem good_batch9 : ∀ c ∈ frontBatches.getD 9 [], Good 5 (cells 5) c :=
  good_of_run (K := knownTables) (F := [])
    (l := eval% Certificate.steps 5 (frontBatches.getD 9 [])) (by omega) tableGood_knownTables
    (by simp) (by decide +kernel)

private theorem good_batch10 : ∀ c ∈ frontBatches.getD 10 [], Good 5 (cells 5) c :=
  good_of_run (K := knownTables) (F := [])
    (l := eval% Certificate.steps 5 (frontBatches.getD 10 [])) (by omega) tableGood_knownTables
    (by simp) (by decide +kernel)

private theorem good_batch11 : ∀ c ∈ frontBatches.getD 11 [], Good 5 (cells 5) c :=
  good_of_run (K := knownTables) (F := [])
    (l := eval% Certificate.steps 5 (frontBatches.getD 11 [])) (by omega) tableGood_knownTables
    (by simp) (by decide +kernel)

-- The partial tables in the batches `6, …, 11` of `frontBatches` satisfy `Good 5 (cells 5)`.
theorem good_batches₂ (i : ℕ) (hi : 6 ≤ i) (hi' : i < 12) :
    ∀ c ∈ frontBatches.getD i [], Good 5 (cells 5) c := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  match j, hi' with
  | 0, _ => exact good_batch6
  | 1, _ => exact good_batch7
  | 2, _ => exact good_batch8
  | 3, _ => exact good_batch9
  | 4, _ => exact good_batch10
  | 5, _ => exact good_batch11
  | j + 6, hi' => omega

end MathlibExt.Algebra.SemigroupIdentities.Internal
