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
# Semigroups with five elements: batches 12 to 17

The case distinction over multiplication tables of order five for the partial tables in six of the
batches. The steps are found by a search and checked by the kernel.
-/

public section

namespace MathlibExt.Algebra.SemigroupIdentities.Internal

private theorem good_batch12 : ∀ c ∈ frontBatches.getD 12 [], Good 5 (cells 5) c :=
  good_of_run (K := knownTables) (F := [])
    (l := eval% Certificate.steps 5 (frontBatches.getD 12 [])) (by omega) tableGood_knownTables
    (by simp) (by decide +kernel)

private theorem good_batch13 : ∀ c ∈ frontBatches.getD 13 [], Good 5 (cells 5) c :=
  good_of_run (K := knownTables) (F := [])
    (l := eval% Certificate.steps 5 (frontBatches.getD 13 [])) (by omega) tableGood_knownTables
    (by simp) (by decide +kernel)

private theorem good_batch14 : ∀ c ∈ frontBatches.getD 14 [], Good 5 (cells 5) c :=
  good_of_run (K := knownTables) (F := [])
    (l := eval% Certificate.steps 5 (frontBatches.getD 14 [])) (by omega) tableGood_knownTables
    (by simp) (by decide +kernel)

private theorem good_batch15 : ∀ c ∈ frontBatches.getD 15 [], Good 5 (cells 5) c :=
  good_of_run (K := knownTables) (F := [])
    (l := eval% Certificate.steps 5 (frontBatches.getD 15 [])) (by omega) tableGood_knownTables
    (by simp) (by decide +kernel)

private theorem good_batch16 : ∀ c ∈ frontBatches.getD 16 [], Good 5 (cells 5) c :=
  good_of_run (K := knownTables) (F := [])
    (l := eval% Certificate.steps 5 (frontBatches.getD 16 [])) (by omega) tableGood_knownTables
    (by simp) (by decide +kernel)

private theorem good_batch17 : ∀ c ∈ frontBatches.getD 17 [], Good 5 (cells 5) c :=
  good_of_run (K := knownTables) (F := [])
    (l := eval% Certificate.steps 5 (frontBatches.getD 17 [])) (by omega) tableGood_knownTables
    (by simp) (by decide +kernel)

-- The partial tables in the batches `12, …, 17` of `frontBatches` satisfy `Good 5 (cells 5)`.
theorem good_batches₃ (i : ℕ) (hi : 12 ≤ i) (hi' : i < 18) :
    ∀ c ∈ frontBatches.getD i [], Good 5 (cells 5) c := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  match j, hi' with
  | 0, _ => exact good_batch12
  | 1, _ => exact good_batch13
  | 2, _ => exact good_batch14
  | 3, _ => exact good_batch15
  | 4, _ => exact good_batch16
  | 5, _ => exact good_batch17
  | j + 6, hi' => omega

end MathlibExt.Algebra.SemigroupIdentities.Internal
