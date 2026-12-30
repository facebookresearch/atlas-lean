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
# Semigroups with five elements: batches 18 to 23

The case distinction over multiplication tables of order five for the partial tables in six of the
batches. The steps are found by a search and checked by the kernel.
-/

public section

namespace MathlibExt.Algebra.SemigroupIdentities.Internal

private theorem good_batch18 : ∀ c ∈ frontBatches.getD 18 [], Good 5 (cells 5) c :=
  good_of_run (K := knownTables) (F := [])
    (l := eval% Certificate.steps 5 (frontBatches.getD 18 [])) (by omega) tableGood_knownTables
    (by simp) (by decide +kernel)

private theorem good_batch19 : ∀ c ∈ frontBatches.getD 19 [], Good 5 (cells 5) c :=
  good_of_run (K := knownTables) (F := [])
    (l := eval% Certificate.steps 5 (frontBatches.getD 19 [])) (by omega) tableGood_knownTables
    (by simp) (by decide +kernel)

private theorem good_batch20 : ∀ c ∈ frontBatches.getD 20 [], Good 5 (cells 5) c :=
  good_of_run (K := knownTables) (F := [])
    (l := eval% Certificate.steps 5 (frontBatches.getD 20 [])) (by omega) tableGood_knownTables
    (by simp) (by decide +kernel)

private theorem good_batch21 : ∀ c ∈ frontBatches.getD 21 [], Good 5 (cells 5) c :=
  good_of_run (K := knownTables) (F := [])
    (l := eval% Certificate.steps 5 (frontBatches.getD 21 [])) (by omega) tableGood_knownTables
    (by simp) (by decide +kernel)

private theorem good_batch22 : ∀ c ∈ frontBatches.getD 22 [], Good 5 (cells 5) c :=
  good_of_run (K := knownTables) (F := [])
    (l := eval% Certificate.steps 5 (frontBatches.getD 22 [])) (by omega) tableGood_knownTables
    (by simp) (by decide +kernel)

private theorem good_batch23 : ∀ c ∈ frontBatches.getD 23 [], Good 5 (cells 5) c :=
  good_of_run (K := knownTables) (F := [])
    (l := eval% Certificate.steps 5 (frontBatches.getD 23 [])) (by omega) tableGood_knownTables
    (by simp) (by decide +kernel)

-- The partial tables in the batches `18, …, 23` of `frontBatches` satisfy `Good 5 (cells 5)`.
theorem good_batches₄ (i : ℕ) (hi : 18 ≤ i) (hi' : i < 24) :
    ∀ c ∈ frontBatches.getD i [], Good 5 (cells 5) c := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  match j, hi' with
  | 0, _ => exact good_batch18
  | 1, _ => exact good_batch19
  | 2, _ => exact good_batch20
  | 3, _ => exact good_batch21
  | 4, _ => exact good_batch22
  | 5, _ => exact good_batch23
  | j + 6, hi' => omega

end MathlibExt.Algebra.SemigroupIdentities.Internal
