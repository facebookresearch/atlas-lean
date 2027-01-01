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
# Semigroups with five elements: batches 0 to 5

The case distinction over multiplication tables of order five for the partial tables in six of the
batches. The steps are found by a search and checked by the kernel.
-/

public section

namespace MathlibExt.Algebra.SemigroupIdentities.Internal

private theorem good_batch0 : ∀ c ∈ frontBatches.getD 0 [], Good 5 (cells 5) c :=
  good_of_run (K := knownTables) (F := [])
    (l := eval% Certificate.steps 5 (frontBatches.getD 0 [])) (by omega) tableGood_knownTables
    (by simp) (by decide +kernel)

private theorem good_batch1 : ∀ c ∈ frontBatches.getD 1 [], Good 5 (cells 5) c :=
  good_of_run (K := knownTables) (F := [])
    (l := eval% Certificate.steps 5 (frontBatches.getD 1 [])) (by omega) tableGood_knownTables
    (by simp) (by decide +kernel)

private theorem good_batch2 : ∀ c ∈ frontBatches.getD 2 [], Good 5 (cells 5) c :=
  good_of_run (K := knownTables) (F := [])
    (l := eval% Certificate.steps 5 (frontBatches.getD 2 [])) (by omega) tableGood_knownTables
    (by simp) (by decide +kernel)

private theorem good_batch3 : ∀ c ∈ frontBatches.getD 3 [], Good 5 (cells 5) c :=
  good_of_run (K := knownTables) (F := [])
    (l := eval% Certificate.steps 5 (frontBatches.getD 3 [])) (by omega) tableGood_knownTables
    (by simp) (by decide +kernel)

private theorem good_batch4 : ∀ c ∈ frontBatches.getD 4 [], Good 5 (cells 5) c :=
  good_of_run (K := knownTables) (F := [])
    (l := eval% Certificate.steps 5 (frontBatches.getD 4 [])) (by omega) tableGood_knownTables
    (by simp) (by decide +kernel)

private theorem good_batch5 : ∀ c ∈ frontBatches.getD 5 [], Good 5 (cells 5) c :=
  good_of_run (K := knownTables) (F := [])
    (l := eval% Certificate.steps 5 (frontBatches.getD 5 [])) (by omega) tableGood_knownTables
    (by simp) (by decide +kernel)

-- The partial tables in the batches `0, …, 5` of `frontBatches` satisfy `Good 5 (cells 5)`.
theorem good_batches₁ (i : ℕ) (hi : i < 6) :
    ∀ c ∈ frontBatches.getD i [], Good 5 (cells 5) c := by
  match i, hi with
  | 0, _ => exact good_batch0
  | 1, _ => exact good_batch1
  | 2, _ => exact good_batch2
  | 3, _ => exact good_batch3
  | 4, _ => exact good_batch4
  | 5, _ => exact good_batch5
  | i + 6, hi => omega

end MathlibExt.Algebra.SemigroupIdentities.Internal
