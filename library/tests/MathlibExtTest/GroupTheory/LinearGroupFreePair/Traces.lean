/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LinearGroupFreePair.Traces

open MathlibExt.GroupTheory.LinearGroupFreePair

example {K ι : Type} [Field K] {n : ℕ} (B : Module.Basis ι K (Mat n K))
    (X : Mat n K) (h : ∀ i, (X * B i).trace = 0) : X = 0 := by
  apply trace_injective B
  funext i
  simp [h]

example {K ι : Type} [Field K] [Fintype ι] {n : ℕ} (B : Module.Basis ι K (Mat n K))
    (L : Subfield K) (h : ∀ i, (B i).trace ∈ L) (hp : ∀ i j, (B i * B j).trace ∈ L)
    (A : Mat n K) (ha : ∀ i j, (B i * A * B j).trace ∈ L) (k : ℕ) :
    ∀ j, (A ^ k * B j).trace ∈ L := by
  refine trace_mem_of_generators B L (s := {A}) h hp (by simpa) ?_
  exact Submonoid.pow_mem _ (Submonoid.subset_closure rfl) _
