/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.ZeroDivisorGraph.Neighbors
import Mathlib.Data.ZMod.Basic

/-! A square-zero vertex with two distinct neighbors. -/

open ZeroDivisorGraph

/-- The annihilator of `4` modulo `8` consists of the even residues, but `0` and `4` are
not neighbors of `4`. -/
example :
    let x : Vertex (ZMod 8) :=
      ⟨4, by decide, notMem_nonZeroDivisors_iff_left.mpr ⟨4, by decide, by decide⟩⟩
    Subtype.val '' (zeroDivisorGraph (ZMod 8)).neighborSet x = {2, 6} := by
  intro x
  have : Fact (1 < 8) := ⟨by decide⟩
  rw [neighbors]
  ext y
  simp only [x, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert y
  decide
