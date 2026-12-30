/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubicHardness.Color

/-! # The satisfiable and contradictory single-triple layouts -/

open MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchings
  (PartitionIntoPerfectMatchingsFeasible)

example : PartitionIntoPerfectMatchingsFeasible (Chain.table 0 0 []).layout.instanceOf :=
  (Triples.feasible (t := Chain.table 0 0 []) (by decide)).mpr Chain.empty

example :
    ¬PartitionIntoPerfectMatchingsFeasible
      (Triples.mk 1 (fun _ => (0, false))).layout.instanceOf := by
  let t := Triples.mk 1 (fun _ => (0, false))
  intro h
  obtain ⟨a, ha⟩ := (Triples.feasible (t := t) (by decide)).mp h
  exact ha 0 (by decide) ⟨rfl, rfl⟩
