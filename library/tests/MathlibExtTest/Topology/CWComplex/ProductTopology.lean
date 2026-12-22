/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.CWComplex.ProductTopology
import MathlibExt.Topology.Compactness.CompactlyGeneratedProduct

/-!
# Tests of the CW product topology
-/

universe u

open Topology TopologicalSpace
open scoped TopCat

-- With a locally compact Hausdorff factor, the weak topology of products of disks is the
-- ordinary product topology. Neither CW structure requires a chosen vertex.
example {X Y : TopCat.{u}} [LocallyCompactSpace X] [T2Space X] [CompactlyGeneratedSpace X]
    [CompactlyGeneratedSpace Y] (c : TopCat.CWComplex X) (d : TopCat.CWComplex Y)
    (V : Set (X × Y)) : IsOpen V ↔ ∀ (i : c.Cells) (j : d.Cells),
      IsOpen ((fun p : (𝔻 i.j) × (𝔻 j.j) ↦ (i.ι p.1, j.ι p.2)) ⁻¹' V) := by
  let _ : CompactlyGeneratedSpace (X × Y) := uCompactlyGeneratedSpace_prod_of_locallyCompact_left
  have h := (eq_compactlyGenerated.{u} (X := X × Y)).trans (c.compactlyGenerated_prod_eq d)
  exact (congrArg (fun t : TopologicalSpace (X × Y) ↦ t.IsOpen V) h).to_iff.trans (by
    simp only [isOpen_fold, isOpen_iSup_iff, isOpen_coinduced])
