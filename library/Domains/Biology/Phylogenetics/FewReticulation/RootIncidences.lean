/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulation.RootPartitions
public import Domains.Biology.Phylogenetics.FewReticulation.RootSliceRootSource
public import Domains.Biology.Phylogenetics.FewReticulation.RootSliceNumberedSources

/-!
# Composing the root incidence census

These disjoint fourth-slot fibres partition the case in which the first three sources
are in the root component. The local sums are imported rather than recomputed.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FewReticulation.NormalCoreBlocks

open NormalFast

/-- Exact size and split histogram for the all-root three-parent prefix. -/
theorem block_000 : (block 1 none none none, block 1000000 none none none) =
    (152224, 30240065040045240011008000696000000) :=
  (collect_slices _ _ _ rootSlice0 rootSlice1 rootSlice2 rootSlice3).trans rfl

end Domains.Biology.Phylogenetics.FewReticulation.NormalCoreBlocks
