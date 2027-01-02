/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulation.PackedCensus

/-!
# Root component incidence: fourth parent choice

Fixing the fourth parent source leaves only two incidence choices to sum over.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FewReticulation.NormalCoreBlocks

open NormalFast

/-- The two census weights with the first three marks at the root and fourth source 1. -/
theorem rootSlice1 : (slice 1 none none none (some 0), slice 1000000 none none none (some 0)) =
    (7056, 2304003368001264000120000000) := by decide +kernel

/-- The two census weights with the first three marks at the root and fourth source 2. -/
theorem rootSlice2 : (slice 1 none none none (some 1), slice 1000000 none none none (some 1)) =
    (0, 0) := by decide +kernel

/-- The two census weights with the first three marks at the root and fourth source 3. -/
theorem rootSlice3 : (slice 1 none none none (some 2), slice 1000000 none none none (some 2)) =
    (4912, 1680002352000816000064000000) := by decide +kernel

end Domains.Biology.Phylogenetics.FewReticulation.NormalCoreBlocks
