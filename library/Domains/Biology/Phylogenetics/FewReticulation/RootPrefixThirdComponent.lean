/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulation.PackedCensus

/-!
# Root incidence: second source 3

These certificates fix the first two source slots and vary the third.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FewReticulation.NormalCoreBlocks

open NormalFast

/-- Size and base-million split histogram for incidence prefix `(0, 3, 0)`. -/
theorem block_030 : (block 1 none (some 2) none, block 1000000 none (some 2) none) =
    (5956, 1920002872001068000096000000) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(0, 3, 1)`. -/
theorem block_031 : (block 1 none (some 2) (some 0), block 1000000 none (some 2) (some 0)) =
    (276, 168000096000012000000) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(0, 3, 2)`. -/
theorem block_032 : (block 1 none (some 2) (some 1), block 1000000 none (some 2) (some 1)) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(0, 3, 3)`. -/
theorem block_033 : (block 1 none (some 2) (some 2), block 1000000 none (some 2) (some 2)) =
    (1248, 384000592000244000028000000) := prefix_certificate _ _ _ (by decide +kernel)

end Domains.Biology.Phylogenetics.FewReticulation.NormalCoreBlocks
