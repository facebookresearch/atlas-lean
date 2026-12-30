/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulation.PackedCensus

/-!
# Root incidence: second source 0

These certificates fix the first two source slots and vary the third.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FewReticulation.NormalCoreBlocks

open NormalFast

/-- Size and base-million split histogram for incidence prefix `(0, 0, 1)`. -/
theorem block_001 : (block 1 none none (some 0), block 1000000 none none (some 0)) =
    (9264, 3072004448001600000144000000) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(0, 0, 2)`. -/
theorem block_002 : (block 1 none none (some 1), block 1000000 none none (some 1)) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(0, 0, 3)`. -/
theorem block_003 : (block 1 none none (some 2), block 1000000 none none (some 2)) =
    (5856, 1920002824001024000088000000) := prefix_certificate _ _ _ (by decide +kernel)

end Domains.Biology.Phylogenetics.FewReticulation.NormalCoreBlocks
