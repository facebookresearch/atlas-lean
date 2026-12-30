/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulation.PackedCensus

/-!
# Root incidence: second source 2

These certificates fix the first two source slots and vary the third.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FewReticulation.NormalCoreBlocks

open NormalFast

/-- Size and base-million split histogram for incidence prefix `(0, 2, 0)`. -/
theorem block_020 : (block 1 none (some 1) none, block 1000000 none (some 1) none) =
    (7252, 2304003488001332000128000000) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(0, 2, 1)`. -/
theorem block_021 : (block 1 none (some 1) (some 0), block 1000000 none (some 1) (some 0)) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(0, 2, 2)`. -/
theorem block_022 : (block 1 none (some 1) (some 1), block 1000000 none (some 1) (some 1)) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(0, 2, 3)`. -/
theorem block_023 : (block 1 none (some 1) (some 2), block 1000000 none (some 1) (some 2)) =
    (228, 144000076000008000000) := prefix_certificate _ _ _ (by decide +kernel)

end Domains.Biology.Phylogenetics.FewReticulation.NormalCoreBlocks
