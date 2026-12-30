/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulation.PackedCensus

/-!
# Incidence fibres with first source index 1

Zero denotes the root slot. Positive source indices are the three reticulation slots.
Each prefix certificate covers every assignment to the remaining three marks.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FewReticulation.NormalCoreBlocks

open NormalFast

/-- Size and base-million split histogram for incidence prefix `(1, 0, 0)`. -/
theorem block_100 : (block 1 (some 0) none none, block 1000000 (some 0) none none) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(1, 0, 1)`. -/
theorem block_101 : (block 1 (some 0) none (some 0), block 1000000 (some 0) none (some 0)) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(1, 0, 2)`. -/
theorem block_102 : (block 1 (some 0) none (some 1), block 1000000 (some 0) none (some 1)) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(1, 0, 3)`. -/
theorem block_103 : (block 1 (some 0) none (some 2), block 1000000 (some 0) none (some 2)) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(1, 1, 0)`. -/
theorem block_110 : (block 1 (some 0) (some 0) none, block 1000000 (some 0) (some 0) none) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(1, 1, 1)`. -/
theorem block_111 : (block 1 (some 0) (some 0) (some 0), block 1000000 (some 0) (some 0) (some 0)) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(1, 1, 2)`. -/
theorem block_112 : (block 1 (some 0) (some 0) (some 1), block 1000000 (some 0) (some 0) (some 1)) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(1, 1, 3)`. -/
theorem block_113 : (block 1 (some 0) (some 0) (some 2), block 1000000 (some 0) (some 0) (some 2)) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(1, 2, 0)`. -/
theorem block_120 : (block 1 (some 0) (some 1) none, block 1000000 (some 0) (some 1) none) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(1, 2, 1)`. -/
theorem block_121 : (block 1 (some 0) (some 1) (some 0), block 1000000 (some 0) (some 1) (some 0)) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(1, 2, 2)`. -/
theorem block_122 : (block 1 (some 0) (some 1) (some 1), block 1000000 (some 0) (some 1) (some 1)) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(1, 2, 3)`. -/
theorem block_123 : (block 1 (some 0) (some 1) (some 2), block 1000000 (some 0) (some 1) (some 2)) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(1, 3, 0)`. -/
theorem block_130 : (block 1 (some 0) (some 2) none, block 1000000 (some 0) (some 2) none) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(1, 3, 1)`. -/
theorem block_131 : (block 1 (some 0) (some 2) (some 0), block 1000000 (some 0) (some 2) (some 0)) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(1, 3, 2)`. -/
theorem block_132 : (block 1 (some 0) (some 2) (some 1), block 1000000 (some 0) (some 2) (some 1)) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(1, 3, 3)`. -/
theorem block_133 : (block 1 (some 0) (some 2) (some 2), block 1000000 (some 0) (some 2) (some 2)) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

end Domains.Biology.Phylogenetics.FewReticulation.NormalCoreBlocks
