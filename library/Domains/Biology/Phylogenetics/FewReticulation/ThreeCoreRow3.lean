/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulation.PackedCensus

/-!
# Incidence fibres with first source index 3

Zero denotes the root slot. Positive source indices are the three reticulation slots.
Each prefix certificate covers every assignment to the remaining three marks.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FewReticulation.NormalCoreBlocks

open NormalFast

/-- Size and base-million split histogram for incidence prefix `(3, 0, 0)`. -/
theorem block_300 : (block 1 (some 2) none none, block 1000000 (some 2) none none) =
    (5956, 1920002872001068000096000000) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(3, 0, 1)`. -/
theorem block_301 : (block 1 (some 2) none (some 0), block 1000000 (some 2) none (some 0)) =
    (276, 168000096000012000000) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(3, 0, 2)`. -/
theorem block_302 : (block 1 (some 2) none (some 1), block 1000000 (some 2) none (some 1)) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(3, 0, 3)`. -/
theorem block_303 : (block 1 (some 2) none (some 2), block 1000000 (some 2) none (some 2)) =
    (1248, 384000592000244000028000000) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(3, 1, 0)`. -/
theorem block_310 : (block 1 (some 2) (some 0) none, block 1000000 (some 2) (some 0) none) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(3, 1, 1)`. -/
theorem block_311 : (block 1 (some 2) (some 0) (some 0), block 1000000 (some 2) (some 0) (some 0)) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(3, 1, 2)`. -/
theorem block_312 : (block 1 (some 2) (some 0) (some 1), block 1000000 (some 2) (some 0) (some 1)) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(3, 1, 3)`. -/
theorem block_313 : (block 1 (some 2) (some 0) (some 2), block 1000000 (some 2) (some 0) (some 2)) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(3, 2, 0)`. -/
theorem block_320 : (block 1 (some 2) (some 1) none, block 1000000 (some 2) (some 1) none) =
    (424, 216000180000028000000) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(3, 2, 1)`. -/
theorem block_321 : (block 1 (some 2) (some 1) (some 0), block 1000000 (some 2) (some 1) (some 0)) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(3, 2, 2)`. -/
theorem block_322 : (block 1 (some 2) (some 1) (some 1), block 1000000 (some 2) (some 1) (some 1)) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(3, 2, 3)`. -/
theorem block_323 : (block 1 (some 2) (some 1) (some 2), block 1000000 (some 2) (some 1) (some 2)) =
    (80, 48000028000004000000) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(3, 3, 0)`. -/
theorem block_330 : (block 1 (some 2) (some 2) none, block 1000000 (some 2) (some 2) none) =
    (952, 384000472000096000000000000) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(3, 3, 1)`. -/
theorem block_331 : (block 1 (some 2) (some 2) (some 0), block 1000000 (some 2) (some 2) (some 0)) =
    (72, 56000016000000000000) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(3, 3, 2)`. -/
theorem block_332 : (block 1 (some 2) (some 2) (some 1), block 1000000 (some 2) (some 2) (some 1)) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(3, 3, 3)`. -/
theorem block_333 : (block 1 (some 2) (some 2) (some 2), block 1000000 (some 2) (some 2) (some 2)) =
    (880, 384000416000080000000000000) := prefix_certificate _ _ _ (by decide +kernel)

end Domains.Biology.Phylogenetics.FewReticulation.NormalCoreBlocks
