/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulation.PackedCensus

/-!
# Incidence fibres with first source index 2

Zero denotes the root slot. Positive source indices are the three reticulation slots.
Each prefix certificate covers every assignment to the remaining three marks.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FewReticulation.NormalCoreBlocks

open NormalFast

/-- Size and base-million split histogram for incidence prefix `(2, 0, 0)`. -/
theorem block_200 : (block 1 (some 1) none none, block 1000000 (some 1) none none) =
    (7252, 2304003488001332000128000000) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(2, 0, 1)`. -/
theorem block_201 : (block 1 (some 1) none (some 0), block 1000000 (some 1) none (some 0)) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(2, 0, 2)`. -/
theorem block_202 : (block 1 (some 1) none (some 1), block 1000000 (some 1) none (some 1)) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(2, 0, 3)`. -/
theorem block_203 : (block 1 (some 1) none (some 2), block 1000000 (some 1) none (some 2)) =
    (228, 144000076000008000000) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(2, 1, 0)`. -/
theorem block_210 : (block 1 (some 1) (some 0) none, block 1000000 (some 1) (some 0) none) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(2, 1, 1)`. -/
theorem block_211 : (block 1 (some 1) (some 0) (some 0), block 1000000 (some 1) (some 0) (some 0)) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(2, 1, 2)`. -/
theorem block_212 : (block 1 (some 1) (some 0) (some 1), block 1000000 (some 1) (some 0) (some 1)) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(2, 1, 3)`. -/
theorem block_213 : (block 1 (some 1) (some 0) (some 2), block 1000000 (some 1) (some 0) (some 2)) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(2, 2, 0)`. -/
theorem block_220 : (block 1 (some 1) (some 1) none, block 1000000 (some 1) (some 1) none) =
    (1864, 768000912000184000000000000) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(2, 2, 1)`. -/
theorem block_221 : (block 1 (some 1) (some 1) (some 0), block 1000000 (some 1) (some 1) (some 0)) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(2, 2, 2)`. -/
theorem block_222 : (block 1 (some 1) (some 1) (some 1), block 1000000 (some 1) (some 1) (some 1)) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(2, 2, 3)`. -/
theorem block_223 : (block 1 (some 1) (some 1) (some 2), block 1000000 (some 1) (some 1) (some 2)) =
    (40, 32000008000000000000) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(2, 3, 0)`. -/
theorem block_230 : (block 1 (some 1) (some 2) none, block 1000000 (some 1) (some 2) none) =
    (424, 216000180000028000000) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(2, 3, 1)`. -/
theorem block_231 : (block 1 (some 1) (some 2) (some 0), block 1000000 (some 1) (some 2) (some 0)) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(2, 3, 2)`. -/
theorem block_232 : (block 1 (some 1) (some 2) (some 1), block 1000000 (some 1) (some 2) (some 1)) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(2, 3, 3)`. -/
theorem block_233 : (block 1 (some 1) (some 2) (some 2), block 1000000 (some 1) (some 2) (some 2)) =
    (80, 48000028000004000000) := prefix_certificate _ _ _ (by decide +kernel)

end Domains.Biology.Phylogenetics.FewReticulation.NormalCoreBlocks
