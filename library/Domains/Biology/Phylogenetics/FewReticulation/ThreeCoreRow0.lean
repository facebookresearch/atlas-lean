/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulation.RootIncidences
public import Domains.Biology.Phylogenetics.FewReticulation.RootPrefixBothRoot
public import Domains.Biology.Phylogenetics.FewReticulation.RootPrefixSecondComponent
public import Domains.Biology.Phylogenetics.FewReticulation.RootPrefixThirdComponent

/-!
# Incidence fibres with first source in the root component

The only fourth group of prefixes has its second source in its own reticulation component.
All four such fibres are empty.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FewReticulation.NormalCoreBlocks

open NormalFast

/-- Size and base-million split histogram for incidence prefix `(0, 1, 0)`. -/
theorem block_010 : (block 1 none (some 0) none, block 1000000 none (some 0) none) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(0, 1, 1)`. -/
theorem block_011 : (block 1 none (some 0) (some 0), block 1000000 none (some 0) (some 0)) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(0, 1, 2)`. -/
theorem block_012 : (block 1 none (some 0) (some 1), block 1000000 none (some 0) (some 1)) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

/-- Size and base-million split histogram for incidence prefix `(0, 1, 3)`. -/
theorem block_013 : (block 1 none (some 0) (some 2), block 1000000 none (some 0) (some 2)) =
    (0, 0) := prefix_certificate _ _ _ (by decide +kernel)

end Domains.Biology.Phylogenetics.FewReticulation.NormalCoreBlocks
