/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulation.RootPartitions

/-!
# Root component incidence: fourth parent choice

Fixing the fourth parent source leaves only two incidence choices to sum over.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FewReticulation.NormalCoreBlocks

open NormalFast

private theorem firstTerminal : (terminalRow 1 (some 0), terminalRow 1000000 (some 0)) =
    (5232, 1920002432000816000064000000) := by decide +kernel

private theorem secondTerminal : (terminalRow 1 (some 1), terminalRow 1000000 (some 1)) =
    (5232, 1920002432000816000064000000) := by decide +kernel

private theorem thirdTerminal : (terminalRow 1 (some 2), terminalRow 1000000 (some 2)) =
    (0, 0) := by decide +kernel

/-- The two census weights with the first three marks at the root and fourth source 0. -/
theorem rootSlice0 : (slice 1 none none none none, slice 1000000 none none none none) =
    (140256, 30240061056039520008928000512000000) :=
  (sumSlots_pair (terminalRow 1) (terminalRow 1000000) rootTerminal
    firstTerminal secondTerminal thirdTerminal).trans rfl

end Domains.Biology.Phylogenetics.FewReticulation.NormalCoreBlocks
