/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.BusyBeaver
import all CSLibExt.Computability.BusyBeaverOnesFive.Regular
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeRun
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeCheck
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeTable

/-!
# Checks for the cascade machine, part 22
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false
-- Lake builds several modules at once; check one certificate at a time to save memory.
set_option Elab.async false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted.cascade

theorem part_8 : PartChecked 8 9 2 := by decide +kernel

theorem part_9 : PartChecked 9 10 6 := by decide +kernel

theorem part_10 : PartChecked 10 11 1 := by decide +kernel

theorem part_11 : PartChecked 11 12 1 := by decide +kernel

theorem part_12 : PartChecked 12 13 4 := by decide +kernel

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted.cascade
