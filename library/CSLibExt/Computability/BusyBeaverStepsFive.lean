/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.BusyBeaver
import CSLibExt.Computability.BusyBeaverOnesFive
import CSLibExt.Computability.BusyBeaverOnesFive.Champion

/-!
# The Busy Beaver shift value for five states

Among the machines with five states and two symbols that halt when started on the blank tape, the
largest halting time is 47,176,870.

The search in `BusyBeaverOnesFive` for the largest number of ones also shows that no machine that
halts takes more steps. The machine `1RB1LC_1RC1RB_1RD0LE_1LA1LD_1RZ0LA`, which leaves the largest
number of ones, takes exactly this number of steps; `Champion` counts them.

The value S(5) = 47,176,870 was first determined by The bbchallenge Collaboration, with a proof
checked in Coq (2024), written up as "Determination of the fifth Busy Beaver value",
arXiv:2509.12337 (2025) (not read; unverified). This proof makes no claim of independence or
priority. The enumeration of machines and the kinds of deciders follow the published design of that
Coq proof.
-/

namespace Cslib.BusyBeaverWanted

open Cslib.BusyBeaver busyBeaverOnes_five_wanted

/-- **Five-state Busy Beaver shift value.** Rado's shift function $S$ satisfies
$S(5) = 47176870$: among the two-symbol Busy Beaver machines with $5$ working states that halt
when started on the blank tape, the largest halting time is $47176870$.

Source: The bbchallenge Collaboration, *Determination of the fifth Busy Beaver value*,
arXiv:2509.12337 (2025). -/
public theorem busyBeaverSteps_five_wanted :
    busyBeaverSteps 5 = 47176870 :=
  le_antisymm (busyBeaverSteps_le_of_forall_le Internal.haltTime_le_five)
    Internal.le_busyBeaverSteps_five

end Cslib.BusyBeaverWanted
