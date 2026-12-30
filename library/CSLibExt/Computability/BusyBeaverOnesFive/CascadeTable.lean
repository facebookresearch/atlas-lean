/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.BusyBeaver
import all CSLibExt.Computability.BusyBeaverOnesFive.Regular
import all CSLibExt.Computability.BusyBeaverOnesFive.Cascade
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeRun
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeSound
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeMacro
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeCheck
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeData
meta import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeRun
meta import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeText
meta import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeData
import Mathlib.Tactic.Eval

/-!
# The table of macros for the cascade machine
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted.cascade

/-- The table of all macros. -/
noncomputable def table : Table :=
  eval% tableOf 12 ((macroTexts.flatMap fun p => readMacros p.1 p.2).map (·.1))

/-- The hints for the checks of the macros. -/
noncomputable def macroHints (i : ℕ) : List Hints :=
  (eval% macroTexts.map fun p => (readMacros p.1 p.2).map (·.2)).getD i []

/-- The items at the start of the part `i` of the run. -/
noncomputable def border (i : ℕ) : Items := (eval% runTexts.map fun p => readList p.1).getD i .any

/-- The hints for the part `i` of the run. -/
noncomputable def runHints (i : ℕ) : Hints :=
  (eval% runTexts.map fun p => readHintList p.2).getD i .stop

/-- The macros of the group `i`, which start with the number `k`, are right. -/
abbrev GroupChecked (i k : ℕ) : Prop := checkFrom table periods 1000000 (macroHints i) k = true

/-- The part `i` of the run has `k` events and ends with the items of the part `j`. -/
abbrev PartChecked (i j k : ℕ) : Prop :=
  events (below table 700) periods 1000000 (border j) k (runHints i) (border i) = true

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted.cascade
