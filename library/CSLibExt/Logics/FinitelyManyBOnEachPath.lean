/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.TreeAutomata

/-!
# A tree language defined by finite occurrence on each path
-/

public section

namespace Cslib.Logic.TreeAutomata

/-- The language $T_2$ consists of full infinite binary trees labelled by $a$ (`false`) and
$b$ (`true`) in which the set of depths labelled $b$ is finite on each infinite path.
The bound on these depths may depend on the path.

Source: [W. Thomas, *Languages, Automata, and Logic* (Examples 6.2 and 6.3)][thomas1996languages]
(not read; unverified). -/
abbrev finitelyManyBOnEachPath : Set (Tree Bool) :=
  {t | ∀ π : ωSequence Bool, true ∉ infOnPath t π}

end Cslib.Logic.TreeAutomata
