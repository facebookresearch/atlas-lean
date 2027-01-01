/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.NearestCarriageShellPathCensus
public meta import CSLibExt.Computability.Machines.NearestCarriageShellPathCensus

import Mathlib.Tactic
open CarriageShell
example : (layouts 6 3).length = 4 ∧ (layouts 7 3).length = 1 ∧ layouts 6 2 = [] := by decide
