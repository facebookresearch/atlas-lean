/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.CommutingDiagnosticLatchPrefixFamilies
public meta import CSLibExt.Computability.Automata.CommutingDiagnosticLatchPrefixFamilies

import Mathlib.Tactic
open DiagnosticLatch

example : fires (2 : ℕ) {0,1} .dark [1,2,0] := by simp [fires,act]
example : ¬fires (2 : ℕ) {0,1} .dark [2,1,0] := by simp [fires,act]
