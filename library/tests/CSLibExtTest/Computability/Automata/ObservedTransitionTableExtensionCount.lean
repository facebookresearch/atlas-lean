/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.ObservedTransitionTableExtensionCount
public meta import CSLibExt.Computability.Automata.ObservedTransitionTableExtensionCount

open TraceTables
#guard (free ([(true,0),(true,0)] : List (Bool × Nat))).card == 1
example : ¬Compatible ([(false,1),(false,0)] : List (Bool × Nat)) := by
  intro h; have := h false 1 0 (by simp) (by simp); omega
