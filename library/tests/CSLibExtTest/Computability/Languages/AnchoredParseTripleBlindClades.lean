/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.AnchoredParseTripleBlindClades
public meta import CSLibExt.Computability.Languages.AnchoredParseTripleBlindClades

import Mathlib.Tactic
open AnchorClade Tree
private def a := fork (fork tip tip) tip
private def b := fork tip (fork tip tip)
example : leftPair 0 0 1 2 a=true ∧ leftPair 0 0 1 2 b=false := by decide
example : Outside (· = 0) 0 (fork tip a) (fork tip b) := by
  exact .fork rfl (.tip 0) (.blind rfl (fun _ h _ e => by simp [width] at h; omega))
