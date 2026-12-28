/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.ProjectedParseTripletSeparatorSignatures
public meta import CSLibExt.Computability.Languages.ProjectedParseTripletSeparatorSignatures

import Mathlib.Tactic
open ParseSeparator

example : report 3 (fun _ => false) 0 2 false := by unfold report; decide
example : report 3 (fun i => decide (i=2)) 0 2 true := by unfold report; decide
