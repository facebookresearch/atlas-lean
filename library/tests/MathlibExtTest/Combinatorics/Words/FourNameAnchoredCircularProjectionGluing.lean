/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.FourNameAnchoredCircularProjectionGluing
public meta import MathlibExt.Combinatorics.Words.FourNameAnchoredCircularProjectionGluing

import Mathlib.Tactic
open AnchorGlue

example : project ({0,2} : Finset ℕ) (fun _ => [0,1,2,1]) 3 = [0,2] := by decide
