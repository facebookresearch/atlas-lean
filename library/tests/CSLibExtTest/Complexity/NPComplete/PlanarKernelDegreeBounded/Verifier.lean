/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PlanarKernelDegreeBounded.Verifier
import Mathlib.Tactic.NormNum

open MetaMathlibExt.Complexity.NPComplete.PlanarKernelDegreeBounded

example : LeftTurn (42,0,0,false) (7,1,0,true) (2,0,1,false) := by
  norm_num [LeftTurn]

example : Accepts (1000000, [(0,2)]) [(0,0,0,false), (2,1,0,true)] := by
  simp [Accepts, MetaMathlibExt.Complexity.NPComplete.Kernel.WellFormed,
    Caps, Covers, Equations, Position, Apart, labels, leaving, entering]

example : ¬ Covers [(0,2)] [(0,0,0,false), (0,1,0,true), (2,2,0,true)] := by
  simp [Covers]

example : ¬ Equations [(0,2)] [(0,0,0,true), (2,1,0,true)] := by
  simp [Equations]
