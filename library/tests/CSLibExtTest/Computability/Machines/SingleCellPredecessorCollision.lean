/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.SingleCellPredecessorCollision
public meta import CSLibExt.Computability.Machines.SingleCellPredecessorCollision

import Mathlib.Tactic.NormNum
open HeadPreimages
private def bad (k : Unit × Bool) : Unit × Bool × Int := ((),k.2,if k.2 then 1 else -1)
example : ¬Function.Injective (applyRow bad) := by
  intro h; have mv := ((table bad).2.1 h ((),true) ((),false) rfl).1; norm_num [bad] at mv
