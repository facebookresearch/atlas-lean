/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.StraightLineFirstOrderTrace
public meta import MathlibExt.Complexity.StraightLineFirstOrderTrace

import Mathlib.Algebra.Ring.Nat
open FirstOrderTrace
private def g : Gate := ⟨true,0,0,0⟩
#guard (([g,g].foldl liftStep (fun _ : Nat => ((2,1):Nat × Nat))) 0) == (16,32)
