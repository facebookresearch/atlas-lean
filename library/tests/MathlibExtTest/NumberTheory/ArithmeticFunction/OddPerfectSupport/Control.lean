/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.Control

/-! # Fuel and the first forced prime -/

namespace MetaMathlibExt.OddPerfectSupport

example : closed false 0 (root 2, 11) = false := by decide

example : ((children false (root 2, 11)).map (fun x => bases x.1)) = [[31, 5, 7]] :=
  by decide +kernel

example : closed false 64 (root 24, 11) = true := by decide +kernel

end MetaMathlibExt.OddPerfectSupport
