/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.CasesFour

/-! # The exact exponent 4 case -/

namespace MetaMathlibExt.OddPerfectSupport

example (N E : ℕ) : ¬Fits N E false (root 4) 11 :=
  case4 (root 4, 11) List.mem_cons_self N E

end MetaMathlibExt.OddPerfectSupport
