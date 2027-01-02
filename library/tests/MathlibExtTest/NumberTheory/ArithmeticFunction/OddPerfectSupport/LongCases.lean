/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.LongCases

/-! # The exact exponent 36 case -/

namespace MetaMathlibExt.OddPerfectSupport

example (N E : ℕ) : ¬Fits N E false (root 36) 11 :=
  case36 (root 36, 11) List.mem_cons_self N E

end MetaMathlibExt.OddPerfectSupport
