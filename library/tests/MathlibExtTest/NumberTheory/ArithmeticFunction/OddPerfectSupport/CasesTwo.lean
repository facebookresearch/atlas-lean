/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.CasesTwo

/-! # An exclusion for the square of five -/

namespace MetaMathlibExt.OddPerfectSupport

example (N E : ℕ) : ¬Fits N E false (root 2) 11 :=
  case2 (root 2, 11) List.mem_cons_self N E

end MetaMathlibExt.OddPerfectSupport
