/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.Omitted

/-! # The omitted Euler prime case -/

namespace MetaMathlibExt.OddPerfectSupport

example (N E : ℕ) : ¬Fits N E true (root 0) 11 :=
  case0 (root 0, 11) List.mem_cons_self N E

end MetaMathlibExt.OddPerfectSupport
