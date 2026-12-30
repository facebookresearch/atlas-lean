/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.MiddleCases

/-! # Applying a computed exclusion to a putative completion -/

namespace MetaMathlibExt.OddPerfectSupport

example (N E : ℕ) : ¬Fits N E false (root 6) 11 :=
  case6 (root 6, 11) List.mem_cons_self N E

end MetaMathlibExt.OddPerfectSupport
