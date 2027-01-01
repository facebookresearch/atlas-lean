/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.Transitions

/-! # The first exponent choice and the resulting replacements -/

namespace MetaMathlibExt.OddPerfectSupport

example : (choice false (root 2)).p = 7 := by decide
example : pivot false (choice false (root 2)) = 4 := by decide
example : locked false (update (addBase (root 2) 13) 13 1 true) = true := by decide

example (ts : List Term) : bases (update ts 7 5 false) = bases ts :=
  bases_update _ _ _ _

end MetaMathlibExt.OddPerfectSupport
