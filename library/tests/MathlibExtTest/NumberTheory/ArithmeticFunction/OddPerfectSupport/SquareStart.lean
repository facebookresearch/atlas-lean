/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.SquareStart

/-! # An exclusion for the square of five -/

namespace MetaMathlibExt.OddPerfectSupport

example (N E : ℕ) (x : Position) (hx : x ∈ (squareBands.take 8)) :
    ¬Fits N E false x.1 x.2 :=
  squareBands_start x hx N E

end MetaMathlibExt.OddPerfectSupport
