/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.SquareMiddle

/-! # An exclusion for the square of five -/

namespace MetaMathlibExt.OddPerfectSupport

example (N E : ℕ) (x : Position) (hx : x ∈ ((squareBands.drop 8).take 64)) :
    ¬Fits N E false x.1 x.2 :=
  squareBands_middle x hx N E

end MetaMathlibExt.OddPerfectSupport
