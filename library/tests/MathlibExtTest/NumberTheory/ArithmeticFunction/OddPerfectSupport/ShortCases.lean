/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.ShortCases

/-! # Using an exact exponent check -/

namespace MetaMathlibExt.OddPerfectSupport

example : Excludes false (startAt 28) := short_cases 28 (by decide)

end MetaMathlibExt.OddPerfectSupport
