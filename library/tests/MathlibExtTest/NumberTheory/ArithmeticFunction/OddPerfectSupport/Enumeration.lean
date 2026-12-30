/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.Enumeration

/-! # Tightening the two-place interval with the reservation -/

namespace MetaMathlibExt.OddPerfectSupport

private def terms : List Term :=
  [⟨5, 2, true⟩, ⟨7, 13, false⟩, ⟨31, 7, false⟩, ⟨11, 11, false⟩,
    ⟨13, 11, false⟩, ⟨17, 9, false⟩, ⟨19, 7, false⟩, ⟨953, 3, false⟩]

example : required false terms = 2365481761 := by decide
example : lastBase (interval false terms) 2 (required false terms) = 1431757 := by decide +kernel
example : lastBase (interval false terms) 2 0 = 2861782 := by decide +kernel
example : firstBase (interval false terms) 2 954 (required false terms) = 1430891 :=
  by decide +kernel

end MetaMathlibExt.OddPerfectSupport
