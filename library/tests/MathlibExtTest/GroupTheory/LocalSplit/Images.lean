/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.LocalSplit.Images

open LocalSplit

example : plus * plus = plus ∧ minus * minus = minus ∧ alt * alt = alt :=
  ⟨plus_idem, minus_idem, alt_idem⟩

example : basisElem w * torus = plus - minus := by
  rw [← plus_add_minus, mul_add, w_plus, w_minus, sub_eq_add_neg]
