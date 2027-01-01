/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.MvPolynomial.ClearSubstitution

open MvPolynomial

-- Two independent denominators in the substitution X/Y + Y/X.
example : ∃ a b : MvPolynomial Bool ℚ, ∀ x : Bool → ℚ,
    (∀ i, x i ≠ 0) → eval x b ≠ 0 ∧
      x true / x false + x false / x true = eval x a / eval x b := by
  obtain ⟨a, b, h⟩ := exists_fraction_after_substitution (K := ℚ)
    (fun i : Bool => X i) (fun i => X (!i)) (X true + X false)
  refine ⟨a, b, fun x hx => ?_⟩
  simpa using h x (fun i _ => by simpa using hx (!i))
