/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.KourovkaExactFactorizationDivisibilityWanted

namespace MathlibExt.Algebra.KourovkaExactFactorizationDivisibilityWanted

/-- The statement is proved and available under its name. -/
example : ¬ conjecture := conjecture_refuted

/-- `A₄` has `12` elements and `S1`, `S2`, `S3` have `2`, `2` and `3` of them, so the `12`
products `x * y * z` can fill `A₄`. -/
example : Fintype.card G4 = 12 ∧ S1.card = 2 ∧ S2.card = 2 ∧ S3.card = 3 := by decide

/-- The factorization `A₄ = S1 * S2 * S3` is exact. -/
example : IsExactThreeFactorization (S1 : Set G4) (S2 : Set G4) (S3 : Set G4) := exact_A4

/-- The middle set `S2` has `2` elements while the group it generates has `3`; `2` does not
divide `3`. -/
example : (S2 : Set G4).ncard = 2 ∧ Nat.card ↥(Subgroup.closure (S2 : Set G4)) = 3 ∧ ¬ (2 ∣ 3) :=
  ⟨ncard_S2, card_closure_S2, by decide⟩

end MathlibExt.Algebra.KourovkaExactFactorizationDivisibilityWanted
