/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.HeckeTypeStable

/-! Tests for `MathlibExt.NumberTheory.ModularForms.HeckeTypeStable`. -/

open CongruenceSubgroup ModularForm Matrix

namespace HeckeTypeStableTest

#check @ModularForm.HasNebentypus.heckeTGamma1

-- At level `4` and `p = 3`, `T_3` is the double coset operator of `(1 0; 0 3)` for `Γ₁(4)`.
example (k : ℤ) (f : ModularForm ((Gamma1 4).map (SpecialLinearGroup.mapGL ℝ)) k) :
    ModularForm.heckeTGamma1 (N := 4) Nat.prime_three f =
      ModularForm.doubleCosetMap _
        (CuspForm.intMatrixToGL !![1, 0; 0, ((3 : ℕ) : ℤ)]
          (CuspForm.det_diag_ne_zero Nat.prime_three)) f :=
  rfl

-- `T_3` on level `4` preserves type `(k, ε)` for every Dirichlet character `ε` modulo `4`: `3`
-- is a prime not dividing `4`.
example (k : ℤ) (ε : DirichletCharacter ℂ 4)
    (f : ModularForm ((Gamma1 4).map (SpecialLinearGroup.mapGL ℝ)) k)
    (hf : HasNebentypus ε f) :
    HasNebentypus ε (ModularForm.heckeTGamma1 (N := 4) Nat.prime_three f) :=
  hf.heckeTGamma1 Nat.prime_three (by norm_num)

-- The operators compose: `T_5 (T_3 f)` on level `4` is again of type `(k, ε)`, so the `T_p` for
-- the primes `p ∤ 4` act on the forms of type `(k, ε)`.
example (k : ℤ) (ε : DirichletCharacter ℂ 4)
    (f : ModularForm ((Gamma1 4).map (SpecialLinearGroup.mapGL ℝ)) k)
    (hf : HasNebentypus ε f) :
    HasNebentypus ε (ModularForm.heckeTGamma1 (N := 4) Nat.prime_five
      (ModularForm.heckeTGamma1 (N := 4) Nat.prime_three f)) :=
  (hf.heckeTGamma1 Nat.prime_three (by norm_num)).heckeTGamma1 Nat.prime_five (by norm_num)

end HeckeTypeStableTest
