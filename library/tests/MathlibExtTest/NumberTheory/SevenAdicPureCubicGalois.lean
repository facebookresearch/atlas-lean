/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SevenAdicPureCubicGalois

#print axioms MathlibExt.NumberTheory.seven_adic_pure_cubic_galois

open Polynomial in
/-- The rational root field of `X^3 - 2` is not Galois over `ℚ`. -/
example : ∃ h : Irreducible (X^3 - C (2:ℚ)),
    letI : Fact (Irreducible (X^3 - C (2:ℚ))) := ⟨h⟩
    ¬IsGalois ℚ (AdjoinRoot (X^3 - C (2:ℚ))) := by
  obtain ⟨h, _, hQ, _⟩ := MathlibExt.NumberTheory.seven_adic_pure_cubic_galois
  exact ⟨h, hQ⟩

open Polynomial in
/-- The seven-adic root field of `X^3 - 2` is Galois over `ℚ_[7]`. -/
example : letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    ∃ k : Irreducible (X^3 - C (2:ℚ_[7])),
    letI : Fact (Irreducible (X^3 - C (2:ℚ_[7]))) := ⟨k⟩
    IsGalois ℚ_[7] (AdjoinRoot (X^3 - C (2:ℚ_[7]))) := by
  obtain ⟨_, k, _, hP, _⟩ := MathlibExt.NumberTheory.seven_adic_pure_cubic_galois
  exact ⟨k, hP⟩
