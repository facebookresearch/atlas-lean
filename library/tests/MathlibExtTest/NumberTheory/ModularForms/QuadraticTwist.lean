/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.ModularForms.QuadraticTwist

/-! Tests for `MathlibExt.NumberTheory.ModularForms.QuadraticTwist`. -/

open CongruenceSubgroup ModularFormClass

namespace MathlibExtTest.QuadraticTwist

-- The twist is normalized, and its `T_p`-eigenvalue for `p ∤ lcm(N, d²)` is its `p`-th coefficient.
example {N d : ℕ} [NeZero N] [NeZero d] {f : CuspForm (Gamma0 N) 2}
    (hf : CuspForm.IsGamma0Newform f) {χ : DirichletCharacter ℂ d} (hχ : χ.IsPrimitive)
    (hquad : χ.IsQuadratic) :
    ∃ h : CuspForm (Gamma0 (Nat.lcm N (d ^ 2))) 2, ⇑h = CuspForm.twistFun 2 f χ ∧
      qCoeff h 1 = 1 ∧ ∀ (p : ℕ) (hp : p.Prime) (hpL : ¬ p ∣ Nat.lcm N (d ^ 2)),
        CuspForm.heckeTLin 2 hp hpL h = qCoeff h p • h := by
  obtain ⟨h, heq, hcoeff, hT⟩ := hf.exists_twistFun_heckeTLin hχ hquad
  refine ⟨h, heq, ?_, fun p hp hpL => ?_⟩
  · rw [hcoeff 1 le_rfl, hf.2.1, Nat.cast_one, map_one, one_mul]
  · rw [hcoeff p hp.one_le, hT p hp hpL]

-- Here `d²` divides `N`, so the level does not rise: for `N = 27` and `d = 3` the twist is a cusp
-- form on `Γ₀(27)`, and its coefficients at the positive multiples of `3` are `0`.
example {f : CuspForm (Gamma0 27) 2} (hf : CuspForm.IsGamma0Newform f)
    {χ : DirichletCharacter ℂ 3} (hχ : χ.IsPrimitive) (hquad : χ.IsQuadratic) :
    ∃ h : CuspForm (Gamma0 27) 2, ⇑h = CuspForm.twistFun 2 f χ ∧
      ∀ n : ℕ, 1 ≤ n → qCoeff h (3 * n) = 0 := by
  obtain ⟨h, heq, hcoeff, -⟩ := hf.exists_twistFun_heckeTLin hχ hquad
  refine ⟨h, heq, fun n hn => (hcoeff (3 * n) (by omega)).trans ?_⟩
  rw [show ((3 * n : ℕ) : ZMod 3) = 0 from (ZMod.natCast_eq_zero_iff _ _).2 (Dvd.intro n rfl),
    MulChar.map_zero, zero_mul]

-- Boundary case `d = 1`: twisting by the trivial character modulo `1` changes neither the level nor
-- the coefficients.
example {N : ℕ} [NeZero N] {f : CuspForm (Gamma0 N) 2} (hf : CuspForm.IsGamma0Newform f) :
    ∃ h : CuspForm (Gamma0 (Nat.lcm N (1 ^ 2))) 2, Nat.lcm N (1 ^ 2) = N ∧
      ⇑h = CuspForm.twistFun 2 f (1 : DirichletCharacter ℂ 1) ∧
      ∀ n : ℕ, 1 ≤ n → qCoeff h n = qCoeff f n := by
  obtain ⟨h, heq, hcoeff, -⟩ := hf.exists_twistFun_heckeTLin
    (χ := (1 : DirichletCharacter ℂ 1)) DirichletCharacter.isPrimitive_one_level_one
    fun a => Or.inr (Or.inl (MulChar.one_apply (isUnit_of_subsingleton a)))
  refine ⟨h, by simp, heq, fun n hn => ?_⟩
  rw [hcoeff n hn, MulChar.one_apply (isUnit_of_subsingleton _), one_mul]

end MathlibExtTest.QuadraticTwist
