/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ClassNumberBernoulliEulerCongruenceEisensteinTwistTorsion

/-!
# Tests for the torsion of `y² = x³ + λ²/4` over `ℚ(ζ₃)`

Consequences of `MetaMathlibExt.eisensteinTwist_torsion`: the points `(0, ±λ/2)` have order
exactly `3`, every point with nonzero `x`-coordinate has infinite order, there is no point of
order `2`, and there are exactly three torsion points.
-/

@[expose] public section

namespace MathlibExtTest.NumberTheory.ClassNumberBernoulliEulerCongruenceEisensteinTwistTorsion

open NumberField WeierstrassCurve.Affine

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K] [DecidableEq K]

/-- The curve `y² = x³ + λ²/4` of the theorem. -/
abbrev twistCurve (lam : 𝓞 K) : WeierstrassCurve K := ⟨0, 0, 0, 0, (lam : K) ^ 2 / 4⟩

/-- The point `(0, λ/2)` has order exactly `3`. -/
theorem addOrderOf_zero_half (lam : 𝓞 K) (hlam : (3 : 𝓞 K) ∣ lam - 1) (ℓ : ℕ)
    (hℓ : ℓ.Prime) (hN : Algebra.norm ℤ lam = ℓ)
    (h : (twistCurve lam).toAffine.Nonsingular 0 ((lam : K) / 2)) :
    addOrderOf (Point.some 0 ((lam : K) / 2) h : (twistCurve lam).toAffine.Point) = 3 := by
  obtain ⟨-, h2, -⟩ := MetaMathlibExt.eisensteinTwist_torsion K lam hlam ℓ hℓ hN
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact addOrderOf_eq_prime ((h2 _).2 (Or.inr (Or.inl ⟨h, rfl⟩))) (Point.some_ne_zero h)

/-- The point `(0, -λ/2)` has finite order. -/
theorem isOfFinAddOrder_zero_neg_half (lam : 𝓞 K) (hlam : (3 : 𝓞 K) ∣ lam - 1) (ℓ : ℕ)
    (hℓ : ℓ.Prime) (hN : Algebra.norm ℤ lam = ℓ)
    (h : (twistCurve lam).toAffine.Nonsingular 0 (-(lam : K) / 2)) :
    IsOfFinAddOrder (Point.some 0 (-(lam : K) / 2) h : (twistCurve lam).toAffine.Point) := by
  obtain ⟨h1, h2, -⟩ := MetaMathlibExt.eisensteinTwist_torsion K lam hlam ℓ hℓ hN
  exact (h1 _).2 ((h2 _).2 (Or.inr (Or.inr ⟨h, rfl⟩)))

/-- A point with nonzero `x`-coordinate has infinite order. -/
theorem not_isOfFinAddOrder_of_ne_zero (lam : 𝓞 K) (hlam : (3 : 𝓞 K) ∣ lam - 1) (ℓ : ℕ)
    (hℓ : ℓ.Prime) (hN : Algebra.norm ℤ lam = ℓ) {x y : K}
    (h : (twistCurve lam).toAffine.Nonsingular x y) (hx : x ≠ 0) :
    ¬IsOfFinAddOrder (Point.some x y h : (twistCurve lam).toAffine.Point) := by
  obtain ⟨h1, h2, -⟩ := MetaMathlibExt.eisensteinTwist_torsion K lam hlam ℓ hℓ hN
  intro hP
  rcases (h2 _).1 ((h1 _).1 hP) with h0 | ⟨_, e⟩ | ⟨_, e⟩
  · exact Point.some_ne_zero h h0
  · exact hx (Point.some.inj e).1
  · exact hx (Point.some.inj e).1

/-- There is no point of order `2`. -/
theorem eq_zero_of_two_nsmul_eq_zero (lam : 𝓞 K) (hlam : (3 : 𝓞 K) ∣ lam - 1) (ℓ : ℕ)
    (hℓ : ℓ.Prime) (hN : Algebra.norm ℤ lam = ℓ) (P : (twistCurve lam).toAffine.Point)
    (hP : 2 • P = 0) : P = 0 := by
  obtain ⟨h1, -, -⟩ := MetaMathlibExt.eisensteinTwist_torsion K lam hlam ℓ hℓ hN
  have h3 : 3 • P = 0 := (h1 P).1 (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨2, by norm_num, hP⟩)
  calc P = 3 • P - 2 • P := by rw [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul]; abel
    _ = 0 := by rw [h3, hP, sub_zero]

/-- There are exactly three torsion points. -/
theorem card_torsion (lam : 𝓞 K) (hlam : (3 : 𝓞 K) ∣ lam - 1) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hN : Algebra.norm ℤ lam = ℓ) :
    Nat.card {P : (twistCurve lam).toAffine.Point // IsOfFinAddOrder P} = 3 :=
  (MetaMathlibExt.eisensteinTwist_torsion K lam hlam ℓ hℓ hN).2.2

end MathlibExtTest.NumberTheory.ClassNumberBernoulliEulerCongruenceEisensteinTwistTorsion
