/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BoundedTernary.SignCoefficients
public import Mathlib.Data.Nat.Squarefree
import MathlibExt.NumberTheory.DirichletCharacter.QuadraticDirichletCharacter
import MathlibExt.NumberTheory.DirichletCharacter.KroneckerJacobiOdd
import Mathlib.Tactic.FieldSimp

/-!
# Detecting split primes

For positive `n`, write `4n` as a square times a positive fundamental discriminant.
Pass to the primitive character inducing its quadratic character. Agreement on primes
away from `2n` suffices, regardless of the conductor.
-/

namespace MathlibExt.NumberTheory.BoundedTernary

open DirichletCharacter MetaMathlibExt

/-- At each prime not dividing `2n` that divides `m` to odd order, `n` is a square
modulo that prime. -/
@[expose] public def SplitIndex (n m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p.Coprime (2 * n) → Odd (m.factorization p) → IsSquare (n : ZMod p)

private lemma discriminant {n : ℕ} (hn : 0 < n) :
    ∃ D w : ℕ, 0 < D ∧ w ^ 2 * D = 4 * n ∧ IsFundamentalDiscriminant D := by
  obtain ⟨a, b, ha, _, he, hs⟩ := Nat.sq_mul_squarefree_of_pos hn
  have h := Int.squarefree_natCast.mpr hs
  rw [← he]
  by_cases h₁ : (a : ℤ) % 4 = 1
  · exact ⟨a, 2 * b, ha, by ring, Or.inl ⟨h, h₁⟩⟩
  have h₀ := Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two
  refine ⟨4 * a, b, by positivity, by ring, Or.inr ⟨a, by push_cast; rfl, h, ?_⟩⟩
  omega

private lemma raw_square {n D w p : ℕ} (he : w ^ 2 * D = 4 * n)
    (hp : p.Prime) (hc : p.Coprime (2 * n)) (h : kroneckerSym D p = 1) :
    IsSquare (n : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have h₂ := (Nat.coprime_mul_iff_right.mp hc).1
  have hd := hp.coprime_iff_not_dvd.mp h₂
  have hn : p ≠ 2 := by rintro rfl; exact hd dvd_rfl
  rw [kroneckerSym_eq_jacobiSym_of_odd _ _ (hp.odd_of_ne_two hn)] at h
  have h' : IsSquare (D : ZMod p) := by
    simpa using (ZMod.isSquare_of_jacobiSym_eq_one h : IsSquare ((D : ℤ) : ZMod p))
  obtain ⟨r, hr⟩ := h'
  have h₂' : (2 : ZMod p) ≠ 0 := by
    simpa using (mt (ZMod.natCast_eq_zero_iff 2 p).mp hd)
  have hm : (w : ZMod p) ^ 2 * D = 4 * (n : ZMod p) := by
    simpa using congrArg (fun m : ℕ => (m : ZMod p)) he
  refine ⟨w * r / 2, ?_⟩
  rw [hr] at hm
  field_simp
  linear_combination -hm

private lemma is_sign {D : ℕ} (χ : DirichletCharacter ℤ D) : χ.IsQuadratic := by
  intro a
  by_cases h : IsUnit a
  · exact Or.inr (Int.isUnit_iff.mp (h.map χ))
  · exact Or.inl (χ.map_nonunit h)

private lemma inducing {D : ℕ} [NeZero D] (χ : DirichletCharacter ℤ D) :
    let φ : DirichletCharacter ℂ D := χ.ringHomComp (Int.castRingHom ℂ)
    φ.primitiveCharacter.IsQuadratic := by
  intro φ
  apply MulChar.isQuadratic_iff_sq_eq_one.mpr
  apply changeLevel_injective φ.conductor_dvd_level
  rw [map_pow, changeLevel_primitiveCharacter, map_one]
  exact ((is_sign χ).comp (Int.castRingHom ℂ)).sq_eq_one

/-- For each positive `n`, either all indices split, or there is a primitive
sign character of level at most `4n` such that every positive index with nonzero
coefficient in its convolution with the constant sequence splits. -/
public theorem exists_split_character {n : ℕ} (hn : 0 < n) :
    (∀ m, SplitIndex n m) ∨ ∃ ψ : SignCharacter,
      ψ.χ.IsPrimitive ∧ ψ.q ≤ 4 * n ∧ ∀ m, 0 < m → ψ.coeff m ≠ 0 → SplitIndex n m := by
  obtain ⟨D, w, hD, he, hd⟩ := discriminant hn
  have : NeZero D := ⟨hD.ne'⟩
  have hraw := quadraticDirichletCharacter D hd
  rw [Int.natAbs_natCast] at hraw
  obtain ⟨χ, hχ, _⟩ := hraw
  let φ : DirichletCharacter ℂ D := χ.ringHomComp (Int.castRingHom ℂ)
  let ρ := φ.primitiveCharacter
  have hq : φ.conductor ∣ 4 * n := φ.conductor_dvd_level.trans ⟨w^2, he.symm.trans (mul_comm _ _)⟩
  have hc (p) (h : Nat.Coprime p (2 * n)) : p.Coprime D := by
    refine Nat.Coprime.of_dvd_right (show D ∣ 4 * n from ⟨w^2, he.symm.trans (mul_comm _ _)⟩) ?_
    rw [show 4 * n = 2 * (2 * n) by ring]
    exact (Nat.coprime_mul_iff_right.mp h).1.mul_right h
  have hs (p) (hp : Nat.Prime p) (h : p.Coprime (2 * n)) (ha : ρ p ≠ -1) :
      IsSquare (n : ZMod p) := by
    have h' := hc p h
    have hm : ρ p = (χ p : ℂ) := by
      have h₁ := φ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr h')
      simpa [ρ, φ, MulChar.ringHomComp_apply] using h₁
    apply raw_square he hp h
    rw [← hχ]
    rcases Int.isUnit_iff.mp (((ZMod.isUnit_iff_coprime _ _).mpr h').map χ) with he | he
    · exact he
    · exact (ha (by rw [hm, he]; simp)).elim
  by_cases hρ : ρ = 1
  · left
    intro m p hp h _
    have hu := (ZMod.isUnit_iff_coprime _ _).mpr ((hc p h).of_dvd_right φ.conductor_dvd_level)
    exact hs p hp h (by rw [hρ, MulChar.one_apply hu]; norm_num)
  · let ψ : SignCharacter := ⟨_, Nat.pos_of_ne_zero φ.conductor_ne_zero, ρ, hρ, inducing χ⟩
    refine Or.inr ⟨ψ, φ.primitiveCharacter_isPrimitive, Nat.le_of_dvd (by positivity) hq,
      fun m hm hm' p hp h he' => hs p hp h ?_⟩
    intro ha
    apply ψ.ne_neg_one hm.ne' hm' hp he'
    change (ρ p).re = -1
    rw [ha]
    simp

end MathlibExt.NumberTheory.BoundedTernary
