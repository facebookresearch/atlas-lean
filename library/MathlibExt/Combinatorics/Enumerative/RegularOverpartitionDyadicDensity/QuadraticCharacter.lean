/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.RegularOverpartitionDyadicDensity.CuspLimit
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# The quadratic multiplier of the theta product

For an odd prime modulus the fourth power of the finite square sum is independent
of the nonzero multiplier. At primes away from six, scaling this multiplier by
`3 * 2^α` for positive `α` introduces a character built from levels three, four, and eight.
-/

namespace MetaMathlibExt.RegularOverpartitionDyadicDensity

open ZMod MulChar DirichletCharacter

section
variable {p : ℕ} [Fact p.Prime]

private noncomputable abbrev eta (p : ℕ) [Fact p.Prime] :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

private theorem squareSum_shift (hp : p ≠ 2) {b : ZMod p} (hb : b ≠ 0) :
    squareSum b = gaussSum (eta p) (stdAddChar.mulShift b) := by
  let ψ := stdAddChar.mulShift b
  have hψ : ψ ≠ 1 := isPrimitive_stdAddChar p hb
  have hF : ringChar (ZMod p) ≠ 2 := by rwa [ringChar_zmod_n]
  change ∑ r : ZMod p, ψ (r ^ 2) = _
  rw [← Finset.sum_fiberwise Finset.univ (fun r : ZMod p => r ^ 2) (fun r => ψ (r ^ 2))]
  conv_rhs => rw [← add_zero (gaussSum _ _), gaussSum, ← AddChar.sum_eq_zero_of_ne_one hψ,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => ψ a) (fun r hr => by rw [(Finset.mem_filter.mp hr).2]),
    Finset.sum_const, nsmul_eq_mul, ← add_one_mul]
  have hc := congrArg (Int.cast : ℤ → ℂ) (quadraticChar_card_sqrts hF a)
  rw [Set.toFinset_ofPred] at hc
  push_cast at hc
  exact congrArg (· * ψ a) hc

/-- For an odd prime `p` and a nonzero multiplier `b`, the fourth power of
the square sum is `p²`. -/
public theorem squareSum_fourth (hp : p ≠ 2) {b : ZMod p} (hb : b ≠ 0) :
    squareSum b ^ 4 = (p : ℂ) ^ 2 := by
  have hF : ringChar (ZMod p) ≠ 2 := by rwa [ringChar_zmod_n]
  have hn : eta p ≠ 1 :=
    (ringHomComp_ne_one_iff (f := Int.castRingHom ℂ) Int.cast_injective).mpr
      (quadraticChar_ne_one hF)
  have hs : eta p (-1) ^ 2 = 1 := by
    change (↑(quadraticChar (ZMod p) (-1)) : ℂ) ^ 2 = 1
    exact_mod_cast quadraticChar_sq_one (neg_ne_zero.mpr (one_ne_zero (α := ZMod p)))
  rw [squareSum_shift hp hb, show 4 = 2 * 2 from rfl, pow_mul,
    gaussSum_sq hn ((quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ))
      (AddChar.IsPrimitive.of_ne_one (isPrimitive_stdAddChar p hb)),
    mul_pow, hs, one_mul, card]

/-- For `p` an odd prime and both `h,b` nonzero modulo `p`, scaling the
multiplier by `h` multiplies the square sum by the quadratic character at `h`. -/
public theorem squareSum_scale (hp : p ≠ 2) {h b : ZMod p} (hh : h ≠ 0) (hb : b ≠ 0) :
    squareSum (h * b) = (quadraticChar (ZMod p) h : ℂ) * squareSum b := by
  have shift {x : ZMod p} (hx : x ≠ 0) :
      squareSum x = eta p x * gaussSum (eta p) stdAddChar := by
    rw [squareSum_shift hp hx]
    have he := gaussSum_mulShift_eq (eta p) stdAddChar (Units.mk0 x hx)
    have heq : (eta p).IsQuadratic :=
      (quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)
    rw [heq.inv] at he
    exact he
  rw [shift (mul_ne_zero hh hb), shift hb, map_mul, mul_assoc]
  rfl

end

/-- At level `N` divisible by 24 and for a positive exponent `α`, there is an even
integer character giving the quadratic symbol of `3 * 2^α` at every odd prime
coprime to `N`. -/
public theorem theta_character {N α : ℕ} (hN : 24 ∣ N) (hα : 0 < α) :
    ∃ ε : DirichletCharacter ℤ N, ε (-1) = 1 ∧
      ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → p.Coprime N →
        ε p = quadraticChar (ZMod p) (3 * 2 ^ α) := by
  have h3 := dvd_trans (show 3 ∣ 24 by decide) hN
  have h4 := dvd_trans (show 4 ∣ 24 by decide) hN
  have h8 := dvd_trans (show 8 ∣ 24 by decide) hN
  let ε := changeLevel h4 χ₄ * changeLevel h3 (quadraticChar (ZMod 3)) *
    (changeLevel h8 χ₈) ^ α
  have val {n : ℤ} (hn : IsCoprime n N) :
      ε n = χ₄ n * quadraticChar (ZMod 3) n * χ₈ n ^ α := by
    simp only [ε, MulChar.mul_apply, MulChar.pow_apply' _ hα.ne',
      changeLevel_eq_cast_of_dvd' _ _ hn]
  refine ⟨ε, ?_, ?_⟩
  · have he := val (n := -1) (by exact ⟨-1, 0, by ring⟩)
    rw [χ₄_int_eq_if_mod_four, χ₈_int_eq_if_mod_eight] at he
    push_cast at he
    rw [
      quadraticChar_neg_one (F := ZMod 3) (by rw [ringChar_zmod_n]; decide), card,
      χ₄_nat_eq_if_mod_four] at he
    norm_num at he
    exact he
  intro p hp h2 hc
  have he := val (Nat.isCoprime_iff_coprime.mpr hc)
  have hrec := legendreSym.quadratic_reciprocity' (p := 3) (q := p) (by decide) h2
  rw [show 3 / 2 = 1 from rfl, one_mul, ← χ₄_eq_neg_one_pow (hp.out.eq_two_or_odd.resolve_left h2)]
    at hrec
  have hs := legendreSym.at_two (p := p) h2
  simp only [legendreSym, Int.cast_natCast, Int.cast_ofNat, Nat.cast_ofNat] at hs hrec he
  rw [he, map_mul, map_pow, hrec, hs]

end MetaMathlibExt.RegularOverpartitionDyadicDensity
