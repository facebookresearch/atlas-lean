/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
import MathlibExt.Algebra.Quaternion.RamifiedReducedTraceSets
import MathlibExt.Algebra.Quaternion.NonsplitPlaces

/-!
# Rule out rational conic points by an inert prime

## References

* K. Conrad, [*Quaternion algebras*](https://kconrad.math.uconn.edu/blurbs/ringtheory/quaternionalg.pdf), §3, Theorem 3.9, equation (3.3) and Example 3.11, p. 8.
-/

namespace Rat

/-- **An inert prime obstructs a rational norm equation.** Let $p$ be an odd prime and $D$
an integer that is not a square modulo $p$. If $x^2-Dy^2=p(z^2-Dw^2)$ over $\mathbb Q$,
then all four coordinates vanish.

Source: K. Conrad, [*Quaternion algebras*](https://kconrad.math.uconn.edu/blurbs/ringtheory/quaternionalg.pdf),
§3, Theorem 3.9 and equation (3.3), p. 8. -/
public theorem eq_zero_of_inert_norm_ratio {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) {D : ℤ}
    (hD : ¬ IsSquare (D : ZMod p)) {x y z w : ℚ}
    (h : x ^ 2 - D * y ^ 2 = p * (z ^ 2 - D * w ^ 2)) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hn : ¬(p : ℤ) ∣ D := fun hd ↦
    hD ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hd ▸ IsSquare.zero)
  have hD₀ : D ≠ 0 := fun H ↦ hn (H ▸ dvd_zero _)
  have hq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD₀
  have hr : (⟨p,hp⟩ : Nat.Primes) ∈ quaternionRamifiedPrimes D p := by
    apply (mem_quaternionRamifiedPrimes_iff_of_ne_two hDq hq _ hp₂).mpr
    refine Or.inr (Or.inl ⟨?_, ?_, ?_⟩)
    · rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hn]; decide
    · rw [padicValRat.self hp.one_lt]; decide
    · have H := residueUnitPart_pow_mul_intCast (p := p) (k := 0) hn
      simp only [pow_zero, one_mul] at H
      rwa [H]
  have he : x ^ 2 - D*y^2 - p*z^2 + D*p*w^2 = 0 := by linear_combination h
  have ⟨hx,hy,hz,hw⟩ := normForm_eq_zero_of_mem_quaternionRamifiedPrimes hDq hq hr
    (x₁ := (x : ℚ_[p])) (x₂ := (y : ℚ_[p])) (x₃ := (z : ℚ_[p])) (x₄ := (w : ℚ_[p]))
    (by exact_mod_cast he)
  exact_mod_cast And.intro hx (And.intro hy (And.intro hz hw))

/-- **The conic $x^2+y^2=3z^2$ has no rational projective point.** The zero triple is the
only rational solution of the homogeneous equation.

Source: K. Conrad, [*Quaternion algebras*](https://kconrad.math.uconn.edu/blurbs/ringtheory/quaternionalg.pdf),
§3, Example 3.11, p. 8, specialized to $p=3$ with one norm coordinate zero. -/
public theorem sq_add_sq_eq_three_mul_sq {x y z : ℚ} :
    x ^ 2 + y ^ 2 = 3 * z ^ 2 ↔ x = 0 ∧ y = 0 ∧ z = 0 := by
  constructor
  · intro h
    have ⟨hx, hy, hz, _⟩ := eq_zero_of_inert_norm_ratio Nat.prime_three (by decide)
      (D := -1) (by norm_num [ZMod.exists_sq_eq_neg_one_iff])
      (x := x) (y := y) (z := z) (w := 0) (by simpa using h)
    exact ⟨hx, hy, hz⟩
  · rintro ⟨rfl, rfl, rfl⟩; norm_num

end Rat
