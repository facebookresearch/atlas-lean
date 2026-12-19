/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Data.Int.Lemmas

/-!
# Detecting polynomial factorizations using prime values

## References

* Keith Conrad, [*Patterns in primes*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/prime-patterns-1.pdf#page=4),
  November 2026 version, Theorem 2.8, p. 4.
-/

namespace Polynomial

private theorem sq_eq_one_of_abs_one {a : ℤ} (ha : a.natAbs = 1) : a ^ 2 = 1 := by
  simpa using (Int.natAbs_eq_iff_sq_eq (a := a) (b := 1)).mp ha

/-- **A prime-value obstruction to factorization.** Let $f$ be an integer polynomial of degree
$d\ge1$. If $|f(n)|$ is $1$ or prime at more than $2d$ distinct integers $n$, then $f$ cannot
be the product of two integer polynomials both of degree less than $d$.

Source: Keith Conrad, [*Patterns in primes*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/prime-patterns-1.pdf#page=4),
Theorem 2.8, p. 4. -/
public theorem not_factor_of_many_prime_or_unit_values {f : ℤ[X]} (hf : 0 < f.natDegree)
    (s : Finset ℤ) (hs : 2 * f.natDegree < s.card)
    (hv : ∀ a ∈ s, (f.eval a).natAbs = 1 ∨ (f.eval a).natAbs.Prime) :
    ¬ ∃ g h : ℤ[X], g.natDegree < f.natDegree ∧ h.natDegree < f.natDegree ∧ f = g * h := by
  rintro ⟨g, h, hg, hh, rfl⟩
  have hne : g * h ≠ 0 := fun he ↦ by simp [he] at hf
  obtain ⟨hg₀, hh₀⟩ := mul_ne_zero_iff.mp hne
  rw [natDegree_mul hg₀ hh₀] at hg hh hs
  let P := (g ^ 2 - 1) * (h ^ 2 - 1)
  have hev (i) (hi : i ∈ s) : P.eval i = 0 := by
    have hv' := hv i hi
    rw [eval_mul, Int.natAbs_mul] at hv'
    have hor : (g.eval i).natAbs = 1 ∨ (h.eval i).natAbs = 1 := by
      rcases hv' with e | e
      · exact Or.inl (Nat.dvd_one.mp (e ▸ Nat.dvd_mul_right _ _))
      · exact (Nat.prime_mul_iff.mp e).elim (fun h ↦ Or.inr h.2) (fun h ↦ Or.inl h.2)
    simp only [P, eval_mul, eval_sub, eval_pow, eval_one, mul_eq_zero, sub_eq_zero]
    exact hor.imp sq_eq_one_of_abs_one sq_eq_one_of_abs_one
  have hdeg (p : ℤ[X]) : (p ^ 2 - 1).natDegree ≤ 2 * p.natDegree := by
    exact (natDegree_sub_le (p ^ 2) 1).trans (max_le (natDegree_pow_le (p := p)) (by simp))
  have hp : P = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P s hev
    ((natDegree_mul_le_of_le (hdeg g) (hdeg h)).trans_lt (by omega))
  rcases mul_eq_zero.mp hp with H | H <;> apply sub_eq_zero.mp at H <;>
    apply_fun natDegree at H <;> simp [natDegree_pow] at H <;> omega

end Polynomial
