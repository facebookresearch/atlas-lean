/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.NumberTheory.Divisors
public import MathlibExt.NumberTheory.SuperFibocatalan
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Multiplicity

/-!
# Exact powers of Lucas atoms in Lucas factorials

For any divisor-product factorization of the Lucas polynomials, this module proves
that the exponent of the atom indexed by `d ≥ 2` in `lucasFactorial n` is `n / d`.
Specialization to geometric sums and cyclotomic polynomials gives the upper bound;
the divisor-product identity gives the lower bound. It also proves the floor
inequality for rational quotients of arbitrary integers, extending the nonzero-denominator
case from the source to `d = 0` using Lean's totalised rational division (`x / 0 = 0`).

## References

* [K. Killpatrick, *Super FiboCatalan Numbers and Their Lucas Analogues*
  (§2, Lemma 2, p. 5)][killpatrick2025superfibocatalan] (quoting Sagan and Tirrell, Lemma 3.1).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.SuperFibocatalanWanted

private noncomputable def specialize : MvPolynomial (Fin 2) ℤ →+* Polynomial ℚ :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (Int.castRingHom ℚ))
    (fun i => if i = 0 then Polynomial.X + 1 else -Polynomial.X)

private theorem specialize_lucasPoly (n : ℕ) :
    specialize (lucasPoly n) = ∑ i ∈ Finset.range n, Polynomial.X ^ i := by
  induction n using Nat.twoStepInduction with
  | zero => simp [lucasPoly]
  | one => simp [lucasPoly]
  | more n ih₀ ih₁ =>
    rw [lucasPoly, map_add, map_mul, map_mul, ih₀, ih₁]
    have h₀ : specialize (MvPolynomial.X 0) = Polynomial.X + 1 := by
      simp [specialize]
    have h₁ : specialize (MvPolynomial.X 1) = -Polynomial.X := by
      simp [specialize]
    rw [h₀, h₁]
    simp only [Finset.sum_range_succ, pow_succ]
    ring

private theorem specialize_atom (P : ℕ → MvPolynomial (Fin 2) ℤ)
    (hP : ∀ n, 1 ≤ n → lucasPoly n = ∏ d ∈ n.divisors, P d)
    (n : ℕ) (hn : 2 ≤ n) : specialize (P n) = Polynomial.cyclotomic n ℚ := by
  have h₁ : specialize (P 1) = 1 := by
    simpa [lucasPoly] using (congrArg specialize (hP 1 le_rfl)).symm
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn₀ : n ≠ 0 := by omega
    have hn₁ : n ≠ 1 := by omega
    have hmem : n ∈ n.divisors.erase 1 := by simp [Nat.mem_divisors, hn₀, hn₁]
    have heq : specialize (lucasPoly n) =
        ∏ i ∈ n.divisors.erase 1, specialize (P i) := by
      rw [hP n (by omega), map_prod,
        ← Finset.prod_erase_mul _ _ (Nat.one_mem_divisors.mpr hn₀), h₁, mul_one]
    have hrest : (∏ i ∈ (n.divisors.erase 1).erase n, specialize (P i)) =
        ∏ i ∈ (n.divisors.erase 1).erase n, Polynomial.cyclotomic i ℚ := by
      apply Finset.prod_congr rfl
      intro i hi
      simp only [Finset.mem_erase, Nat.mem_divisors] at hi
      have hi₀ : i ≠ 0 := by
        intro h
        simp [h, hn₀] at hi
      exact ih i ((Nat.le_of_dvd (by omega) hi.2.2.1).lt_of_ne hi.1) (by omega)
    rw [specialize_lucasPoly, ← Polynomial.prod_cyclotomic_eq_geom_sum (by omega) ℚ,
      ← Finset.prod_erase_mul _ _ hmem, ← Finset.prod_erase_mul _ _ hmem, hrest] at heq
    exact (mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr
      (fun i _ => Polynomial.cyclotomic_ne_zero i ℚ)) heq).symm

private theorem lucasFactorial_succ (n : ℕ) :
    lucasFactorial (n + 1) = lucasFactorial n * lucasPoly (n + 1) := by
  exact Finset.prod_Icc_succ_top (by omega) _

private theorem atom_pow_dvd (P : ℕ → MvPolynomial (Fin 2) ℤ)
    (hP : ∀ n, 1 ≤ n → lucasPoly n = ∏ d ∈ n.divisors, P d)
    (d n : ℕ) : P d ^ (n / d) ∣ lucasFactorial n := by
  induction n with
  | zero => simp [lucasFactorial]
  | succ n ih =>
    rw [lucasFactorial_succ, Nat.succ_div]
    by_cases h : d ∣ n + 1
    · rw [ite_eq_left h, pow_succ]
      apply mul_dvd_mul ih
      rw [hP (n + 1) (by omega)]
      exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨h, by omega⟩)
    · simpa [h] using dvd_mul_of_dvd_left ih (lucasPoly (n + 1))

private theorem cyclotomic_emultiplicity (d e : ℕ) (hd : 0 < d) :
    emultiplicity (Polynomial.cyclotomic d ℚ) (Polynomial.cyclotomic e ℚ) =
      if e = d then 1 else 0 := by
  have hirr := Polynomial.cyclotomic.irreducible_rat hd
  by_cases h : e = d
  · subst e
    simpa using (hirr.finiteMultiplicity_of_not_isUnit hirr.not_isUnit).emultiplicity_self
  · rw [ite_eq_right h, emultiplicity_eq_zero]
    intro hdiv
    exact hirr.not_isUnit ((Polynomial.cyclotomic.isCoprime_rat (Ne.symm h)).isUnit_of_dvd hdiv)

private theorem specialize_lucasPoly_emultiplicity (d n : ℕ) (hd : 2 ≤ d) (hn : 0 < n) :
    emultiplicity (Polynomial.cyclotomic d ℚ) (specialize (lucasPoly n)) =
      if d ∣ n then 1 else 0 := by
  rw [specialize_lucasPoly, ← Polynomial.prod_cyclotomic_eq_geom_sum hn ℚ,
    Finset.emultiplicity_prod (Polynomial.cyclotomic.irreducible_rat (n := d) (by omega)).prime]
  simp_rw [cyclotomic_emultiplicity d _ (by omega)]
  simp [Nat.mem_divisors, hn.ne', show d ≠ 1 by omega]

private theorem specialize_lucasFactorial_emultiplicity (d n : ℕ) (hd : 2 ≤ d) :
    emultiplicity (Polynomial.cyclotomic d ℚ) (specialize (lucasFactorial n)) =
      (n / d : ℕ) := by
  induction n with
  | zero =>
    simp [lucasFactorial, emultiplicity_of_one_right
      (Polynomial.cyclotomic.irreducible_rat (n := d) (by omega)).not_isUnit]
  | succ n ih =>
    rw [lucasFactorial_succ, map_mul,
      emultiplicity_mul (Polynomial.cyclotomic.irreducible_rat (n := d) (by omega)).prime,
      ih, specialize_lucasPoly_emultiplicity d (n + 1) hd (by omega), Nat.succ_div]
    split_ifs <;> simp

/-- **Exact power of a Lucas atom dividing a Lucas factorial.** Let $\{n\}$ denote the Lucas
polynomials in $s$ and $t$ with integer coefficients ($\{0\} = 0$, $\{1\} = 1$,
$\{n+2\} = s\{n+1\} + t\{n\}$) and let $\{n\}! = \{1\}\{2\} \cdots \{n\}$ be the Lucas factorial.
For any function $P : \mathbb{N} \to \mathbb{Z}[s, t]$ satisfying
$\{n\} = \prod_{d \mid n} P(d)$ for every $n \ge 1$:
(1) for all natural numbers $d \ge 2$ and $n$, $P(d)^{\lfloor n/d \rfloor}$ divides $\{n\}!$ and
$P(d)^{\lfloor n/d \rfloor + 1}$ does not;
(2) for all integers $m$, $n$, and $d$,
$\lfloor m/d \rfloor + \lfloor n/d \rfloor \le \lfloor (m+n)/d \rfloor$, with quotients taken in
the rationals and division by zero defined as zero.

Source: [K. Killpatrick, *Super FiboCatalan Numbers and Their Lucas Analogues*
(§2, Lemma 2, p. 5)][killpatrick2025superfibocatalan] (quoting Sagan and Tirrell, Lemma 3.1)
for (1) and the $d \neq 0$ case of (2); the $d = 0$ case of (2) is a Lean extension derived here
using totalised rational division ($x / 0 = 0$). -/
public theorem lucasAtom_pow_dvd_lucasFactorial (P : ℕ → MvPolynomial (Fin 2) ℤ)
    (hP : ∀ n, 1 ≤ n → lucasPoly n = ∏ d ∈ n.divisors, P d) :
    (∀ d n : ℕ, 2 ≤ d →
      P d ^ (n / d) ∣ lucasFactorial n ∧ ¬ P d ^ (n / d + 1) ∣ lucasFactorial n) ∧
    ∀ m n d : ℤ, ⌊(m : ℚ) / d⌋ + ⌊(n : ℚ) / d⌋ ≤ ⌊((m + n : ℤ) : ℚ) / d⌋ := by
  constructor
  · intro d n hd
    refine ⟨atom_pow_dvd P hP d n, ?_⟩
    intro hdiv
    have hmap := map_dvd specialize hdiv
    rw [map_pow, specialize_atom P hP d hd] at hmap
    have hle := le_emultiplicity_of_pow_dvd hmap
    rw [specialize_lucasFactorial_emultiplicity d n hd] at hle
    exact (not_le_of_gt (by exact_mod_cast Nat.lt_succ_self (n / d))) hle
  · intro m n d
    simpa only [Int.cast_add, add_div] using
      Int.le_floor_add ((m : ℚ) / d) ((n : ℚ) / d)

end MathlibExt.NumberTheory.SuperFibocatalanWanted
