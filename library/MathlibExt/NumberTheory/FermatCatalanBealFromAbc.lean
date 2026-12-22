/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/Wikipedia/FermatCatalanConjecture.lean` and
`FormalConjectures/Wikipedia/BealConjecture.lean` (google-deepmind/formal-conjectures, commit
052e41081fc7cd924311c33dbde51b56b2d6dd40), for the Fermat–Catalan set and the Beal condition:
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import MathlibExt.NumberTheory.AbcConjecture
import Mathlib.NumberTheory.FLT.Three
import Mathlib.Tactic.IntervalCases

/-!
# Fermat–Catalan and Beal finiteness from the abc conjecture

Both results assume `MetaMathlibExt.AbcConjecture`. They count ordered triples of powers
$(a^m, b^n, c^k)$ satisfying $a^m + b^n = c^k$ with positive bases and exponents and
$\gcd(a,b) = 1$. Different choices of bases and exponents giving the same triple count once.
For Fermat–Catalan we require $\frac1m + \frac1n + \frac1k < 1$.

The exponent condition forces $\frac1m + \frac1n + \frac1k \le \frac{41}{42}$, attained at
$(2, 3, 7)$. Since $\operatorname{rad}(a^m b^n c^k) \le abc$ and each base is at most the
corresponding root of $c^k$, this gives $\operatorname{rad}(a^m b^n c^k) \le (c^k)^{41/42}$, and
the abc conjecture with $\varepsilon = \frac1{84}$ then bounds $c^k$. The proof adapts
the argument of Granville and Tucker for the Fermat equation to unequal exponents.

For positive solutions of Beal's equation $A^x + B^y = C^z$ with $\gcd(A, B) = 1$ and
$x, y, z > 2$, Euler's case of Fermat's Last Theorem (`fermatLastTheoremThree`) excludes the
exponents $(3, 3, 3)$, so every such solution has
$\frac1x + \frac1y + \frac1z \le \frac{11}{12}$. Its triple of powers therefore lies in the
Fermat–Catalan set, and finiteness follows from the same $\varepsilon = \frac1{84}$ bound.
The proof applies abc only once. Finiteness alone does not rule out
counterexamples.

## References

* [A. Granville and T. J. Tucker, *It's As Easy As abc* ((10), p. 1227)][granville2002abc]:
  finiteness of the solutions of the Fermat equation with exponent at least $4$ under abc, and
  the trinomial equation (10) left as an exercise.
-/

@[expose] public section

namespace MetaMathlibExt

open UniqueFactorizationMonoid

private lemma reciprocal_sum_le {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k)
    (h : (1 / m : ℝ) + 1 / n + 1 / k < 1) :
    (1 / m : ℝ) + 1 / n + 1 / k ≤ 41 / 42 := by
  -- Scaling by lcm(1, …, 7) makes the first seven reciprocals integral.
  let P (x : ℝ) :=
    0 < x ∧ (x ≤ 60 ∨ x = 70 ∨ x = 84 ∨ x = 105 ∨ x = 140 ∨ x = 210 ∨ x = 420)
  have classify (p : ℕ) (hp : 0 < p) : P (420 * (1 / p)) := by
    refine ⟨by positivity, ?_⟩
    by_cases h7 : 7 ≤ p
    · left
      rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
      linarith [show (7 : ℝ) ≤ p by exact_mod_cast h7]
    interval_cases p <;> norm_num
  have gap (x y z : ℝ) (hx : P x) (hy : P y) (hz : P z) (hs : x + y + z < 420) :
      x + y + z ≤ 410 := by
    unfold P at *
    grind (splits := 24)
  linarith [gap _ _ _ (classify m hm) (classify n hn) (classify k hk) (by linarith)]

private lemma radical_le_rpow {a b c m n k : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) (heq : a ^ m + b ^ n = c ^ k)
    (hs : (1 / m : ℝ) + 1 / n + 1 / k < 1) :
    ((radical (a ^ m * b ^ n * c ^ k) : ℕ) : ℝ) ≤ (c ^ k : ℕ) ^ (41 / 42 : ℝ) := by
  have hrad : radical (a ^ m * b ^ n * c ^ k) ≤ a * b * c := by
    have h := Nat.radical_le_self_iff.mpr (show a * b * c ≠ 0 by positivity)
    rw [Nat.radical_eq_prod_primeFactors] at h ⊢
    simpa (disch := positivity) only [Nat.primeFactors_mul, Nat.primeFactors_pow] using h
  have hC : (0 : ℝ) < (c ^ k : ℕ) := by positivity
  have root (x p : ℕ) (hp : 0 < p) (hx : x ^ p ≤ c ^ k) :
      (x : ℝ) ≤ (c ^ k : ℕ) ^ (1 / p : ℝ) := by
    rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) hC.le (by positivity),
      Real.rpow_natCast]
    exact_mod_cast hx
  calc
    _ ≤ ((a * b * c : ℕ) : ℝ) := by exact_mod_cast hrad
    _ ≤ (c ^ k : ℕ) ^ ((1 / m : ℝ) + 1 / n + 1 / k) := by
      rw [Real.rpow_add hC, Real.rpow_add hC, Nat.cast_mul, Nat.cast_mul]
      gcongr
      · exact root a m hm (by omega)
      · exact root b n hn (by omega)
      · exact root c k hk le_rfl
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast pow_pos hc k)
      (reciprocal_sum_le hm hn hk hs)

/-- **The Fermat–Catalan conjecture from abc.** Assume `MetaMathlibExt.AbcConjecture`.
Only finitely many ordered triples $(a^m, b^n, c^k)$ satisfy $a^m + b^n = c^k$ for positive
integers $a,b,c,m,n,k$ with $\gcd(a,b) = 1$ and $\frac1m + \frac1n + \frac1k < 1$.
Under these conditions the bases are pairwise coprime. Different choices of bases and exponents
for the same triple of powers count once.

The bound $\frac1m + \frac1n + \frac1k \le \frac{41}{42}$ gives a uniform bound on $c^k$
by abc with $\varepsilon = \frac1{84}$. This argument for unequal exponents is derived here.

Source: [A. Granville and T. J. Tucker, *It's As Easy As abc* (p. 1227, (10))][granville2002abc].
They prove conditional finiteness for the Fermat equation with exponent at least $4$ and
leave equation (10) with three exponents as an exercise.

The statement adapts `FermatCatalanSet'`, `FermatCatalanSet` and `fermatCatalanConjecture` in
`FormalConjectures/Wikipedia/FermatCatalanConjecture.lean`, lines 37–49, at commit
`052e41081fc7cd924311c33dbde51b56b2d6dd40` of Formal Conjectures. -/
theorem fermat_catalan_of_abc (habc : AbcConjecture) :
    {t : ℕ × ℕ × ℕ | ∃ a b c m n k : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a.Coprime b ∧
      0 < m ∧ 0 < n ∧ 0 < k ∧ a ^ m + b ^ n = c ^ k ∧
      (1 / m : ℝ) + 1 / n + 1 / k < 1 ∧ t = (a ^ m, b ^ n, c ^ k)}.Finite := by
  obtain ⟨K, hK0, hK⟩ := habc.nat (1 / 84) (by norm_num)
  let d : ℝ := 1 - 41 / 42 * (1 + 1 / 84)
  let M := ⌊K ^ d⁻¹⌋₊
  refine (Set.finite_Iic (M, M, M)).subset ?_
  rintro _ ⟨a, b, c, m, n, k, ha, hb, hc, hab, hm, hn, hk, heq, hs, rfl⟩
  have hr := radical_le_rpow ha hb hc hm hn hk heq hs
  have bound : c ^ k ≤ M := by
    have hpos : (0 : ℝ) < (c ^ k : ℕ) := by positivity
    apply Nat.le_floor
    rw [Real.le_rpow_inv_iff_of_pos hpos.le hK0.le (by unfold d; norm_num)]
    unfold d
    rw [Real.rpow_sub hpos, Real.rpow_one, Real.rpow_mul hpos.le,
      div_le_iff₀ (by positivity)]
    refine (hK _ _ _ (by positivity) (by positivity) (hab.pow m n) heq).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hr (by norm_num)) hK0.le
  change a ^ m ≤ M ∧ b ^ n ≤ M ∧ c ^ k ≤ M
  omega

/-- **Finiteness of Beal counterexamples under abc.** Assume `MetaMathlibExt.AbcConjecture`.
There are only finitely many ordered triples of powers $(A^x, B^y, C^z)$ with positive integers
$A,B,C$, $\gcd(A,B) = 1$, integers $x,y,z > 2$ and $A^x + B^y = C^z$. The equation makes
$\gcd(A,B) = 1$ equivalent to the three bases having no common prime factor. Each triple counts
once regardless of its representations by bases and exponents. This does not rule out
counterexamples to Beal's conjecture.

The proof here uses `fermatLastTheoremThree` to exclude $(3,3,3)$. One exponent must
be at least $4$, so $\frac1x + \frac1y + \frac1z \le \frac{11}{12} < 1$. The Beal triples
form a subset of the set in `MetaMathlibExt.fermat_catalan_of_abc` and inherit its
$\varepsilon = \frac1{84}$ bound without a second application of abc.

Source: The counterexample condition adapts `BealConjecture.bealConjecture` in
`FormalConjectures/Wikipedia/BealConjecture.lean`, lines 30–32, at commit
`052e41081fc7cd924311c33dbde51b56b2d6dd40` of Formal Conjectures. -/
theorem beal_finite_of_abc (habc : AbcConjecture) :
    {t : ℕ × ℕ × ℕ | ∃ a b c m n k : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a.Coprime b ∧
      2 < m ∧ 2 < n ∧ 2 < k ∧ a ^ m + b ^ n = c ^ k ∧
      t = (a ^ m, b ^ n, c ^ k)}.Finite := by
  refine (fermat_catalan_of_abc habc).subset ?_
  rintro t ⟨a, b, c, m, n, k, ha, hb, hc, hab, hm, hn, hk, heq, ht⟩
  refine ⟨a, b, c, m, n, k, ha, hb, hc, hab, by omega, by omega, by omega, heq, ?_, ht⟩
  have hne : ¬ (m = 3 ∧ n = 3 ∧ k = 3) := by
    rintro ⟨rfl, rfl, rfl⟩
    exact fermatLastTheoremThree a b c ha.ne' hb.ne' hc.ne' heq
  have reciprocal_le (p q : ℕ) (hp : 0 < p) (hpq : p ≤ q) :
      (1 / q : ℝ) ≤ 1 / p :=
    div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hp) (by exact_mod_cast hpq)
  have hm' := reciprocal_le 3 m (by decide) (by omega)
  have hn' := reciprocal_le 3 n (by decide) (by omega)
  have hk' := reciprocal_le 3 k (by decide) (by omega)
  have hlarge : 4 ≤ m ∨ 4 ≤ n ∨ 4 ≤ k := by omega
  rcases hlarge with h | h | h
  · linarith [reciprocal_le 4 m (by decide) h]
  · linarith [reciprocal_le 4 n (by decide) h]
  · linarith [reciprocal_le 4 k (by decide) h]

end MetaMathlibExt
