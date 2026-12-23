/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith

/-!
# Richert's logarithmic weighting with multiplicity

The charge for a prime below `y` decreases linearly in its logarithm. Here every occurrence
pays that charge. The distinct-prime sum in the source is restricted to sifted integers with
no repeated prime in the charging window; charging with multiplicity removes that restriction.
The results below are finite inequalities, not estimates for a sifted sequence.

## References

* [S. Han and J. Yu, *Almost-primes in Sun's $x^2+ny^2$ conjecture*
  (§3, (5) and the following inequality)][hanYu2026almost]
-/

namespace MetaMathlibExt.RichertSieve

open Finset Real

/-- **Logarithmic prime charge.** The charge is $\max(0,1-\log p/\log y)$, with the real
logarithm and division totalized at zero. For a positive prime $p$ and $y>1$, the charge is
zero at and above $y$. -/
@[expose] public noncomputable def primeCharge (y : ℝ) (p : ℕ) : ℝ :=
  max 0 (1 - log p / log y)

/-- **Richert's multiplicity penalty.** Sum the logarithmic charges over the prime factors of
$n$, with repetitions. In particular both copies of a squared prime are charged; for $n=0$ we
use the empty factor list.

Source: [S. Han and J. Yu, *Almost-primes in Sun's $x^2+ny^2$ conjecture*
(§3, (5), distinct-prime version on the restricted family)][hanYu2026almost]. -/
@[expose] public noncomputable def penalty (y : ℝ) (n : ℕ) : ℝ :=
  (n.primeFactorsList.map (primeCharge y)).sum

/-- For `y > 1`, an occurrence of a positive factor pays a positive logarithmic charge exactly
below `y`. -/
public theorem primeCharge_pos_iff {y : ℝ} {p : ℕ} (hy : 1 < y) (hp : 0 < p) :
    0 < primeCharge y p ↔ (p : ℝ) < y := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  simp only [primeCharge, lt_max_iff, lt_irrefl, false_or, sub_pos, div_lt_one (log_pos hy)]
  exact log_lt_log_iff hp' (by linarith)

/-- **Recovery of the distinct-prime sum.** Suppose every prime divisor of `n` is at least `z`,
`1 < y`, and no prime square from `[z,y)` divides `n`. The multiplicity penalty is then exactly
the sum of `1 - log p / log y` over the distinct prime divisors in `[z,y)`. Squares of primes at
or above `y` are permitted.

Source: [S. Han and J. Yu, *Almost-primes in Sun's $x^2+ny^2$ conjecture*
(§3, the primed sum in (5))][hanYu2026almost]. -/
public theorem penalty_eq_sum_of_no_prime_square {n : ℕ} {z y : ℝ} (hy : 1 < y)
    (hz : ∀ p ∈ n.primeFactors, z ≤ (p : ℝ))
    (hs : ∀ p ∈ n.primeFactors, z ≤ (p : ℝ) → (p : ℝ) < y → ¬ p ^ 2 ∣ n) :
    penalty y n = ∑ p ∈ n.primeFactors.filter (fun p : ℕ => z ≤ (p : ℝ) ∧ (p : ℝ) < y),
      (1 - log p / log y) := by
  rw [penalty, sum_list_map_count, Nat.toFinset_factors, sum_filter]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hpp, hpd, hn⟩ := Nat.mem_primeFactors.mp hp
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  rw [Nat.primeFactorsList_count_eq]
  by_cases hpy : (p : ℝ) < y
  · have h₁ := hpp.factorization_pos_of_dvd hn hpd
    have h₂ := mt (hpp.pow_dvd_iff_le_factorization hn).mpr (hs p hp (hz p hp) hpy)
    have hpos := (div_lt_one (log_pos hy)).mpr (log_lt_log hp₀ hpy)
    rw [show n.factorization p = 1 by omega, one_nsmul, ite_eq_left ⟨hz p hp, hpy⟩,
      primeCharge, max_eq_right (sub_pos.mpr hpos).le]
  · have hc : primeCharge y p = 0 := le_antisymm
      (le_of_not_gt (mt (primeCharge_pos_iff hy hpp.pos).mp hpy)) (le_max_left _ _)
    simp [hc, hpy]

private theorem list_charge_bound (y : ℝ) (l : List ℕ) (h : l.prod ≠ 0) :
    l.length - log (l.prod : ℝ) / log y ≤ (l.map (primeCharge y)).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    change p * l.prod ≠ 0 at h
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast left_ne_zero_of_mul h
    have hl := right_ne_zero_of_mul h
    have hl' : (l.prod : ℝ) ≠ 0 := by exact_mod_cast hl
    simp only [List.prod_cons, Nat.cast_mul, log_mul hp hl', add_div, List.length_cons,
      Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
    have hcharge : 1 - log p / log y ≤ primeCharge y p := le_max_right _ _
    linarith [ih hl]

/-- **Logarithmic penalty bound.** For a positive integer `n` and real cutoff `y`, counting
prime factors with multiplicity gives a total charge at least `Ω(n) - log n / log y`.
For `y > 1` precisely the factors strictly below `y` have positive charge. -/
public theorem omega_sub_log_le_penalty {n : ℕ} (hn : n ≠ 0) (y : ℝ) :
    n.primeFactorsList.length - log n / log y ≤ penalty y n := by
  have hp := Nat.prod_primeFactorsList hn
  simpa only [hp, penalty] using list_charge_bound y n.primeFactorsList (hp.trans_ne hn)

/-- **Richert's normalized weight.** For a logarithmic penalty $P_y(n)$ at cutoff $y$, the
weight is $1-P_y(n)/\eta$ (the quotient is zero when $\eta=0$). The sieve takes $\eta>0$;
for positive integers up to $X$ one can choose $\eta=R+1-\log X/\log y$ when this is positive. -/
@[expose] public noncomputable def weight (y η : ℝ) (n : ℕ) : ℝ := 1 - penalty y n / η

/-- **Positive logarithmic weight detects almost primes.** If `0 < n ≤ X`, `1 < y`, and
`0 < η ≤ R + 1 - log X / log y`, strictly positive weight forces at most `R` prime factors,
counted with multiplicity. The positivity requirement on the weight is strict. -/
public theorem omega_le_of_weight_pos {y η X : ℝ} {n R : ℕ} (hy : 1 < y) (hn : 0 < n)
    (hX : (n : ℝ) ≤ X) (hη : 0 < η) (hcap : η ≤ R + 1 - log X / log y)
    (hw : 0 < weight y η n) : n.primeFactorsList.length ≤ R := by
  have hlog := div_le_div_of_nonneg_right (log_le_log (by exact_mod_cast hn) hX) (log_pos hy).le
  have hpen : penalty y n < η := (div_lt_one hη).mp (sub_pos.mp hw)
  have hlt : (n.primeFactorsList.length : ℝ) < R + 1 := by
    linarith [omega_sub_log_le_penalty hn.ne' y]
  have hnat : n.primeFactorsList.length < R + 1 := by exact_mod_cast hlt
  omega

/-- **Finite logarithmic weighted sieve.** For an indexed family of positive integers at most
`X`, with real `y > 1` and `0 < η ≤ R + 1 - log X / log y`, the sum of normalized weights is at
most the number of family members having at most `R` prime factors counted with multiplicity.
The family may already have been sifted at any smaller cutoff.

Source: [S. Han and J. Yu, *Almost-primes in Sun's $x^2+ny^2$ conjecture*
(§3, (5) and its upper bound; multiplicity variant derived here)][hanYu2026almost]. -/
public theorem sum_weight_le_card {ι : Type*} (A : Finset ι) (a : ι → ℕ) {y η X : ℝ} {R : ℕ}
    (hy : 1 < y) (hA : ∀ i ∈ A, 0 < a i ∧ (a i : ℝ) ≤ X)
    (hη : 0 < η) (hcap : η ≤ R + 1 - log X / log y) :
    ∑ i ∈ A, weight y η (a i) ≤
      ((A.filter fun i => (a i).primeFactorsList.length ≤ R).card : ℝ) := by
  rw [natCast_card_filter]
  apply sum_le_sum
  intro i hi
  split
  · apply sub_le_self
    apply div_nonneg _ hη.le
    apply List.sum_nonneg
    intro x hx
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    exact le_max_left _ _
  · rename_i h
    exact le_of_not_gt (fun hw => h (omega_le_of_weight_pos hy (hA i hi).1 (hA i hi).2 hη hcap hw))

end MetaMathlibExt.RichertSieve
