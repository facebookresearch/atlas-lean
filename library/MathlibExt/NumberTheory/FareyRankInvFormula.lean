/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FareyRankTwoDivPeriod
import Mathlib.Tactic.FieldSimp

/-!
# The rank of a unit fraction in a Farey sequence

The rank of `1 / k` in the Farey sequence `F_n` is the sum, over the numerators `j`, of the number
of fractions with numerator `j` below `1 / k`. A fraction `j / b` lies below `1 / k` exactly when
`k * j < b`, so no fraction with numerator `j > ⌊n / k⌋` contributes, and for the other numerators
the count is the one given by the Möbius–totient formula for equal numerators.

For positive `c`, `k` and `p`, the rank at order `c * k` grows by a fixed amount when `k`
is increased by `p` times the least common multiple of `1, …, c`. Each divisor in the
Möbius correction divides that common multiple, so the correction is unchanged under
the shift and vanishes when the unit-fraction denominator is the shift itself.
Here `F_n` is the Farey sequence of order `n`, `I_n(x)` counts its fractions strictly
between zero and `x`, `φ` is Euler's totient, and `Φ(c) = ∑_{j=1}^c φ(j)`.

## References

* Rogelio Tomás García, "Farey Fractions with Equal Numerators and the Rank of Unit Fractions",
  INTEGERS 24 (2024), Article A63, Theorem 2 and Corollary 6 (pp. 7–8).
  https://math.colgate.edu/~integers/y63/y63.pdf
-/

namespace MathlibExt.NumberTheory.FareyNumeratorWanted

open Finset

@[expose] public section

/-- A fraction `j / b` is below `1 / k` exactly when `k * j < b`. -/
private lemma div_lt_inv_iff {j b k : ℕ} (hb : 0 < b) (hk : 0 < k) :
    (j : ℚ) / b < 1 / (k : ℚ) ↔ k * j < b := by
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  have hkq : (0 : ℚ) < k := by exact_mod_cast hk
  rw [div_lt_div_iff₀ hbq hkq, one_mul, mul_comm (j : ℚ)]
  norm_cast

/-- No fraction `j / b` with `b ≤ n ≤ k * j` lies below `1 / k`. -/
private lemma fareyNumeratorCountBelow_eq_zero {n j k : ℕ} (hj : 0 < j) (hk : 0 < k)
    (hjn : n ≤ k * j) : fareyNumeratorCountBelow n j (1 / (k : ℚ)) = 0 := by
  rw [fareyNumeratorCountBelow, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro b hb hcop
  obtain ⟨hjb, hbn⟩ := Finset.mem_Icc.mp hb
  have := (div_lt_inv_iff (hj.trans_le hjb) hk).mp hcop.2
  omega

/-- The count of fractions with numerator `j` below `1 / k` is given by the formula for equal
numerators whenever `k * j ≤ n`. -/
private lemma fareyNumeratorCountBelow_inv_formula_of_le {n j k : ℕ} (hj : 0 < j) (hk : 0 < k)
    (hkj : k * j ≤ n) :
    (fareyNumeratorCountBelow n j (1 / (k : ℚ)) : ℚ) =
      (n : ℚ) * Nat.totient j / j - (k : ℚ) * Nat.totient j -
        ∑ d ∈ j.divisors,
          (ArithmeticFunction.moebius d : ℚ) * (((n % d : ℕ) : ℚ) / d) := by
  rcases hkj.lt_or_eq with hlt | heq
  · have hjn : j < n := lt_of_le_of_lt (Nat.le_mul_of_pos_left j hk) hlt
    exact fareyNumeratorCountBelow_inv_formula j n k hj hjn hk hlt
  · rw [fareyNumeratorCountBelow_eq_zero hj hk heq.ge]
    have hmod : ∀ d ∈ j.divisors, ((n % d : ℕ) : ℚ) = 0 := by
      intro d hd
      have : d ∣ n := by
        rw [← heq]
        exact Dvd.dvd.mul_left (Nat.dvd_of_mem_divisors hd) k
      simp [Nat.mod_eq_zero_of_dvd this]
    rw [Finset.sum_eq_zero (fun d hd => by rw [hmod d hd]; simp), ← heq]
    have hjq : (j : ℚ) ≠ 0 := by exact_mod_cast hj.ne'
    push_cast
    field_simp
    ring

/-- **Rank of a unit fraction in a Farey sequence.** Let $k$ and $n$ be natural numbers with
$0 < k$, let $q = \lfloor n/k \rfloor$, and let $\{n/d\} = (n \bmod d)/d$ denote the fractional
part. Then
$$I_n(1/k) = n \sum_{j=1}^{q} \frac{\varphi(j)}{j} - k \sum_{j=1}^{q} \varphi(j) -
\sum_{j=1}^{q} \sum_{d \mid j} \mu(d) \left\{\frac{n}{d}\right\},$$
where $I_n(x)$ counts the fractions $r$ of the Farey sequence of order $n$ with $0 < r < x$,
$\varphi$ is Euler's totient function, and $\mu$ is the Möbius function. The case $n < k$ (where
$q = 0$ and both sides are $0$) is derived here.

Source: Rogelio Tomás García, "Farey Fractions with Equal Numerators and the Rank of Unit
Fractions", INTEGERS 24 (2024), Article A63, Theorem 2. -/
theorem fareyRank_inv_formula (k n : ℕ)
    (hk : 0 < k) :
    (fareyRank n (1 / (k : ℚ)) : ℚ) =
      (n : ℚ) * ∑ j ∈ Finset.Icc 1 (n / k), (Nat.totient j : ℚ) / j -
        (k : ℚ) * ∑ j ∈ Finset.Icc 1 (n / k), (Nat.totient j : ℚ) -
        ∑ j ∈ Finset.Icc 1 (n / k), ∑ d ∈ j.divisors,
          (ArithmeticFunction.moebius d : ℚ) * (((n % d : ℕ) : ℚ) / d) := by
  rw [fareyRank_eq_sum_fareyNumeratorCountBelow, Nat.cast_sum]
  have hsub : Finset.Icc 1 (n / k) ⊆ Finset.Icc 1 n := by
    refine Finset.Icc_subset_Icc le_rfl ?_
    exact Nat.div_le_self n k
  rw [← Finset.sum_subset hsub (f := fun j => (fareyNumeratorCountBelow n j (1 / (k : ℚ)) : ℚ))
    (fun j hj hjn => ?_)]
  · have hterm : ∀ j ∈ Finset.Icc 1 (n / k),
        (fareyNumeratorCountBelow n j (1 / (k : ℚ)) : ℚ) =
          (n : ℚ) * ((Nat.totient j : ℚ) / j) - (k : ℚ) * Nat.totient j -
            ∑ d ∈ j.divisors,
              (ArithmeticFunction.moebius d : ℚ) * (((n % d : ℕ) : ℚ) / d) := by
      intro j hj
      obtain ⟨hj1, hjq⟩ := Finset.mem_Icc.mp hj
      rw [fareyNumeratorCountBelow_inv_formula_of_le hj1 hk (by
        have := (Nat.le_div_iff_mul_le hk).mp hjq
        simpa [mul_comm] using this), mul_div_assoc]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  · have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj : n / k < j := by
      by_contra h
      exact hjn (Finset.mem_Icc.mpr ⟨hj1, not_lt.mp h⟩)
    have : n < k * j := by
      have := (Nat.div_lt_iff_lt_mul hk).mp hj
      simpa [mul_comm] using this
    rw [fareyNumeratorCountBelow_eq_zero hj1 hk this.le, Nat.cast_zero]

-- Retain frozen wanted binder `hc : 0 < c` unchanged after `fareyRank_inv_formula` drops `hkn`.
set_option linter.unusedVariables false in
/-- **Corollary 6**: for positive `c`, `k`, `p`, with
`L = lcm(1, …, c)`, `k' = k + p L` and
`A(c) = c ∑_{j ≤ c} φ(j)/j - Φ(c)`:
`I_{ck'}(1/k') = I_{ck}(1/k) + (k' - k) A(c)`,
`I_{ck'}(1/k') - I_{ck}(1/k) = I_{c(k'-k)}(1/(k'-k))`, and
`I_{c(k'-k)}(1/(k'-k)) / (k' - k) = A(c)`
(`k' - k` written `p * L`).

Source: Rogelio Tomás García, "Farey Fractions with
Equal Numerators and the Rank of Unit Fractions",
INTEGERS 24 (2024), Article A63, Corollary 6. -/
theorem fareyRank_inv_add_lcm (c k p : ℕ)
    (hc : 0 < c) (hk : 0 < k) (hp : 0 < p) :
    let L := (Finset.Icc 1 c).lcm id
    let A : ℚ := (c : ℚ) * ∑ j ∈ Finset.Icc 1 c, (Nat.totient j : ℚ) / j -
      ∑ j ∈ Finset.Icc 1 c, (Nat.totient j : ℚ)
    (fareyRank (c * (k + p * L)) (1 / ((k + p * L : ℕ) : ℚ)) : ℚ) =
        fareyRank (c * k) (1 / (k : ℚ)) + ((p * L : ℕ) : ℚ) * A ∧
      (fareyRank (c * (k + p * L)) (1 / ((k + p * L : ℕ) : ℚ)) : ℚ) -
          fareyRank (c * k) (1 / (k : ℚ)) =
        fareyRank (c * (p * L)) (1 / ((p * L : ℕ) : ℚ)) ∧
      (fareyRank (c * (p * L)) (1 / ((p * L : ℕ) : ℚ)) : ℚ) /
          ((p * L : ℕ) : ℚ) = A := by
  intro L A
  -- Every divisor appearing in the correction divides the common shift.
  have hdvd (j : ℕ) (hj : j ∈ Finset.Icc 1 c) (d : ℕ) (hd : d ∈ j.divisors) :
      d ∣ c * (p * L) := by
    have hjL : j ∣ L := Finset.dvd_lcm (f := id) hj
    exact (((Nat.dvd_of_mem_divisors hd).trans hjL).mul_left p).mul_left c
  have hL : 0 < L := by
    apply Nat.pos_of_ne_zero
    intro h
    obtain ⟨j, hj, hj0⟩ := Finset.lcm_eq_zero_iff.mp h
    exact (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1) hj0
  have hstep : 0 < p * L := Nat.mul_pos hp hL
  let C (u : ℕ) : ℚ := ∑ j ∈ Finset.Icc 1 c, ∑ d ∈ j.divisors,
    (ArithmeticFunction.moebius d : ℚ) * (((c * u % d : ℕ) : ℚ) / d)
  have hrank (u : ℕ) (hu : 0 < u) :
      (fareyRank (c * u) (1 / (u : ℚ)) : ℚ) = (u : ℚ) * A - C u := by
    rw [fareyRank_inv_formula u (c * u) hu,
      Nat.mul_div_cancel c hu]
    dsimp only [A, C]
    push_cast
    ring
  have hperiod : C (k + p * L) = C k := by
    refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun d hd => ?_
    rw [Nat.mul_add, Nat.add_mod, Nat.mod_eq_zero_of_dvd (hdvd j hj d hd),
      Nat.add_zero, Nat.mod_mod]
  have hzero : C (p * L) = 0 := by
    refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun d hd => ?_
    simp only [Nat.mod_eq_zero_of_dvd (hdvd j hj d hd), Nat.cast_zero, zero_div, mul_zero]
  have hshift : (fareyRank (c * (k + p * L)) (1 / ((k + p * L : ℕ) : ℚ)) : ℚ) =
      fareyRank (c * k) (1 / (k : ℚ)) + ((p * L : ℕ) : ℚ) * A := by
    rw [hrank _ (Nat.add_pos_left hk _), hrank k hk, hperiod, Nat.cast_add]
    ring
  have hshiftRank : (fareyRank (c * (p * L)) (1 / ((p * L : ℕ) : ℚ)) : ℚ) =
      ((p * L : ℕ) : ℚ) * A := by
    rw [hrank _ hstep, hzero, sub_zero]
  refine ⟨hshift, ?_, ?_⟩
  · rw [hshift, hshiftRank]
    ring
  · rw [hshiftRank]
    have hstepQ : ((p * L : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hstep.ne'
    field_simp

end

end MathlibExt.NumberTheory.FareyNumeratorWanted
