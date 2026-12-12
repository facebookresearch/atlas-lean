/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Interval
public import Mathlib.RingTheory.PowerSeries.Basic
public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionCongruence

/-!
# Gauss's theta identity for the Euler products

For $f_k = \prod_{i \ge 1}(1-q^{ki})$, we prove $f_1^2 = f_2\theta$ with
$\theta = \sum_{m \in \mathbb{Z}}(-1)^m q^{m^2} = 1 + 2\sum_{m \ge 1}(-1)^m q^{m^2}$,
as formal power series over $\mathbb{Z}$. The square fiber determines each coefficient,
with a single index at zero and a positive-negative pair at each positive square degree.

## References

* Bishnu Paudel, James A. Sellers, and Haiyang Wang, *Extending Recent Work of Nath, Saikia,
  and Sarma on k-Tuple ℓ-Regular Partitions*, INTEGERS 26 (2026), Article A4, Lemma 5,
  Equation (10), p. 5.
* Michael D. Hirschhorn, *The Power of q*, Developments in Mathematics 49, Springer, Cham,
  2017, Equation (1.5.8), cited in the proof of Lemma 5.
* The product formula uses `phiFiveCoreAnalog_five_pow_mul.theta_euler_product` from
  `MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionCongruence`, the Jacobi triple
  product specialization, and `qEulerProduct_eq_expand` from
  `MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct`.
-/

open PowerSeries

namespace MetaMathlibExt

@[expose] public section

/--
**Bounded bilateral series.** Given functions $e, w : \mathbb{Z} \to \mathbb{Z}$, the
bounded bilateral series of $e$ and $w$ is the power series over $\mathbb{Z}$ whose
coefficient of $q^n$, for each natural number $n$, is the sum of $w(m)$ over the integers
$m$ with $-n-1 \le m \le n+1$ and $e(m) = n$.

It agrees with the bilateral series $\sum_{m \in \mathbb{Z}} w(m) q^{e(m)}$ whenever $e$
takes no negative values and, for every natural number $n$, every integer $m$ with $e(m) = n$
satisfies $|m| \le n + 1$, as holds for the quadratic exponents used in Lemmas 1, 3 and 5 of
the source; it is not intended for other exponents.

Source: Bishnu Paudel, James A. Sellers, and Haiyang Wang, *Extending Recent Work of Nath, Saikia,
and Sarma on k-Tuple ℓ-Regular Partitions*, INTEGERS 26 (2026), Article A4, Encoding for Lemmas 1,
3, and 5.
-/
public def boundedBilateralSeries (exponent weight : ℤ → ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n =>
    ∑ m ∈ Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1),
      if exponent m = (n : ℤ) then weight m else 0

/--
**Coefficients of the bounded bilateral series.** For all functions
$e, w : \mathbb{Z} \to \mathbb{Z}$ and every natural number $n$, the coefficient of $q^n$ in
the bounded bilateral series of $e$ and $w$ equals the sum of $w(m)$ over the integers $m$
with $-n-1 \le m \le n+1$ and $e(m) = n$.

Source: Bishnu Paudel, James A. Sellers, and Haiyang Wang, *Extending Recent Work of Nath, Saikia,
and Sarma on k-Tuple ℓ-Regular Partitions*, INTEGERS 26 (2026), Article A4, Encoding for Lemmas 1,
3, and 5.
-/
public theorem coeff_boundedBilateralSeries (exponent weight : ℤ → ℤ) (n : ℕ) :
    PowerSeries.coeff n (boundedBilateralSeries exponent weight) =
      ∑ m ∈ Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1),
        if exponent m = (n : ℤ) then weight m else 0 := by
  simp [boundedBilateralSeries]

/--
**Truncated one-sided series.** For functions $e : \mathbb{N} \to \mathbb{N}$ and
$w : \mathbb{N} \to \mathbb{Z}$, this is the integer power series whose coefficient of $q^n$ is
the sum of $w(m)$ over the integers $m$ with $1 \le m \le n$ and $e(m) = n$.

When $e(m) \ge m$ for every $m \ge 1$, as for the square exponents in Lemma 5 and
Corollary 3, this series is $\sum_{m \ge 1} w(m) q^{e(m)}$.

Source: Bishnu Paudel, James A. Sellers, and Haiyang Wang, *Extending Recent Work of Nath, Saikia,
and Sarma on k-Tuple ℓ-Regular Partitions*, INTEGERS 26 (2026), Article A4, Encoding for Lemma 5
and Corollary 3.
-/
public def positiveUnilateralSeries (exponent : ℕ → ℕ) (weight : ℕ → ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n =>
    ∑ m ∈ Finset.Icc 1 n, if exponent m = n then weight m else 0

/--
**Coefficients of the positive unilateral series.** For all functions
$e : \mathbb{N} \to \mathbb{N}$ and $w : \mathbb{N} \to \mathbb{Z}$ and every natural number
$n$, the coefficient of $q^n$ in the positive unilateral series of $e$ and $w$ equals the sum
of $w(m)$ over the natural numbers $m$ with $1 \le m \le n$ and $e(m) = n$.

Source: Bishnu Paudel, James A. Sellers, and Haiyang Wang, *Extending Recent Work of Nath, Saikia,
and Sarma on k-Tuple ℓ-Regular Partitions*, INTEGERS 26 (2026), Article A4, Encoding for Lemma 5
and Corollary 3.
-/
public theorem coeff_positiveUnilateralSeries (exponent : ℕ → ℕ) (weight : ℕ → ℤ) (n : ℕ) :
    PowerSeries.coeff n (positiveUnilateralSeries exponent weight) =
      ∑ m ∈ Finset.Icc 1 n, if exponent m = n then weight m else 0 := by
  simp [positiveUnilateralSeries]

private theorem int_sq_eq_nat_iff (m : ℤ) (n : ℕ) :
    m ^ 2 = (n : ℤ) ↔ m.natAbs ^ 2 = n := by
  rw [← Int.natAbs_pow]
  constructor
  · intro h
    simpa using congrArg Int.natAbs h
  · intro h
    rw [← h, Int.natAbs_of_nonneg (sq_nonneg m)]

private theorem square_mem_window {m : ℤ} {n : ℕ} (h : m ^ 2 = (n : ℤ)) :
    m ∈ Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1) := by
  have habs := (int_sq_eq_nat_iff m n).mp h
  have hle : m.natAbs ≤ n + 1 := by nlinarith only [habs]
  have hbound : (m.natAbs : ℤ) ≤ (n : ℤ) + 1 := by exact_mod_cast hle
  rw [Finset.mem_Icc, Int.natCast_natAbs] at *
  exact ⟨by linarith [neg_abs_le m], (le_abs_self m).trans hbound⟩

private theorem coeff_unsigned_square_theta (n : ℕ) :
    coeff n (boundedBilateralSeries (fun m => m ^ 2) (fun _ => 1)) =
      (Nat.card {m : ℤ // m.natAbs ^ 2 = n} : ℤ) := by
  let s := (Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1)).filter (fun m => m ^ 2 = (n : ℤ))
  have hs (m : ℤ) : m ∈ s ↔ m.natAbs ^ 2 = n := by
    rw [Finset.mem_filter]
    exact ⟨fun h => (int_sq_eq_nat_iff m n).mp h.2, fun h => by
      have h' := (int_sq_eq_nat_iff m n).mpr h
      exact ⟨square_mem_window h', h'⟩⟩
  have e : (↥s) ≃ {m : ℤ // m.natAbs ^ 2 = n} := Equiv.subtypeEquivRight hs
  rw [coeff_boundedBilateralSeries, ← Finset.sum_filter]
  change (∑ _ ∈ s, (1 : ℤ)) = _
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_coe]

private theorem rescale_unsigned_square_theta :
    rescale (-1 : ℤ) (boundedBilateralSeries (fun m => m ^ 2) (fun _ => 1)) =
      boundedBilateralSeries (fun m => m ^ 2) (fun m => (-1 : ℤ) ^ m.natAbs) := by
  ext n
  simp only [coeff_rescale, coeff_boundedBilateralSeries, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  split_ifs with hm
  · rw [mul_one, ← (int_sq_eq_nat_iff m n).mp hm]
    exact neg_one_pow_congr (by simp [pow_two, Nat.even_mul])
  · rw [mul_zero]

private theorem signed_square_theta_eq_unilateral :
    boundedBilateralSeries (fun m => m ^ 2) (fun m => (-1 : ℤ) ^ m.natAbs) =
      1 + 2 * positiveUnilateralSeries (fun m => m ^ 2) (fun m => (-1 : ℤ) ^ m) := by
  ext n
  simp only [map_add, coeff_one, coeff_ofNat_mul, coeff_boundedBilateralSeries,
    coeff_positiveUnilateralSeries]
  by_cases h : ∃ a : ℕ, a ^ 2 = n
  · obtain ⟨a, rfl⟩ := h
    by_cases ha0 : a = 0
    · subst a
      decide
    have ha : 1 ≤ a := by omega
    have ha' : a ≤ a ^ 2 := by nlinarith
    have hcast : ((a ^ 2 : ℕ) : ℤ) = (a : ℤ) ^ 2 := Nat.cast_pow a 2
    have hneg : (-(a : ℤ)) ^ 2 = ((a ^ 2 : ℕ) : ℤ) := by rw [hcast, neg_sq]
    rw [Finset.sum_eq_single a]
    · have hpair : ({(a : ℤ), -(a : ℤ)} : Finset ℤ) ⊆
          Finset.Icc (-((a ^ 2 : ℕ) : ℤ) - 1) (((a ^ 2 : ℕ) : ℤ) + 1) := by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨square_mem_window hcast.symm, square_mem_window hneg⟩
      rw [← Finset.sum_subset hpair]
      · have hne : (a : ℤ) ≠ -(a : ℤ) := by omega
        rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton,
          ite_eq_left hcast.symm, ite_eq_left hneg]
        simp [ha0, two_mul]
      · intro m _ hm
        refine ite_eq_right fun he => hm ?_
        rw [hcast] at he
        simpa using sq_eq_sq_iff_eq_or_eq_neg.mp he
    · intro b _ hb
      exact ite_eq_right fun he => hb (by nlinarith only [he])
    · exact fun hmem => (hmem (Finset.mem_Icc.mpr ⟨ha, ha'⟩)).elim
  · have hn : n ≠ 0 := by rintro rfl; exact h ⟨0, by simp⟩
    simp [hn, show ∀ m : ℤ, m ^ 2 ≠ (n : ℤ) from
      fun m hm => h ⟨_, (int_sq_eq_nat_iff m n).mp hm⟩,
      show ∀ m : ℕ, m ^ 2 ≠ n from fun m hm => h ⟨m, hm⟩]

/--
**Gauss's theta identity for the Euler products.** Write $f_k = \prod_{i \ge 1} (1 - q^{ki})$
for the Euler products, as integer power series in $q$, and let
$\theta = \sum_{m \in \mathbb{Z}} (-1)^m q^{m^2}$. Then $f_1^2 = f_2\, \theta$ and
$\theta = 1 + 2 \sum_{m \ge 1} (-1)^m q^{m^2}$.

The coefficient of $q^n$ in each sum is computed over the indices $m$ with $|m| \le n + 1$
(respectively $1 \le m \le n$), which include every solution of $m^2 = n$.

Source: Bishnu Paudel, James A. Sellers, and Haiyang Wang, *Extending Recent Work of Nath, Saikia,
and Sarma on k-Tuple ℓ-Regular Partitions*, INTEGERS 26 (2026), Article A4, Lemma 5, equation
f12/f2.
-/
public theorem qEulerProduct_square_theta_identity :
    let theta := boundedBilateralSeries (fun m => m ^ 2) (fun m => (-1 : ℤ) ^ m.natAbs)
    qEulerProduct 1 ^ 2 = qEulerProduct 2 * theta ∧
      theta = 1 + 2 * positiveUnilateralSeries (fun m => m ^ 2) (fun m => (-1 : ℤ) ^ m) := by
  refine ⟨?_, signed_square_theta_eq_unilateral⟩
  have h := phiFiveCoreAnalog_five_pow_mul.theta_euler_product _ coeff_unsigned_square_theta
  rw [rescale_unsigned_square_theta, ← qEulerProduct_eq_expand 2 two_ne_zero,
    ← qEulerProduct_one, mul_comm] at h
  exact h.symm

end

end MetaMathlibExt
