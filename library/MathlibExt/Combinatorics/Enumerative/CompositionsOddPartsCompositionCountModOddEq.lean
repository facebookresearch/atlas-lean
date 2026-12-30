/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import MathlibExt.Combinatorics.Enumerative.CompositionIndexSets
public import MathlibExt.Combinatorics.Enumerative.CompositionsOddParts
public import MathlibExt.NumberTheory.GeneralizedFibonacciPolynomial
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.RootsOfUnity.Complex
public import MathlibExt.Combinatorics.Enumerative.CircularCompositionGeneratingFunction


/-!
# Compositions into odd parts

Proves the linear and circular odd-part composition formulas using their generating functions,
Fibonacci and Lucas polynomial identities, and a finite roots-of-unity filter. The circular count
is first written as a sum of power series coefficients, for any multiplicity function.

Source: Joshua P. Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6, Theorem 13.
-/

@[expose] public section

namespace MetaMathlibExt

open PowerSeries

private theorem odd_parts_coeff (n : ℕ) :
    coeff n (partSeries (setMultiplicity {a | Odd a})) = if Odd n then 1 else 0 := by
  rw [coeff_partSeries]
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn, setMultiplicity]

private theorem odd_parts_eq :
    partSeries (setMultiplicity {a | Odd a}) =
      X * (mk (1 : ℕ → ℚ)).subst ((X : PowerSeries ℚ) ^ 2) := by
  ext n
  rw [odd_parts_coeff]
  cases n with
  | zero => simp
  | succ n =>
      rw [coeff_succ_X_mul, coeff_subst_X_pow (by decide : 2 ≠ 0)]
      simp only [coeff_mk, Pi.one_apply]
      simp only [Nat.odd_iff, Nat.dvd_iff_mod_eq_zero]
      split_ifs <;> (try simp only [map_one]) <;> omega

private theorem odd_parts_pow_coeff (r n : ℕ) :
    coeff n (partSeries (setMultiplicity {a | Odd a}) ^ (r + 1)) =
      if r + 1 ≤ n then
        if 2 ∣ n - (r + 1) then ((r + (n - (r + 1)) / 2).choose r : ℚ) else 0
      else 0 := by
  rw [odd_parts_eq, mul_pow, coeff_X_pow_mul']
  by_cases h : r + 1 ≤ n
  · rw [ite_eq_left h, ite_eq_left h, ← subst_pow (HasSubst.X_pow (by decide : 2 ≠ 0)),
      mk_one_pow_eq_mk_choose_add, coeff_subst_X_pow (by decide : 2 ≠ 0)]
    simp only [coeff_mk, Algebra.algebraMap_self, RingHom.id_apply]
  · rw [ite_eq_right h, ite_eq_right h]

private theorem odd_parts_pow_coeff_at (r k : ℕ) :
    coeff (r + 1 + 2 * k) (partSeries (setMultiplicity {a | Odd a}) ^ (r + 1)) =
      ((r + k).choose k : ℚ) := by
  rw [odd_parts_pow_coeff]
  simp only [Nat.le_add_right, ite_true, Nat.add_sub_cancel_left,
    dvd_mul_right, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  congr 1
  exact Nat.choose_symm_add

-- Coefficients of `P (1 - J)⁻¹` as a finite geometric sum, for `J` with zero constant term.
theorem coeff_geometric_product {K : Type*} [Field K]
    (P J : PowerSeries K) (hJ : J.constantCoeff = 0)
    (n : ℕ) :
    coeff n (P * (1 - J)⁻¹) =
      ∑ j ∈ Finset.range (n + 1), coeff n (P * J ^ j) := by
  have hu : (1 - J).constantCoeff ≠ 0 := by simp [hJ]
  have hgeom : (∑ j ∈ Finset.range (n + 1), J ^ j) * (1 - J) = 1 - J ^ (n + 1) := by
    simpa only [mul_sub, mul_one, neg_sub] using
      congrArg Neg.neg (geom_sum_mul J (n + 1))
  have heq : (∑ j ∈ Finset.range (n + 1), J ^ j) = (1 - J ^ (n + 1)) * (1 - J)⁻¹ :=
    (eq_mul_inv_iff_mul_eq hu).mpr hgeom
  have hz : coeff n (J ^ (n + 1) * (P * (1 - J)⁻¹)) = 0 := by
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro ij hij
    have hsum := Finset.mem_antidiagonal.mp hij
    have hi : ij.1 < n + 1 := by omega
    have hord : (ij.1 : ℕ∞) < (J ^ (n + 1)).order :=
      (show (ij.1 : ℕ∞) < n + 1 by exact_mod_cast hi).trans_le
        (le_order_pow_of_constantCoeff_eq_zero _ hJ)
    rw [coeff_of_lt_order _ hord, zero_mul]
  have h := congrArg (coeff n) (congrArg (P * ·) heq)
  rw [Finset.mul_sum, map_sum] at h
  have hring : P * ((1 - J ^ (n + 1)) * (1 - J)⁻¹) =
      P * (1 - J)⁻¹ - J ^ (n + 1) * (P * (1 - J)⁻¹) := by ring
  rw [hring, map_sub, hz, sub_zero] at h
  exact h.symm

private theorem odd_count_eq_power_sum {m q n : ℕ} (hq : q < m) :
    (compositionCountMod (setMultiplicity {a | Odd a}) m q n : ℚ) =
      ∑ j ∈ Finset.range (n + 1),
        coeff n (partSeries (setMultiplicity {a | Odd a}) ^ (q + m * j)) := by
  have hm : m ≠ 0 := by omega
  have hJ : (partSeries (setMultiplicity {a | Odd a})).constantCoeff = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, odd_parts_coeff]
    simp
  have h := congrArg (coeff n) (compositionCountMod_generatingFunction {a | Odd a} hq)
  rw [coeff_mk, coeff_geometric_product _ _ (by simp [hJ, hm])] at h
  simpa only [← pow_mul, ← pow_add] using h

private theorem half_index_mod {m q n k : ℕ} (hq : q < m) (hk : 2 * k < n) :
    k ∈ compositionHalfIndexSet m n q ↔ (n - 2 * k) % m = q := by
  rw [mem_compositionHalfIndexSet, and_iff_left hk, Int.modEq_iff_dvd]
  have hs : ((n - 2 * k : ℕ) : ℤ) = (n : ℤ) - 2 * k := by
    rw [Nat.cast_sub (by omega : 2 * k ≤ n), Nat.cast_mul, Nat.cast_ofNat]
  have he : (n : ℤ) - q - 2 * k = ((n - 2 * k : ℕ) : ℤ) - q := by rw [hs]; ring
  rw [he]
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hq, eq_comm] using
    (Nat.modEq_iff_dvd (a := q) (b := n - 2 * k) (n := m)).symm

open scoped Classical in
private theorem residue_half_sum {R : Type*} [AddCommMonoid R]
    {m q n : ℕ} (hq : q < m) (f : ℕ → R)
    (hf : ∀ t, ¬(0 < t ∧ t ≤ n ∧ 2 ∣ n - t) → f t = 0) :
    (∑ j ∈ Finset.range (n + 1), f (q + m * j)) =
      ∑ k ∈ (Finset.range n).filter (fun k => k ∈ compositionHalfIndexSet m n q),
        f (n - 2 * k) := by
  classical
  let A := (Finset.range (n + 1)).filter fun j =>
    0 < q + m * j ∧ q + m * j ≤ n ∧ 2 ∣ n - (q + m * j)
  let B := (Finset.range n).filter fun k => k ∈ compositionHalfIndexSet m n q
  have hm : 0 < m := by omega
  have hfilter : (∑ j ∈ Finset.range (n + 1), f (q + m * j)) =
      ∑ j ∈ A, f (q + m * j) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj hja
    apply hf
    simpa only [A, Finset.mem_filter, hj, true_and] using hja
  have hbijection : (∑ j ∈ A, f (q + m * j)) =
      ∑ k ∈ B, f (n - 2 * k) := by
    apply Finset.sum_bij (fun j _ => (n - (q + m * j)) / 2)
    · intro j hj
      obtain ⟨hjrange, htpos, htle, hdiv⟩ := Finset.mem_filter.mp hj
      have hd : 2 * ((n - (q + m * j)) / 2) = n - (q + m * j) := Nat.mul_div_cancel' hdiv
      have hbound : 2 * ((n - (q + m * j)) / 2) < n := by omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      apply (half_index_mod hq hbound).mpr
      have hs : n - 2 * ((n - (q + m * j)) / 2) = q + m * j := by omega
      rw [hs]
      simp only [Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_eq_of_lt hq]
    · intro i hi j hj heq
      obtain ⟨hirange, hipos, hile, hidiv⟩ := Finset.mem_filter.mp hi
      obtain ⟨hjrange, hjpos, hjle, hjdiv⟩ := Finset.mem_filter.mp hj
      have hid : 2 * ((n - (q + m * i)) / 2) = n - (q + m * i) := Nat.mul_div_cancel' hidiv
      have hjd : 2 * ((n - (q + m * j)) / 2) = n - (q + m * j) := Nat.mul_div_cancel' hjdiv
      have hmul : m * i = m * j := by omega
      exact Nat.eq_of_mul_eq_mul_left hm hmul
    · intro k hk
      obtain ⟨hkrange, hkmem⟩ := Finset.mem_filter.mp hk
      have hkbound := (mem_compositionHalfIndexSet.mp hkmem).2
      have hmod := (half_index_mod hq hkbound).mp hkmem
      have hdecomp : q + m * ((n - 2 * k) / m) = n - 2 * k := by
        simpa only [hmod] using Nat.mod_add_div (n - 2 * k) m
      have hjle : (n - 2 * k) / m < n + 1 :=
        Nat.lt_succ_of_le ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
      have hmem : (n - 2 * k) / m ∈ A := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjle, ?_⟩
        rw [hdecomp]
        refine ⟨by omega, by omega, ?_⟩
        have hsub : n - (n - 2 * k) = 2 * k := by omega
        rw [hsub]
        exact dvd_mul_right _ _
      refine ⟨(n - 2 * k) / m, hmem, ?_⟩
      rw [hdecomp, Nat.sub_sub_self (by omega : 2 * k ≤ n)]
      exact Nat.mul_div_cancel_left k (by decide)
    · intro j hj
      obtain ⟨hjrange, htpos, htle, hdiv⟩ := Finset.mem_filter.mp hj
      have hd : 2 * ((n - (q + m * j)) / 2) = n - (q + m * j) := Nat.mul_div_cancel' hdiv
      congr 1
      omega
  exact hfilter.trans hbijection

private theorem odd_power_coeff_zero {n : ℕ} (hn : 0 < n) (t : ℕ)
    (ht : ¬(0 < t ∧ t ≤ n ∧ 2 ∣ n - t)) :
    coeff n (partSeries (setMultiplicity {a | Odd a}) ^ t) = 0 := by
  cases t with
  | zero => simp [Nat.ne_of_gt hn]
  | succ r =>
      rw [odd_parts_pow_coeff]
      by_cases hle : r + 1 ≤ n
      · by_cases hd : 2 ∣ n - (r + 1)
        · exact (ht ⟨by omega, hle, hd⟩).elim
        · simp [hle, hd]
      · simp [hle]

private theorem odd_power_coeff_half {n k : ℕ} (hk : 2 * k < n) :
    coeff n (partSeries (setMultiplicity {a | Odd a}) ^ (n - 2 * k)) =
      ((n - k - 1).choose k : ℚ) := by
  have hpos : 0 < n - 2 * k := by omega
  have hs : n - 2 * k - 1 + 1 + 2 * k = n := by omega
  have h := odd_parts_pow_coeff_at (n - 2 * k - 1) k
  have he : n - 2 * k - 1 + k = n - k - 1 := by omega
  rw [hs, he] at h
  have hr : n - 2 * k - 1 + 1 = n - 2 * k := by omega
  simpa only [hr] using h

open scoped Classical in
private theorem half_finsum {R : Type*} [AddCommMonoid R] (m n q : ℕ) (f : ℕ → R) :
    (∑ᶠ k ∈ compositionHalfIndexSet m n q, f k) =
      ∑ k ∈ (Finset.range n).filter (fun k => k ∈ compositionHalfIndexSet m n q), f k := by
  classical
  apply finsum_mem_eq_sum_of_subset
  · intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      have := (mem_compositionHalfIndexSet.mp hk.1).2
      omega), hk.1⟩
  · intro k hk
    exact (Finset.mem_filter.mp hk).2

private theorem odd_linear_binomial {m q n : ℕ} (hq : q < m) (hn : 0 < n) :
    compositionCountMod (setMultiplicity {a | Odd a}) m q n =
      ∑ᶠ k ∈ compositionHalfIndexSet m n q, (n - k - 1).choose k := by
  classical
  let B := (Finset.range n).filter fun k => k ∈ compositionHalfIndexSet m n q
  rw [half_finsum]
  have hcount := odd_count_eq_power_sum (n := n) hq
  rw [residue_half_sum hq _ (odd_power_coeff_zero hn)] at hcount
  have hterms : (∑ k ∈ B,
      coeff n (partSeries (setMultiplicity {a | Odd a}) ^ (n - 2 * k))) =
      ∑ k ∈ B, ((n - k - 1).choose k : ℚ) := by
    apply Finset.sum_congr rfl
    intro k hk
    exact odd_power_coeff_half (mem_compositionHalfIndexSet.mp (Finset.mem_filter.mp hk).2).2
  rw [hterms] at hcount
  exact_mod_cast hcount

-- Pointing: the coefficients of `X J^r J'` are `n / (r + 1)` times those of `J^(r + 1)`.
theorem pointed_power_coeff {K : Type*} [Field K] [CharZero K]
    (J : PowerSeries K) (r n : ℕ) :
    coeff n (X * J ^ r * derivative J) =
      (n : K) / (r + 1) * coeff n (J ^ (r + 1)) := by
  have h : X * derivative (J ^ (r + 1)) =
      (r + 1) • (X * J ^ r * derivative J) := by
    rw [derivative_pow, Nat.add_sub_cancel]
    simp only [nsmul_eq_mul]
    ring
  have hc := congrArg (coeff n) h
  rw [map_nsmul] at hc
  have hd : coeff n (X * derivative (J ^ (r + 1))) =
      coeff n (J ^ (r + 1)) * n := by
    cases n with
    | zero => simp
    | succ n => simp only [coeff_succ_X_mul, coeff_derivative, Nat.cast_add, Nat.cast_one]
  rw [hd, nsmul_eq_mul] at hc
  have hr : (r + 1 : K) ≠ 0 := by exact_mod_cast (by omega : r + 1 ≠ 0)
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hr).mpr
  calc
    coeff n (X * J ^ r * derivative J) * (r + 1) =
        (n : K) * coeff n (J ^ (r + 1)) := by
      simpa only [Nat.cast_add, Nat.cast_one, mul_comm] using hc.symm
    _ = _ := by rfl

/-- **Circular composition counts from powers of the part series.** Let $\mu$ be a multiplicity
function and $j(x) = \sum_{a \ge 1} \mu(a) x^a$ its part series. For $q < m$ and $n \ge 1$, the
number of circular compositions of $n$ whose number of parts is congruent to $q$ modulo $m$, each
weighted by the product of $\mu$ over its parts, equals
$$\sum_{i=0}^{n} \frac{n}{q + m i} [x^n] j(x)^{q + m i},$$
where $[x^n]$ takes the coefficient of $x^n$. For $q = 0$ the term $i = 0$ is zero, because
$[x^n] 1 = 0$ for $n \ge 1$.

Derived here from `circularSeries_linear` and `linearSeries_eq`. -/
theorem circularCompositionCountMod_eq_sum_coeff_partSeries_pow (μ : ℕ → ℕ) {m q n : ℕ}
    (hq : q < m) (hn : 0 < n) :
    (circularCompositionCountMod μ m q n : ℚ) =
      ∑ i ∈ Finset.range (n + 1),
        (n : ℚ) / (q + m * i : ℕ) * coeff n (partSeries μ ^ (q + m * i)) := by
  let J := partSeries μ
  let e := if q = 0 then m - 1 else q - 1
  let f := fun t : ℕ => (n : ℚ) / t * coeff n (J ^ t)
  have he : e < m := by dsimp only [e]; split <;> omega
  have hJ : (partSeries μ).constantCoeff = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_partSeries]
    simp
  have hterm (i : ℕ) : coeff n (X * derivative J * J ^ e * (J ^ m) ^ i) = f (e + m * i + 1) := by
    rw [show X * derivative J * J ^ e * (J ^ m) ^ i = X * J ^ (e + m * i) * derivative J by ring,
      pointed_power_coeff]
    simp only [f, Nat.cast_add, Nat.cast_one]
  have h := congrArg (coeff n) (circularSeries_linear μ hq)
  rw [coeff_mk, linearSeries_eq μ he, ← mul_assoc,
    coeff_geometric_product _ _ (by simp [hJ, Nat.ne_zero_of_lt hq])] at h
  refine (h.trans (Finset.sum_congr rfl fun i _ => hterm i)).trans ?_
  change _ = ∑ i ∈ Finset.range (n + 1), f (q + m * i)
  obtain rfl | hq0 := Nat.eq_zero_or_pos q
  · -- Here `e + m i + 1 = m (i + 1)`, so the sums differ by the terms at `0` and `m (n + 1)`.
    have hindex (i : ℕ) : e + m * i + 1 = 0 + m * (i + 1) := by
      simp only [e, ite_true, Nat.mul_succ]
      omega
    have hfirst : f (0 + m * 0) = 0 := by
      simp only [f, mul_zero, add_zero, pow_zero, coeff_one, ite_eq_right hn.ne']
    have hlast : f (0 + m * (n + 1)) = 0 := by
      have hlt : n < 0 + m * (n + 1) := by
        simpa using (Nat.lt_succ_self n).trans_le (Nat.le_mul_of_pos_left (n + 1) hq)
      simp only [f]
      rw [coeff_of_lt_order n ((Nat.cast_lt.mpr hlt).trans_le
        (le_order_pow_of_constantCoeff_eq_zero _ hJ)), mul_zero]
    simp only [hindex]
    rw [Finset.sum_range_succ, Finset.sum_range_succ', hfirst, hlast]
  · refine Finset.sum_congr rfl fun i _ => congrArg f ?_
    simp only [e, ite_eq_right hq0.ne']
    omega

/-- The circular count with odd parts, as a sum of power coefficients: for `q < m` and
`n ≥ 1`, `c(O, m, q; n)` equals the sum over `j ≤ n` of `n / (q + m j)` times the coefficient
of `xⁿ` in `j^O(x)^{q + m j}` (a term with `q + m j = 0` is zero, as division by zero gives
zero).

Derived here as a step toward `compositionCountMod_odd_eq`. -/
theorem odd_circular_eq_power_sum {m q n : ℕ} (hq : q < m) (hn : 0 < n) :
    (circularCompositionCountMod (setMultiplicity {a | Odd a}) m q n : ℚ) =
      ∑ j ∈ Finset.range (n + 1),
        (n : ℚ) / (q + m * j : ℕ) *
          coeff n (partSeries (setMultiplicity {a | Odd a}) ^ (q + m * j)) :=
  circularCompositionCountMod_eq_sum_coeff_partSeries_pow _ hq hn

private theorem circular_binomial_weight {n k : ℕ} (hk : 2 * k < n) :
    (n : ℚ) / (n - 2 * k : ℕ) * ((n - k - 1).choose k : ℚ) =
      (n : ℚ) / (n - k : ℕ) * ((n - k).choose k : ℚ) := by
  have h₁ : n - k - 1 + 1 = n - k := by omega
  have h₂ : n - k - k = n - 2 * k := by omega
  have hc := Nat.choose_mul_succ_eq (n - k - 1) k
  rw [h₁, h₂] at hc
  have hc' : ((n - k - 1).choose k : ℚ) * (n - k : ℕ) =
      ((n - k).choose k : ℚ) * (n - 2 * k : ℕ) := by exact_mod_cast hc
  have hd₁ : ((n - k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : n - k ≠ 0)
  have hd₂ : ((n - 2 * k : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (by omega : n - 2 * k ≠ 0)
  field_simp
  linear_combination (n : ℚ) * hc'

private theorem odd_circular_binomial {m q n : ℕ} (hq : q < m) (hn : 0 < n) :
    (circularCompositionCountMod (setMultiplicity {a | Odd a}) m q n : ℚ) =
      ∑ᶠ k ∈ compositionHalfIndexSet m n q,
        ((n : ℚ) / (n - k : ℕ)) * ((n - k).choose k : ℚ) := by
  classical
  rw [half_finsum, odd_circular_eq_power_sum hq hn,
    residue_half_sum hq (fun t => (n : ℚ) / t *
      coeff n (partSeries (setMultiplicity {a | Odd a}) ^ t))]
  · apply Finset.sum_congr rfl
    intro k hk
    have hbound := (mem_compositionHalfIndexSet.mp (Finset.mem_filter.mp hk).2).2
    rw [odd_power_coeff_half hbound]
    exact circular_binomial_weight hbound
  · intro t ht
    rw [odd_power_coeff_zero hn t ht, mul_zero]

private noncomputable def oddSeriesComplex : PowerSeries ℂ :=
  map (algebraMap ℚ ℂ) (partSeries (setMultiplicity {a | Odd a}))

private theorem oddSeriesComplex_coeff_pow (r n : ℕ) :
    coeff n (oddSeriesComplex ^ r) =
      ((coeff n (partSeries (setMultiplicity {a | Odd a}) ^ r) : ℚ) : ℂ) := by
  rw [oddSeriesComplex, ← map_pow, coeff_map]
  rfl

private theorem oddSeriesComplex_constant : oddSeriesComplex.constantCoeff = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, oddSeriesComplex, coeff_map, odd_parts_coeff]
  simp

private theorem oddSeriesComplex_mul :
    oddSeriesComplex * (1 - X ^ 2) = (X : PowerSeries ℂ) := by
  let H : PowerSeries ℚ := (mk (1 : ℕ → ℚ)).subst ((X : PowerSeries ℚ) ^ 2)
  have hh : H * (1 - X ^ 2) = 1 := by
    let F : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ :=
      substAlgHom (HasSubst.X_pow (by decide : 2 ≠ 0))
    have h := congrArg F (mk_one_mul_one_sub_eq_one ℚ)
    simpa only [map_mul, map_sub, map_one, substAlgHom_X,
      coe_substAlgHom, H, F] using h
  have hq : partSeries (setMultiplicity {a | Odd a}) * (1 - X ^ 2) = X := by
    rw [odd_parts_eq, mul_assoc, hh, mul_one]
  have h := congrArg (map (algebraMap ℚ ℂ)) hq
  simpa only [map_mul, map_sub, map_one, map_pow, map_X, oddSeriesComplex] using h

private theorem quadratic_coeff (z : ℂ) (n : ℕ) :
    coeff n ((1 - C z * X - X ^ 2 : PowerSeries ℂ)⁻¹) =
      Polynomial.aeval z (generalizedFibonacciPolynomial 0 1 Polynomial.X 1 (n + 1)) := by
  let H := (1 - C z * X - X ^ 2 : PowerSeries ℂ)⁻¹
  have hu : (1 - C z * X - X ^ 2 : PowerSeries ℂ).constantCoeff ≠ 0 := by simp
  have hprod : (1 - C z * X - X ^ 2) * H = 1 := PowerSeries.mul_inv_cancel _ hu
  have hrec (r : ℕ) : coeff (r + 2) H = z * coeff (r + 1) H + coeff r H := by
    have h := congrArg (coeff (r + 2)) hprod
    rw [sub_mul, sub_mul, one_mul, map_sub, map_sub, mul_assoc,
      coeff_C_mul, coeff_succ_X_mul, coeff_X_pow_mul] at h
    simp only [coeff_one, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ite_false] at h
    linear_combination h
  have hzero : coeff 0 H = 1 := by simp [H, coeff_zero_eq_constantCoeff_apply]
  have hone : coeff 1 H = z := by
    have h := congrArg (coeff 1) hprod
    rw [sub_mul, sub_mul, one_mul, map_sub, map_sub, mul_assoc,
      coeff_C_mul, coeff_succ_X_mul, coeff_X_pow_mul'] at h
    simp only [hzero, mul_one, Nat.reduceLeDiff, ite_false, sub_zero, coeff_one,
      one_ne_zero, ite_false] at h
    linear_combination h
  induction n using Nat.twoStepInduction with
  | zero => simpa only [Nat.zero_add, generalizedFibonacciPolynomial_one, map_one] using hzero
  | one =>
      rw [show (1 : ℕ) + 1 = 0 + 2 from rfl,
        generalizedFibonacciPolynomial_add_two, generalizedFibonacciPolynomial_one,
        generalizedFibonacciPolynomial_zero, mul_one, mul_zero, add_zero, Polynomial.aeval_X]
      exact hone
  | more r ih₁ ih₂ =>
      rw [hrec, ih₁, ih₂]
      rw [show r + 2 + 1 = r + 1 + 2 by omega,
        generalizedFibonacciPolynomial_add_two 0 1 Polynomial.X 1 (r + 1)]
      simp only [map_add, map_mul, Polynomial.aeval_X, one_mul]

private theorem odd_linear_inverse (z : ℂ) :
    (1 - C z * oddSeriesComplex)⁻¹ =
      (1 - X ^ 2) * (1 - C z * X - X ^ 2 : PowerSeries ℂ)⁻¹ := by
  have hconst : (1 - C z * oddSeriesComplex).constantCoeff ≠ 0 := by
    simp [oddSeriesComplex_constant]
  apply (inv_eq_iff_mul_eq_one hconst).mpr
  have hfactor : (1 - C z * oddSeriesComplex) * (1 - X ^ 2) =
      (1 - C z * X - X ^ 2 : PowerSeries ℂ) := by
    rw [sub_mul, one_mul, mul_assoc, oddSeriesComplex_mul]
    ring
  rw [mul_right_comm, mul_comm (1 - X ^ 2), hfactor]
  apply PowerSeries.mul_inv_cancel
  simp

private theorem odd_linear_polynomial (z : ℂ) {n : ℕ} (hn : 0 < n) :
    (∑ r ∈ Finset.range (n + 1), z ^ r *
      ((coeff n (partSeries (setMultiplicity {a | Odd a}) ^ r) : ℚ) : ℂ)) =
      z * Polynomial.aeval z (generalizedFibonacciPolynomial 0 1 Polynomial.X 1 n) := by
  have hsum := coeff_geometric_product (1 : PowerSeries ℂ) (C z * oddSeriesComplex)
    (by simp [oddSeriesComplex_constant]) n
  simp only [one_mul, mul_pow, ← map_pow, coeff_C_mul,
    oddSeriesComplex_coeff_pow] at hsum
  rw [← hsum, odd_linear_inverse, sub_mul, one_mul, map_sub]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  cases r with
  | zero =>
      rw [coeff_X_pow_mul', ite_eq_right (by decide : ¬2 ≤ 1), sub_zero, quadratic_coeff]
      simp only [Nat.reduceAdd, generalizedFibonacciPolynomial_add_two,
        generalizedFibonacciPolynomial_zero, generalizedFibonacciPolynomial_one,
        mul_one, mul_zero, add_zero, Polynomial.aeval_X, map_one]
  | succ r =>
      rw [coeff_X_pow_mul _ 2 r, quadratic_coeff, quadratic_coeff,
        show r + 1 + 1 + 1 = r + 1 + 2 by omega,
        generalizedFibonacciPolynomial_add_two 0 1 Polynomial.X 1 (r + 1)]
      simp only [map_add, map_mul, Polynomial.aeval_X, one_mul, add_sub_cancel_right]

private theorem weighted_root_filter {m q : ℕ} (hq : q < m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) (T : Finset ℕ) (e : ℕ → ℕ) (a : ℕ → ℂ) :
    (1 / m : ℂ) * (∑ k ∈ Finset.range m,
      ζ ^ (-((k : ℤ) * q)) * ∑ j ∈ T, (ζ ^ k) ^ e j * a j) =
      ∑ j ∈ T, if e j % m = q then a j else 0 := by
  have hm : 0 < m := by omega
  have hz : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have horth (d : ℕ) :
      (∑ k ∈ Finset.range m, ζ ^ (-((k : ℤ) * q)) * (ζ ^ k) ^ d) =
        if d % m = q then (m : ℂ) else 0 := by
    have hnormalize (k : ℕ) : ζ ^ (-((k : ℤ) * q)) * (ζ ^ k) ^ d =
        (ζ ^ ((d : ℤ) - q)) ^ k := by
      rw [← pow_mul, ← zpow_natCast, ← zpow_add₀ hz, ← zpow_natCast, ← zpow_mul]
      congr 1
      push_cast
      ring
    simp_rw [hnormalize]
    have hmod : (m : ℤ) ∣ (d : ℤ) - q ↔ d % m = q := by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hq, eq_comm] using
        (Nat.modEq_iff_dvd (a := q) (b := d) (n := m)).symm
    by_cases hd : d % m = q
    · simp only [ite_eq_left hd, (hζ.zpow_eq_one_iff_dvd _).mpr (hmod.mpr hd),
        one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    · rw [ite_eq_right hd]
      have hne : ζ ^ ((d : ℤ) - q) ≠ 1 := by
        intro h
        exact hd (hmod.mp ((hζ.zpow_eq_one_iff_dvd _).mp h))
      have hpow : (ζ ^ ((d : ℤ) - q)) ^ m = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm ((d : ℤ) - q),
          zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
      have h := geom_sum_mul (ζ ^ ((d : ℤ) - q)) m
      rw [hpow, sub_self] at h
      exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have hterm (k : ℕ) :
      (1 / m : ℂ) * (ζ ^ (-((k : ℤ) * q)) * ((ζ ^ k) ^ e j * a j)) =
        ((1 / m : ℂ) * (ζ ^ (-((k : ℤ) * q)) * (ζ ^ k) ^ e j)) * a j := by ring
  simp_rw [hterm]
  rw [← Finset.sum_mul, ← Finset.mul_sum, horth]
  by_cases hjmod : e j % m = q
  · simp [hjmod, hmC]
  · simp [hjmod]

open scoped Classical in
private theorem half_filter {m q n : ℕ} (hq : q < m) :
    (Finset.range n).filter (fun k => k ∈ compositionHalfIndexSet m n q) =
      ((Finset.range n).filter (fun k => k ∈ compositionHalfIndexSet 1 n 0)).filter
        (fun k => (n - 2 * k) % m = q) := by
  ext k
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hkrange, hk⟩
    have hbound := (mem_compositionHalfIndexSet.mp hk).2
    exact ⟨⟨hkrange, (half_index_mod (by decide : 0 < 1) hbound).mpr (Nat.mod_one _)⟩,
      (half_index_mod hq hbound).mp hk⟩
  · rintro ⟨⟨hkrange, hk⟩, hmod⟩
    have hbound := (mem_compositionHalfIndexSet.mp hk).2
    exact ⟨hkrange, (half_index_mod hq hbound).mpr hmod⟩

open scoped Classical in
private theorem odd_linear_polynomial_sum (z : ℂ) {n : ℕ} (hn : 0 < n) :
    z * Polynomial.aeval z (generalizedFibonacciPolynomial 0 1 Polynomial.X 1 n) =
      ∑ k ∈ (Finset.range n).filter (fun k => k ∈ compositionHalfIndexSet 1 n 0),
        z ^ (n - 2 * k) * ((n - k - 1).choose k : ℂ) := by
  rw [← odd_linear_polynomial z hn]
  have h := residue_half_sum (m := 1) (q := 0) (n := n) (by decide)
    (fun t => z ^ t * ((coeff n (partSeries (setMultiplicity {a | Odd a}) ^ t) : ℚ) : ℂ))
    (by
      intro t ht
      rw [odd_power_coeff_zero hn t ht, Rat.cast_zero, mul_zero])
  simp only [Nat.one_mul, Nat.zero_add] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro k hk
  rw [odd_power_coeff_half (mem_compositionHalfIndexSet.mp (Finset.mem_filter.mp hk).2).2]
  simp only [Rat.cast_natCast]

private theorem odd_linear_roots {m q n : ℕ} (hq : q < m) (hn : 0 < n) :
    (compositionCountMod (setMultiplicity {a | Odd a}) m q n : ℂ) =
      (1 / m : ℂ) * ∑ k ∈ Finset.range m,
        Complex.exp (2 * Real.pi * Complex.I / m) ^ ((k : ℤ) * (1 - (q : ℤ))) *
          Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / m) ^ k)
            (generalizedFibonacciPolynomial 0 1 Polynomial.X 1 n) := by
  classical
  let ζ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hm : 0 < m := by omega
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m (Nat.ne_of_gt hm)
  have hz : ζ ≠ 0 := Complex.exp_ne_zero _
  rw [odd_linear_binomial hq hn, half_finsum, half_filter hq, Nat.cast_sum, Finset.sum_filter]
  have h := weighted_root_filter hq hζ
    ((Finset.range n).filter (fun k => k ∈ compositionHalfIndexSet 1 n 0))
    (fun k => n - 2 * k) (fun k => ((n - k - 1).choose k : ℂ))
  rw [← h]
  apply congrArg ((1 / m : ℂ) * ·)
  apply Finset.sum_congr rfl
  intro k hk
  rw [← odd_linear_polynomial_sum (ζ ^ k) hn]
  have he : ζ ^ (-((k : ℤ) * q)) * ζ ^ k = ζ ^ ((k : ℤ) * (1 - (q : ℤ))) := by
    rw [← zpow_natCast, ← zpow_add₀ hz]
    congr 1
    ring
  rw [← mul_assoc, he]

private theorem odd_circular_inverse (z : ℂ) :
    X * C z * derivative oddSeriesComplex * (1 - C z * oddSeriesComplex)⁻¹ =
      (2 - C z * X) * (1 - C z * X - X ^ 2 : PowerSeries ℂ)⁻¹ -
        2 * (1 - X ^ 2)⁻¹ := by
  let D := (1 - X ^ 2 : PowerSeries ℂ)
  let Q := (1 - C z * X - X ^ 2 : PowerSeries ℂ)
  have hD : D * D⁻¹ = 1 := by apply PowerSeries.mul_inv_cancel; simp [D]
  have hQ : Q * Q⁻¹ = 1 := by apply PowerSeries.mul_inv_cancel; simp [Q]
  have h := congrArg (derivative (R := ℂ)) oddSeriesComplex_mul
  simp only [Derivation.leibniz, smul_eq_mul, map_sub, derivative_one,
    derivative_X_sq, derivative_X, zero_sub, map_ofNat] at h
  have hder : derivative oddSeriesComplex * D = 1 + 2 * X * oddSeriesComplex := by
    dsimp only [D]
    linear_combination h
  have hderD : D * derivative oddSeriesComplex * D = 1 + X ^ 2 := by
    rw [mul_comm D, hder]
    calc
      (1 + 2 * X * oddSeriesComplex) * D = D + 2 * X * (oddSeriesComplex * D) := by ring
      _ = 1 + X ^ 2 := by rw [oddSeriesComplex_mul]; dsimp only [D]; ring
  have hdconst : D.constantCoeff ≠ 0 := by simp [D]
  have hpoint : D * derivative oddSeriesComplex = (1 + X ^ 2) * D⁻¹ :=
    (eq_mul_inv_iff_mul_eq hdconst).mpr hderD
  rw [odd_linear_inverse]
  change X * C z * derivative oddSeriesComplex * (D * Q⁻¹) =
    (2 - C z * X) * Q⁻¹ - 2 * D⁻¹
  calc
    X * C z * derivative oddSeriesComplex * (D * Q⁻¹) =
        C z * X * (D * derivative oddSeriesComplex) * Q⁻¹ := by ring
    _ = C z * X * ((1 + X ^ 2) * D⁻¹) * Q⁻¹ := by rw [hpoint]
    _ = ((2 - C z * X) * D - 2 * Q) * D⁻¹ * Q⁻¹ := by dsimp only [D, Q]; ring
    _ = (2 - C z * X) * (D * D⁻¹) * Q⁻¹ - 2 * D⁻¹ * (Q * Q⁻¹) := by ring
    _ = (2 - C z * X) * Q⁻¹ - 2 * D⁻¹ := by simp only [hD, hQ, mul_one]

private theorem lucas_fibonacci_polynomial (z : ℂ) (n : ℕ) :
    Polynomial.aeval z (generalizedFibonacciPolynomial 2 Polynomial.X Polynomial.X 1 n) =
      2 * Polynomial.aeval z (generalizedFibonacciPolynomial 0 1 Polynomial.X 1 (n + 1)) -
        z * Polynomial.aeval z (generalizedFibonacciPolynomial 0 1 Polynomial.X 1 n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [Nat.zero_add, generalizedFibonacciPolynomial_zero,
      generalizedFibonacciPolynomial_one, map_ofNat, map_one, map_zero, mul_one, mul_zero, sub_zero]
  | one =>
      rw [generalizedFibonacciPolynomial_one,
        show (1 : ℕ) + 1 = 0 + 2 from rfl, generalizedFibonacciPolynomial_add_two,
        generalizedFibonacciPolynomial_zero, generalizedFibonacciPolynomial_one]
      simp only [mul_one, mul_zero, add_zero, Polynomial.aeval_X, map_one]
      ring
  | more r ih₁ ih₂ =>
      rw [generalizedFibonacciPolynomial_add_two 2 Polynomial.X Polynomial.X 1 r,
        map_add, map_mul, map_mul, Polynomial.aeval_X, map_one, one_mul, ih₁, ih₂]
      simp only [show r + 2 + 1 = r + 1 + 2 by omega,
        generalizedFibonacciPolynomial_add_two 0 1 Polynomial.X 1 (r + 1),
        generalizedFibonacciPolynomial_add_two 0 1 Polynomial.X 1 r,
        map_add, map_mul, Polynomial.aeval_X, one_mul]
      ring

private theorem quadratic_lucas_coeff (z : ℂ) {n : ℕ} (hn : 0 < n) :
    coeff n ((2 - C z * X) * (1 - C z * X - X ^ 2 : PowerSeries ℂ)⁻¹) =
      Polynomial.aeval z (generalizedFibonacciPolynomial 2 Polynomial.X Polynomial.X 1 n) := by
  rw [sub_mul, map_sub]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [two_mul, map_add, ← two_mul, mul_assoc, coeff_C_mul,
    coeff_succ_X_mul, quadratic_coeff, quadratic_coeff, lucas_fibonacci_polynomial]

private theorem inverse_square_coeff (n : ℕ) :
    coeff n ((1 - X ^ 2 : PowerSeries ℂ)⁻¹) = if 2 ∣ n then 1 else 0 := by
  let F : PowerSeries ℂ →ₐ[ℂ] PowerSeries ℂ :=
    substAlgHom (HasSubst.X_pow (by decide : 2 ≠ 0))
  have h := congrArg F (mk_one_mul_one_sub_eq_one ℂ)
  simp only [F, map_mul, map_sub, map_one, substAlgHom_X, coe_substAlgHom] at h
  have hinv : (mk (1 : ℕ → ℂ)).subst ((X : PowerSeries ℂ) ^ 2) =
      (1 - X ^ 2 : PowerSeries ℂ)⁻¹ :=
    (eq_inv_iff_mul_eq_one (by simp)).mpr h
  rw [← hinv, coeff_subst_X_pow (by decide : 2 ≠ 0)]
  simp only [coeff_mk, Pi.one_apply, map_one]

private theorem odd_circular_coeff (z : ℂ) {n : ℕ} (hn : 0 < n) :
    coeff n (X * C z * derivative oddSeriesComplex * (1 - C z * oddSeriesComplex)⁻¹) =
      Polynomial.aeval z (generalizedFibonacciPolynomial 2 Polynomial.X Polynomial.X 1 n) -
        (1 + (-1) ^ n) := by
  rw [odd_circular_inverse, map_sub, quadratic_lucas_coeff z hn,
    two_mul, map_add, ← two_mul, inverse_square_coeff]
  rw [neg_one_pow_eq_ite]
  by_cases he : Even n
  · simp only [he, ite_true, even_iff_two_dvd.mp he, mul_one]
    norm_num
  · have hndiv : ¬2 ∣ n := fun h => he (even_iff_two_dvd.mpr h)
    simp only [he, hndiv, ite_false, mul_zero]
    norm_num

private theorem odd_circular_polynomial (z : ℂ) {n : ℕ} (hn : 0 < n) :
    (∑ t ∈ Finset.range (n + 1), z ^ t * ((n : ℂ) / t) *
      coeff n (oddSeriesComplex ^ t)) =
      Polynomial.aeval z (generalizedFibonacciPolynomial 2 Polynomial.X Polynomial.X 1 n) -
        (1 + (-1) ^ n) := by
  let f := fun t : ℕ => z ^ t * ((n : ℂ) / t) * coeff n (oddSeriesComplex ^ t)
  have h := coeff_geometric_product (X * C z * derivative oddSeriesComplex)
    (C z * oddSeriesComplex) (by simp [oddSeriesComplex_constant]) n
  have hterms : (∑ r ∈ Finset.range (n + 1),
      coeff n (X * C z * derivative oddSeriesComplex * (C z * oddSeriesComplex) ^ r)) =
      ∑ r ∈ Finset.range (n + 1), f (r + 1) := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [mul_pow, ← map_pow]
    have heq : X * C z * derivative oddSeriesComplex * (C (z ^ r) * oddSeriesComplex ^ r) =
        C (z ^ (r + 1)) * (X * oddSeriesComplex ^ r * derivative oddSeriesComplex) := by
      rw [pow_succ, map_mul]
      ring
    rw [heq, coeff_C_mul, pointed_power_coeff]
    simp only [f, Nat.cast_add, Nat.cast_one, mul_assoc]
  rw [hterms, odd_circular_coeff z hn] at h
  have hf0 : f 0 = 0 := by simp [f]
  have htail : f (n + 1) = 0 := by
    dsimp only [f]
    rw [oddSeriesComplex_coeff_pow,
      odd_power_coeff_zero hn (n + 1) (by omega), Rat.cast_zero, mul_zero]
  have hshift := Finset.sum_range_succ' f (n + 1)
  rw [Finset.sum_range_succ] at hshift
  simp only [hf0, htail, add_zero] at hshift
  exact hshift.trans h.symm

open scoped Classical in
private theorem odd_circular_polynomial_sum (z : ℂ) {n : ℕ} (hn : 0 < n) :
    Polynomial.aeval z (generalizedFibonacciPolynomial 2 Polynomial.X Polynomial.X 1 n) -
        (1 + (-1) ^ n) =
      ∑ k ∈ (Finset.range n).filter (fun k => k ∈ compositionHalfIndexSet 1 n 0),
        z ^ (n - 2 * k) *
          (((n : ℚ) / (n - k : ℕ) * ((n - k).choose k : ℚ) : ℚ) : ℂ) := by
  rw [← odd_circular_polynomial z hn]
  have h := residue_half_sum (m := 1) (q := 0) (n := n) (by decide)
    (fun t => z ^ t * ((n : ℂ) / t) * coeff n (oddSeriesComplex ^ t)) (by
      intro t ht
      rw [oddSeriesComplex_coeff_pow, odd_power_coeff_zero hn t ht, Rat.cast_zero, mul_zero])
  simp only [Nat.one_mul, Nat.zero_add] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro k hk
  have hbound := (mem_compositionHalfIndexSet.mp (Finset.mem_filter.mp hk).2).2
  rw [oddSeriesComplex_coeff_pow, odd_power_coeff_half hbound]
  have hw := congrArg (fun x : ℚ => (x : ℂ)) (circular_binomial_weight hbound)
  simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_natCast] at hw
  simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_natCast]
  rw [mul_assoc, hw]

private theorem odd_circular_roots {m q n : ℕ} (hq : q < m) (hn : 0 < n) :
    (circularCompositionCountMod (setMultiplicity {a | Odd a}) m q n : ℂ) =
      -(1 + (-1) ^ n) * (0 : ℂ) ^ q + (1 / m : ℂ) * ∑ k ∈ Finset.range m,
        Complex.exp (2 * Real.pi * Complex.I / m) ^ (-((k : ℤ) * q)) *
          Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / m) ^ k)
            (generalizedFibonacciPolynomial 2 Polynomial.X Polynomial.X 1 n) := by
  classical
  let ζ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hm : 0 < m := by omega
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m (Nat.ne_of_gt hm)
  have hcount := congrArg (fun x : ℚ => (x : ℂ)) (odd_circular_binomial hq hn)
  rw [half_finsum, half_filter hq, Finset.sum_filter] at hcount
  simp only [Rat.cast_natCast, Rat.cast_sum, apply_ite, Rat.cast_zero] at hcount
  have h := weighted_root_filter hq hζ
    ((Finset.range n).filter (fun k => k ∈ compositionHalfIndexSet 1 n 0))
    (fun k => n - 2 * k)
    (fun k => (((n : ℚ) / (n - k : ℕ) * ((n - k).choose k : ℚ) : ℚ) : ℂ))
  rw [← h] at hcount
  simp_rw [← odd_circular_polynomial_sum _ hn] at hcount
  have hzero : (1 / m : ℂ) * (∑ k ∈ Finset.range m, ζ ^ (-((k : ℤ) * q))) =
      (0 : ℂ) ^ q := by
    have h := weighted_root_filter hq hζ {0} (fun _ => 0) (fun _ => 1)
    simp only [Finset.sum_singleton, pow_zero, mul_one] at h
    by_cases hq0 : q = 0
    · simpa [hq0] using h
    · simpa [hq0, Ne.symm hq0] using h
  have hexpand : (1 / m : ℂ) * (∑ k ∈ Finset.range m,
      ζ ^ (-((k : ℤ) * q)) *
        (Polynomial.aeval (ζ ^ k)
          (generalizedFibonacciPolynomial 2 Polynomial.X Polynomial.X 1 n) - (1 + (-1) ^ n))) =
      (1 / m : ℂ) * (∑ k ∈ Finset.range m, ζ ^ (-((k : ℤ) * q)) *
        Polynomial.aeval (ζ ^ k)
          (generalizedFibonacciPolynomial 2 Polynomial.X Polynomial.X 1 n)) -
        ((1 / m : ℂ) * ∑ k ∈ Finset.range m, ζ ^ (-((k : ℤ) * q))) * (1 + (-1) ^ n) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mul_sub, mul_assoc]
  rw [hexpand, hzero] at hcount
  linear_combination hcount

/-- Theorem 13: for `m ≥ 1`, `ζ = e^{2πi/m}`, `0 ≤ q < m` and `n ≥ 1`, with Fibonacci and
Lucas polynomials `𝓕_n`, `𝓛_n` (`𝓕_0 = 0, 𝓕_1 = 1`, `𝓛_0 = 2, 𝓛_1 = z`,
`P_{n+2} = z P_{n+1} + P_n`) and `S(m, n, q) = {k : 2k ≡ n - q (mod m), 0 ≤ k ≤ ⌊(n-1)/2⌋}`:
`b(O, m, q; n) = (1/m)∑_{k<m} ζ^{k(1-q)} 𝓕_n(ζ^k) = ∑_{k ∈ S(m,n,q)} C(n-k-1, k)` and
`c(O, m, q; n) = -(1 + (-1)ⁿ)0^q + (1/m)∑_{k<m} ζ^{-kq} 𝓛_n(ζ^k)
  = ∑_{k ∈ S(m,n,q)} (n/(n-k)) C(n-k, k)`, where `O` is the set of odd naturals.

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Theorem 13 (`jis-2024-24.3.6-thm-13`). -/
public theorem compositionCountMod_odd_eq {m q n : ℕ} (hq : q < m) (hn : 0 < n) :
    ((compositionCountMod (setMultiplicity {a | Odd a}) m q n : ℂ)
        = (1 / m : ℂ) * ∑ k ∈ Finset.range m,
            Complex.exp (2 * Real.pi * Complex.I / m) ^ ((k : ℤ) * (1 - (q : ℤ)))
              * Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / m) ^ k)
                  (generalizedFibonacciPolynomial 0 1 Polynomial.X 1 n) ∧
      compositionCountMod (setMultiplicity {a | Odd a}) m q n
        = ∑ᶠ k ∈ compositionHalfIndexSet m n q, (n - k - 1).choose k) ∧
    ((circularCompositionCountMod (setMultiplicity {a | Odd a}) m q n : ℂ)
        = -(1 + (-1) ^ n) * (0 : ℂ) ^ q + (1 / m : ℂ) * ∑ k ∈ Finset.range m,
            Complex.exp (2 * Real.pi * Complex.I / m) ^ (-((k : ℤ) * q))
              * Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / m) ^ k)
                  (generalizedFibonacciPolynomial 2 Polynomial.X Polynomial.X 1 n) ∧
      (circularCompositionCountMod (setMultiplicity {a | Odd a}) m q n : ℚ)
        = ∑ᶠ k ∈ compositionHalfIndexSet m n q,
            ((n : ℚ) / (n - k : ℕ)) * ((n - k).choose k : ℚ))
    := by
  exact ⟨⟨odd_linear_roots hq hn, odd_linear_binomial hq hn⟩,
    ⟨odd_circular_roots hq hn, odd_circular_binomial hq hn⟩⟩


end MetaMathlibExt
