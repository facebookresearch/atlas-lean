/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.CompositionIndexSets
public import MathlibExt.Combinatorics.Enumerative.CompositionsOddParts
import Mathlib.RingTheory.PowerSeries.WellKnown
public import MathlibExt.Combinatorics.Enumerative.CircularCompositionGeneratingFunction
import MathlibExt.Combinatorics.Enumerative.CompositionsOddPartsCompositionCountModOddEq

/-!
# Compositions with `a` colors on a part `a`

With `ν(a) = a` colors on a part `a`, the part series is `j_ν(x) = x/(1 - x)²`, and that of the
odd numbers is `j_O(x) = x/(1 - x²)`, so `j_ν(x²) = j_O(x)²`. Hence the coefficient of `xⁿ` in
`j_ν(x)^t` is the coefficient of `x²ⁿ` in `j_O(x)^{2t}`. The linear and circular generating
functions of Theorem 3 give the counts with a number of parts in a residue class as finite sums
of such coefficients, weighted by `n/t = 2n/(2t)` in the circular case. So for `q < m` and
`n ≥ 1` the two counts at `(m, q, n)` for `ν` are those at `(2m, 2q, 2n)` for odd parts, and
Theorem 13 for odd parts, with `S(2m, 2n, 2q) = T(m, n, q)` (Lemma 18), writes them as sums over
the index set `T(m, n, q)`.

The paper's analytic proof substitutes `x²` into the generating functions, using the same
identity `j_ν(x²) = j_O(x)²`; here it is applied to the coefficients of powers of the two part
series.

## References

* Joshua P. Bowman, *Compositions with an Odd Number of Parts, and Other Congruences*,
  Journal of Integer Sequences 27 (2024), Article 24.3.6, Theorem 17 (p. 28) and its
  analytic proof (p. 29), with Lemma 18 (p. 29), Theorem 3 (p. 9) and Theorem 13 (p. 23).
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Bowman/bowman4.pdf
-/

@[expose] public section

namespace MetaMathlibExt

open PowerSeries

-- The part series of `ν(a) = a` is `x/(1 - x)²`.
private theorem partSeries_id_eq : partSeries id = X * (mk 1 : PowerSeries ℚ) ^ 2 := by
  ext N
  cases N with
  | zero => simp [coeff_partSeries]
  | succ N =>
      rw [coeff_succ_X_mul, show (2 : ℕ) = 1 + 1 from rfl, mk_one_pow_eq_mk_choose_add, coeff_mk,
        coeff_partSeries, ite_eq_right (Nat.succ_ne_zero N)]
      simp only [id_eq, Nat.choose_one_right]
      push_cast
      ring

-- The part series of the odd numbers is `x/(1 - x²)`. The proof follows the private one in
-- `MathlibExt.Combinatorics.Enumerative.CompositionsOddPartsCompositionCountModOddEq`.
private theorem partSeries_odd_eq :
    partSeries (setMultiplicity {a | Odd a}) =
      X * (mk 1 : PowerSeries ℚ).subst (X ^ 2 : PowerSeries ℚ) := by
  ext N
  cases N with
  | zero => simp [coeff_partSeries]
  | succ N =>
      rw [coeff_succ_X_mul, coeff_subst_X_pow two_ne_zero, coeff_partSeries]
      simp [setMultiplicity, Nat.odd_add_one, ← even_iff_two_dvd]

-- As `j_O(x)² = j_ν(x²)`, the coefficient of `x²ⁿ` in `j_O(x)^{2t}` is that of `xⁿ` in `j_ν(x)^t`.
private theorem coeff_partSeries_odd_pow (t n : ℕ) :
    coeff (2 * n) (partSeries (setMultiplicity {a | Odd a}) ^ (2 * t)) =
      coeff n (partSeries id ^ t) := by
  have hX : HasSubst (X ^ 2 : PowerSeries ℚ) := .X_pow two_ne_zero
  have h : partSeries (setMultiplicity {a | Odd a}) ^ 2 = (partSeries id).subst (X ^ 2) := by
    rw [partSeries_odd_eq, partSeries_id_eq, subst_mul hX, subst_X hX, subst_pow hX, mul_pow]
  rw [pow_mul, h, ← subst_pow hX, coeff_subst_X_pow two_ne_zero]
  simp

private theorem constantCoeff_partSeries (μ : ℕ → ℕ) : (partSeries μ).constantCoeff = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_partSeries]
  simp

-- For `q < m`, the linear count as a sum of coefficients of powers of the part series.
private theorem count_eq_power_sum (μ : ℕ → ℕ) {m q n : ℕ} (hq : q < m) :
    (compositionCountMod μ m q n : ℚ) =
      ∑ j ∈ Finset.range (n + 1), coeff n (partSeries μ ^ (q + m * j)) := by
  have hm : m ≠ 0 := by omega
  have h := congrArg (coeff n) (bowman_ordinary_residue μ hq)
  rw [coeff_mk, coeff_geometric_product _ _ (by simp [constantCoeff_partSeries, hm])] at h
  simpa only [← pow_mul, ← pow_add] using h

/-- The circular count with `ν(a) = a` colors for a part `a`, as a sum of power
coefficients: for `q < m` and `n ≥ 1`, `c(ℕ_[ν], m, q; n)` equals the sum over `j ≤ n` of
`n / (q + m j)` times the coefficient of `xⁿ` in `j^ν(x)^{q + m j}` (a term with `q + m j = 0`
is zero, as division by zero gives zero).

Derived here as a step toward `compositionCountMod_id_eq`. -/
theorem id_circular_eq_power_sum {m q n : ℕ} (hq : q < m) (hn : 0 < n) :
    (circularCompositionCountMod id m q n : ℚ) =
      ∑ j ∈ Finset.range (n + 1),
        (n : ℚ) / (q + m * j : ℕ) * coeff n (partSeries id ^ (q + m * j)) :=
  circularCompositionCountMod_eq_sum_coeff_partSeries_pow id hq hn

-- For `q < m` and any weights `w`, the power sum for odd parts at `(2m, 2q, 2n)` is the one for
-- `ν(a) = a` at `(m, q, n)`; its terms with `j > n` vanish, as then `n < q + m j`.
private theorem odd_power_sum_eq {m q n : ℕ} (hq : q < m) (w : ℕ → ℚ) :
    ∑ j ∈ Finset.range (2 * n + 1), w j *
        coeff (2 * n) (partSeries (setMultiplicity {a | Odd a}) ^ (2 * q + 2 * m * j)) =
      ∑ j ∈ Finset.range (n + 1), w j * coeff n (partSeries id ^ (q + m * j)) := by
  simp only [mul_assoc 2 m, ← mul_add 2 q, coeff_partSeries_odd_pow]
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_).symm
  have hlt : n < q + m * j := by
    have := Nat.le_mul_of_pos_left j (Nat.zero_lt_of_lt hq)
    rw [Finset.mem_range] at hj
    omega
  rw [coeff_of_lt_order n ((Nat.cast_lt.mpr hlt).trans_le
    (le_order_pow_of_constantCoeff_eq_zero _ (constantCoeff_partSeries id))), mul_zero]

/-- Theorem 17: for `m ≥ 1`, `0 ≤ q < m` and `n ≥ 1`, with `ν(a) = a` colors for a part `a`
(the multiset `ℕ_[ν]`) and `T(m, n, q) = {k : k ≡ n - q (mod m), 0 ≤ k ≤ n - 1}`:
`b(ℕ_[ν], m, q; n) = b(O, 2m, 2q; 2n) = ∑_{k ∈ T(m,n,q)} C(2n-k-1, k)` and
`c(ℕ_[ν], m, q; n) = c(O, 2m, 2q; 2n) = ∑_{k ∈ T(m,n,q)} (2n/(2n-k)) C(2n-k, k)`.

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Theorem 17 (`jis-2024-24.3.6-thm-17`). -/
public theorem compositionCountMod_id_eq {m q n : ℕ} (hq : q < m) (hn : 0 < n) :
    (compositionCountMod id m q n
        = compositionCountMod (setMultiplicity {a | Odd a}) (2 * m) (2 * q) (2 * n) ∧
      compositionCountMod id m q n
        = ∑ᶠ k ∈ compositionIndexSet m n q, (2 * n - k - 1).choose k) ∧
    (circularCompositionCountMod id m q n
        = circularCompositionCountMod (setMultiplicity {a | Odd a}) (2 * m) (2 * q) (2 * n) ∧
      (circularCompositionCountMod id m q n : ℚ)
        = ∑ᶠ k ∈ compositionIndexSet m n q,
            ((2 * n : ℚ) / (2 * n - k : ℕ)) * ((2 * n - k).choose k : ℚ)) := by
  have hq₂ : 2 * q < 2 * m := by omega
  have hlin : compositionCountMod id m q n =
      compositionCountMod (setMultiplicity {a | Odd a}) (2 * m) (2 * q) (2 * n) := by
    have h := odd_power_sum_eq (n := n) hq 1
    simp only [Pi.one_apply, one_mul, ← count_eq_power_sum _ hq, ← count_eq_power_sum _ hq₂] at h
    exact_mod_cast h.symm
  have hcirc : circularCompositionCountMod id m q n =
      circularCompositionCountMod (setMultiplicity {a | Odd a}) (2 * m) (2 * q) (2 * n) := by
    have h := odd_power_sum_eq (n := n) hq fun j => (n : ℚ) / (q + m * j : ℕ)
    rw [← id_circular_eq_power_sum hq hn] at h
    rw [← Nat.cast_inj (R := ℚ), ← h, odd_circular_eq_power_sum hq₂ (by omega)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc 2 m, ← mul_add 2 q, Nat.cast_mul, Nat.cast_mul 2, mul_div_mul_left _ _ (by simp)]
  -- Theorem 13 for odd parts at `(2m, 2q, 2n)`, with `S(2m, 2n, 2q) = T(m, n, q)`.
  have hodd := compositionCountMod_odd_eq hq₂ (show 0 < 2 * n by omega)
  rw [compositionHalfIndexSet_double, ← hlin, ← hcirc] at hodd
  exact ⟨⟨hlin, hodd.1.2⟩, hcirc, by simpa using hodd.2.2⟩

end MetaMathlibExt
