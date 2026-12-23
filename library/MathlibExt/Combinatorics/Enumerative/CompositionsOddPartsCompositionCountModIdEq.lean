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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
public import MathlibExt.Combinatorics.Enumerative.CircularCompositionGeneratingFunction
import MathlibExt.Combinatorics.Enumerative.CompositionsOddPartsCompositionCountModOddEq

/-!
# Compositions with `a` colors on a part `a`

With `ν(a) = a` colors on a part `a`, the part series is `j(x) = x/(1 - x)²`, so
`j(x)^t = x^t (1 - x)^{-2t}` and the coefficient of `xⁿ` in `j(x)^t` is
`C(n + t - 1, 2t - 1)` for `t ≥ 1`. The linear and circular generating functions of Theorem 3
then give the counts with a number of parts in a residue class as finite sums of these
coefficients, weighted by `n/t` in the circular case, where the coefficient of `xⁿ` in
`x j(x)^{t-1} j'(x)` is `n/t` times that in `j(x)^t`. Writing the number of parts as `n - k`
turns the sums into sums over the index set `T(m, n, q)`, and Theorem 13 for odd parts, read at
`(2m, 2q, 2n)` with `S(2m, 2n, 2q) = T(m, n, q)` (Lemma 18), gives the same sums for
compositions of `2n` into odd parts.

The paper's analytic proof instead substitutes `x²` into the generating functions, using the
identity `j_ν(x²) = j_O(x)²` between the two part series; here both sides are computed in closed
form.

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

private theorem constantCoeff_partSeries_id : (partSeries id).constantCoeff = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_partSeries]
  simp

-- The coefficients of `j(x)^(r + 1) = x^(r + 1) (1 - x)^{-(2r + 2)}`.
private theorem coeff_partSeries_id_pow (r N : ℕ) :
    coeff N (partSeries id ^ (r + 1)) = ((N + r).choose (2 * r + 1) : ℚ) := by
  rw [partSeries_id_eq, mul_pow, ← pow_mul, show 2 * (r + 1) = 2 * r + 1 + 1 by ring,
    mk_one_pow_eq_mk_choose_add, coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_mk, show 2 * r + 1 + (N - (r + 1)) = N + r by omega]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

private theorem coeff_partSeries_id_pow_eq_zero {n t : ℕ} (hn : 0 < n)
    (ht : ¬(0 < t ∧ t ≤ n)) : coeff n (partSeries id ^ t) = 0 := by
  cases t with
  | zero => simp [coeff_one, Nat.ne_of_gt hn]
  | succ r =>
      rw [coeff_partSeries_id_pow, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

-- With `n - k` parts the coefficient is `C(2n - k - 1, k)`.
private theorem coeff_partSeries_id_pow_sub {n k : ℕ} (hk : k < n) :
    coeff n (partSeries id ^ (n - k)) = ((2 * n - k - 1).choose k : ℚ) := by
  obtain ⟨r, hr⟩ : ∃ r, n - k = r + 1 := ⟨n - k - 1, by omega⟩
  rw [hr, coeff_partSeries_id_pow, show n + r = 2 * n - k - 1 by omega,
    Nat.choose_symm_of_eq_add (by omega : 2 * n - k - 1 = 2 * r + 1 + k)]

-- The linear count as a sum of coefficients of powers of the part series.
private theorem id_count_eq_power_sum {m q n : ℕ} (hq : q < m) :
    (compositionCountMod id m q n : ℚ) =
      ∑ j ∈ Finset.range (n + 1), coeff n (partSeries id ^ (q + m * j)) := by
  have hm : m ≠ 0 := by omega
  have h := congrArg (coeff n) (bowman_ordinary_residue id hq)
  rw [coeff_mk, coeff_geometric_product _ _ (by simp [constantCoeff_partSeries_id, hm])] at h
  simpa only [← pow_mul, ← pow_add] using h

-- The circular count, through the pointed series `x j'(x)`.
/-- The circular count with `ν(a) = a` colors for a part `a`, as a sum of power
coefficients: for `q < m` and `n ≥ 1`, `c(ℕ_[ν], m, q; n)` equals the sum over `j ≤ n` of
`n / (q + m j)` times the coefficient of `xⁿ` in `j^ν(x)^{q + m j}` (a term with `q + m j = 0`
is zero, as division by zero gives zero).

Derived here as a step toward `compositionCountMod_id_eq`. -/
theorem id_circular_eq_power_sum {m q n : ℕ} (hq : q < m) (hn : 0 < n) :
    (circularCompositionCountMod id m q n : ℚ) =
      ∑ j ∈ Finset.range (n + 1),
        (n : ℚ) / (q + m * j : ℕ) * coeff n (partSeries id ^ (q + m * j)) := by
  let J := partSeries id
  let f := fun t : ℕ => (n : ℚ) / t * coeff n (J ^ t)
  have hm : 0 < m := by omega
  have he : (if q = 0 then m - 1 else q - 1) < m := by split <;> omega
  have h := congrArg (coeff n) (circularSeries_linear id hq)
  rw [coeff_mk, linearSeries_eq id he, ← mul_assoc,
    coeff_geometric_product _ _ (by simp [constantCoeff_partSeries_id, Nat.ne_of_gt hm])] at h
  have hterms : (∑ j ∈ Finset.range (n + 1),
      coeff n (X * derivative J * J ^ (if q = 0 then m - 1 else q - 1) * (J ^ m) ^ j)) =
      ∑ j ∈ Finset.range (n + 1), f ((if q = 0 then m - 1 else q - 1) + m * j + 1) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [← pow_mul]
    have heq : X * derivative J * J ^ (if q = 0 then m - 1 else q - 1) * J ^ (m * j) =
        X * J ^ ((if q = 0 then m - 1 else q - 1) + m * j) * derivative J := by
      rw [pow_add]
      ring
    rw [heq, pointed_power_coeff]
    simp only [f, Nat.cast_add, Nat.cast_one]
  rw [hterms] at h
  refine h.trans ?_
  change (∑ j ∈ Finset.range (n + 1), f ((if q = 0 then m - 1 else q - 1) + m * j + 1)) =
    ∑ j ∈ Finset.range (n + 1), f (q + m * j)
  by_cases hq0 : q = 0
  · have hf0 : f 0 = 0 := by simp [f]
    have htail : f (m * (n + 1)) = 0 := by
      have hmn : n < m * (n + 1) := by
        have := Nat.le_mul_of_pos_left (n + 1) hm
        omega
      simp only [f, J, coeff_partSeries_id_pow_eq_zero hn (by omega : ¬(0 < m * (n + 1) ∧
        m * (n + 1) ≤ n)), mul_zero]
    have hshift := Finset.sum_range_succ' (fun j => f (m * j)) (n + 1)
    rw [Finset.sum_range_succ] at hshift
    simp only [Nat.mul_zero, hf0, htail, add_zero] at hshift
    rw [hq0]
    simp only [zero_add]
    rw [hshift]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    simp only [↓reduceIte, Nat.mul_add, Nat.mul_one]
    omega
  · apply Finset.sum_congr rfl
    intro j _
    congr 1
    rw [ite_eq_right hq0]
    omega

-- Membership in `T(m, n, q)` for `k < n`: the number of parts `n - k` is `q` modulo `m`.
private theorem mem_compositionIndexSet_iff_mod {m q n k : ℕ} (hq : q < m) (hk : k < n) :
    k ∈ compositionIndexSet m n q ↔ (n - k) % m = q := by
  rw [mem_compositionIndexSet, and_iff_left hk, Int.modEq_iff_dvd]
  have he : (n : ℤ) - q - k = ((n - k : ℕ) : ℤ) - q := by
    rw [Nat.cast_sub hk.le]
    ring
  rw [he]
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hq, eq_comm] using
    (Nat.modEq_iff_dvd (a := q) (b := n - k) (n := m)).symm

open scoped Classical in
private theorem finsum_mem_compositionIndexSet {R : Type*} [AddCommMonoid R] (m n q : ℕ)
    (f : ℕ → R) :
    (∑ᶠ k ∈ compositionIndexSet m n q, f k) =
      ∑ k ∈ (Finset.range n).filter (fun k => k ∈ compositionIndexSet m n q), f k := by
  apply finsum_mem_eq_sum_of_subset
  · intro k hk
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (mem_compositionIndexSet.mp hk.1).2, hk.1⟩
  · intro k hk
    exact (Finset.mem_filter.mp hk).2

-- A residue-class sum over numbers of parts `t = q + m j` is a sum over `k = n - t` in
-- `T(m, n, q)`, when only `0 < t ≤ n` contributes.
open scoped Classical in
private theorem residue_sum_eq_index_sum {R : Type*} [AddCommMonoid R] {m q n : ℕ}
    (hq : q < m) (f : ℕ → R) (hf : ∀ t, ¬(0 < t ∧ t ≤ n) → f t = 0) :
    (∑ j ∈ Finset.range (n + 1), f (q + m * j)) =
      ∑ k ∈ (Finset.range n).filter (fun k => k ∈ compositionIndexSet m n q), f (n - k) := by
  classical
  let A := (Finset.range (n + 1)).filter fun j => 0 < q + m * j ∧ q + m * j ≤ n
  have hm : 0 < m := by omega
  have hfilter : (∑ j ∈ Finset.range (n + 1), f (q + m * j)) = ∑ j ∈ A, f (q + m * j) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj hja
    apply hf
    simpa only [A, Finset.mem_filter, hj, true_and] using hja
  rw [hfilter]
  apply Finset.sum_nbij' (fun j => n - (q + m * j)) (fun k => (n - k) / m)
  · intro j hj
    obtain ⟨-, hpos, hle⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    apply (mem_compositionIndexSet_iff_mod hq (by omega)).mpr
    rw [Nat.sub_sub_self hle, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]
  · intro k hk
    obtain ⟨hkn, hkT⟩ := Finset.mem_filter.mp hk
    have hkn := Finset.mem_range.mp hkn
    have hmod := (mem_compositionIndexSet_iff_mod hq hkn).mp hkT
    have hdecomp : q + m * ((n - k) / m) = n - k := by
      simpa only [hmod] using Nat.mod_add_div (n - k) m
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
    · exact Nat.lt_succ_of_le ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
    · rw [hdecomp]
      omega
  · intro j hj
    obtain ⟨-, -, hle⟩ := Finset.mem_filter.mp hj
    rw [Nat.sub_sub_self hle, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hq, zero_add]
  · intro k hk
    obtain ⟨hkn, hkT⟩ := Finset.mem_filter.mp hk
    have hkn := Finset.mem_range.mp hkn
    have hmod := (mem_compositionIndexSet_iff_mod hq hkn).mp hkT
    have hdecomp : q + m * ((n - k) / m) = n - k := by
      simpa only [hmod] using Nat.mod_add_div (n - k) m
    rw [hdecomp]
    omega
  · intro j hj
    obtain ⟨-, -, hle⟩ := Finset.mem_filter.mp hj
    rw [Nat.sub_sub_self hle]

-- The circular weight: `(n/(n - k)) C(2n - k - 1, k) = (2n/(2n - k)) C(2n - k, k)`.
private theorem circular_weight {n k : ℕ} (hk : k < n) :
    (n : ℚ) / (n - k : ℕ) * ((2 * n - k - 1).choose k : ℚ) =
      (2 * n : ℚ) / (2 * n - k : ℕ) * ((2 * n - k).choose k : ℚ) := by
  have h₁ : 2 * n - k - 1 + 1 = 2 * n - k := by omega
  have h₂ : 2 * n - k - k = 2 * (n - k) := by omega
  have hc := Nat.choose_mul_succ_eq (2 * n - k - 1) k
  rw [h₁, h₂] at hc
  have hc' : ((2 * n - k - 1).choose k : ℚ) * (2 * n - k : ℕ) =
      ((2 * n - k).choose k : ℚ) * (2 * ((n - k : ℕ) : ℚ)) := by exact_mod_cast hc
  have hd₁ : ((n - k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : n - k ≠ 0)
  have hd₂ : ((2 * n - k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : 2 * n - k ≠ 0)
  field_simp
  linear_combination (n : ℚ) * hc'

private theorem id_linear_binomial {m q n : ℕ} (hq : q < m) (hn : 0 < n) :
    compositionCountMod id m q n =
      ∑ᶠ k ∈ compositionIndexSet m n q, (2 * n - k - 1).choose k := by
  classical
  let B := (Finset.range n).filter fun k => k ∈ compositionIndexSet m n q
  rw [finsum_mem_compositionIndexSet]
  have hcount := id_count_eq_power_sum (n := n) hq
  rw [residue_sum_eq_index_sum hq _ (fun t ht => coeff_partSeries_id_pow_eq_zero hn ht)]
    at hcount
  have hterms : (∑ k ∈ B, coeff n (partSeries id ^ (n - k))) =
      ∑ k ∈ B, ((2 * n - k - 1).choose k : ℚ) := by
    apply Finset.sum_congr rfl
    intro k hk
    exact coeff_partSeries_id_pow_sub (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
  rw [hterms] at hcount
  exact_mod_cast hcount

private theorem id_circular_binomial {m q n : ℕ} (hq : q < m) (hn : 0 < n) :
    (circularCompositionCountMod id m q n : ℚ) =
      ∑ᶠ k ∈ compositionIndexSet m n q,
        ((2 * n : ℚ) / (2 * n - k : ℕ)) * ((2 * n - k).choose k : ℚ) := by
  classical
  rw [finsum_mem_compositionIndexSet, id_circular_eq_power_sum hq hn,
    residue_sum_eq_index_sum hq (fun t => (n : ℚ) / t * coeff n (partSeries id ^ t))]
  · apply Finset.sum_congr rfl
    intro k hk
    have hkn := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    rw [coeff_partSeries_id_pow_sub hkn]
    exact circular_weight hkn
  · intro t ht
    rw [coeff_partSeries_id_pow_eq_zero hn ht, mul_zero]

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
  -- Theorem 13 for odd parts at `(2m, 2q, 2n)`, with `S(2m, 2n, 2q) = T(m, n, q)`.
  have hodd := compositionCountMod_odd_eq (m := 2 * m) (q := 2 * q) (n := 2 * n)
    (by omega) (by omega)
  rw [compositionHalfIndexSet_double] at hodd
  have hlin := id_linear_binomial hq hn
  have hcirc := id_circular_binomial hq hn
  refine ⟨⟨hlin.trans hodd.1.2.symm, hlin⟩, ⟨?_, hcirc⟩⟩
  have h : (circularCompositionCountMod id m q n : ℚ) =
      circularCompositionCountMod (setMultiplicity {a | Odd a}) (2 * m) (2 * q) (2 * n) := by
    rw [hcirc, hodd.2.2]
    push_cast
    rfl
  exact_mod_cast h

end MetaMathlibExt
