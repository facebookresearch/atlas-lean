/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.CircularCompositionGeneratingFunction
public import MathlibExt.NumberTheory.NStepFibonacciSequence
public import MathlibExt.NumberTheory.NStepLucasSequence
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Parity of bounded compositions

Bowman's Theorem 12 for linear and circular compositions with parts in `{1, …, N}`.
-/

namespace MetaMathlibExt

open Finset PowerSeries

private noncomputable abbrev parts (N : ℕ) : PowerSeries ℚ :=
  partSeries (setMultiplicity (Set.Icc 1 N))

private noncomputable abbrev pointedParts (N : ℕ) : PowerSeries ℚ :=
  X * PowerSeries.derivative (R := ℚ) (parts N)

private theorem coeff_parts (N d : ℕ) :
    coeff d (parts N) = if 1 ≤ d ∧ d ≤ N then 1 else 0 := by
  rw [coeff_partSeries]
  by_cases hd : d = 0
  · simp [hd]
  · simp [hd, setMultiplicity, Set.mem_Icc]

private theorem coeff_zero_parts (N : ℕ) : (parts N).constantCoeff = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_parts]
  simp

private theorem coeff_pointedParts_succ (N n : ℕ) :
    coeff (n + 1) (pointedParts N) = if n + 1 ≤ N then (n + 1 : ℕ) else 0 := by
  rw [coeff_succ_X_mul, coeff_derivative, coeff_parts]
  have h : 1 ≤ n + 1 := by omega
  simp only [h, true_and]
  split_ifs <;> simp

private theorem mul_inverse {P : PowerSeries ℚ} (h : P.constantCoeff = 1) : P * P⁻¹ = 1 := by
  rw [mul_comm]
  apply PowerSeries.inv_mul_cancel
  simp [h]

private theorem inverse_of_product {P Q : PowerSeries ℚ} (h : P.constantCoeff = 1)
    (hPQ : P * Q = 1) : P⁻¹ = Q := by
  calc
    P⁻¹ = P⁻¹ * (P * Q) := by rw [hPQ, mul_one]
    _ = Q := by rw [← mul_assoc, mul_comm P⁻¹ P, mul_inverse h, one_mul]

private theorem coeff_parts_mul (N n : ℕ) (P : PowerSeries ℚ) :
    coeff (n + 1) (parts N * P) = ∑ i ∈ range (min (n + 1) N), coeff (n - i) P := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, coeff_zero_eq_constantCoeff_apply (parts N),
    coeff_zero_parts, zero_mul, zero_add, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  symm
  calc
    _ = ∑ i ∈ range (min (n + 1) N), coeff (i + 1) (parts N) * coeff (n - i) P := by
      apply sum_congr rfl
      intro i hi
      have hiN : i + 1 ≤ N := by have := mem_range.mp hi; omega
      simp [coeff_parts, hiN]
    _ = _ := by
      apply sum_subset (range_mono (min_le_left _ _))
      intro i hi hnot
      have hiN : ¬ i + 1 ≤ N := by
        simp only [mem_range, lt_min_iff] at hi hnot
        omega
      simp [coeff_parts, hiN]

-- Multiplying by `1 - J` gives the same coefficient recurrence for both unsigned series.
private theorem coeff_recurrence {N : ℕ} {P Q : PowerSeries ℚ} (h : (1 - parts N) * P = Q)
    (n : ℕ) : coeff (n + 1) P =
      coeff (n + 1) Q + ∑ i ∈ range (min (n + 1) N), coeff (n - i) P := by
  have hc := congrArg (coeff (n + 1)) h
  rw [sub_mul, one_mul, map_sub, coeff_parts_mul] at hc
  exact eq_add_of_sub_eq hc

private theorem coeff_unsigned_linear (N n : ℕ) :
    coeff n ((1 - parts N)⁻¹) = (nStepFibonacci N (n + 1) : ℚ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_inv, coeff_zero_parts]
    | succ n =>
      rw [coeff_recurrence (mul_inverse (by simp [coeff_zero_parts])) n,
        coeff_one, ite_eq_right (Nat.succ_ne_zero n), zero_add, nStepFibonacci_add_two,
        Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun i => (nStepFibonacci N (n + 1 - i) : ℚ))]
      calc
        _ = ∑ i ∈ range (min (n + 1) N), (nStepFibonacci N (n + 1 - i) : ℚ) := by
          apply sum_congr rfl
          intro i hi
          have hi' : i ≤ n := by have := mem_range.mp hi; omega
          rw [ih (n - i) (by omega)]
          congr 2
          omega
        _ = _ := by
          apply sum_subset (range_mono (min_le_right _ _))
          intro i hi hnot
          have he : n + 1 - i = 0 := by
            simp only [mem_range, lt_min_iff] at hi hnot
            omega
          simp [he]

private theorem sum_reflect_from {α : Type*} [AddCommMonoid α] (f : ℕ → α) {m n : ℕ}
    (hm : m ≤ n + 1) :
    (∑ i ∈ range m, f (n - i)) = ∑ i ∈ range m, f (n + 1 - m + i) := by
  rw [← sum_range_reflect (fun i => f (n + 1 - m + i)) m]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  congr 1
  omega

private noncomputable abbrev unsignedCircular (N : ℕ) : PowerSeries ℚ :=
  pointedParts N * (1 - parts N)⁻¹

private theorem unsignedCircular_recurrence (N n : ℕ) :
    coeff (n + 1) (unsignedCircular N) = (if n + 1 ≤ N then (n + 1 : ℕ) else 0)
      + ∑ i ∈ range (min (n + 1) N),
        coeff (n + 1 - min (n + 1) N + i) (unsignedCircular N) := by
  have h : (1 - parts N) * unsignedCircular N = pointedParts N := by
    rw [mul_left_comm, mul_inverse (by simp [coeff_zero_parts]), mul_one]
  rw [coeff_recurrence h, coeff_pointedParts_succ,
    sum_reflect_from (fun i => coeff i (unsignedCircular N)) (min_le_left _ _)]

private theorem coeff_unsignedCircular_small {N n : ℕ} (hn : n + 1 ≤ N) :
    coeff (n + 1) (unsignedCircular N) = (2 : ℚ) ^ (n + 1) - 1 := by
  induction n with
  | zero =>
    rw [unsignedCircular_recurrence, min_eq_left hn, ite_eq_left hn]
    norm_num [coeff_zero_eq_constantCoeff_apply]
  | succ n ih =>
    have hprev : n + 1 ≤ N := by omega
    have h₁ := unsignedCircular_recurrence N n
    have h₂ := unsignedCircular_recurrence N (n + 1)
    rw [min_eq_left hprev, Nat.sub_self, ite_eq_left hprev] at h₁
    rw [min_eq_left hn, Nat.sub_self, ite_eq_left hn] at h₂
    simp only [zero_add, Nat.cast_add, Nat.cast_one] at h₁ h₂
    rw [sum_range_succ] at h₂
    have hsmall := ih hprev
    rw [pow_succ (2 : ℚ) (n + 1)]
    linear_combination h₂ - h₁ + 2 * hsmall

private theorem list_sum_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

-- Compare the entire append-built Lucas prefix to the coefficient prefix.
private theorem lucas_prefix (N n : ℕ) :
    (nStepLucasList N n).map (Nat.cast : ℕ → ℚ) =
      (List.range n).map (fun i => coeff (i + 1) (unsignedCircular N)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [nStepLucasList, List.map_append, List.range_succ, List.map_append, ih]
    simp only [List.map_singleton]
    congr 2
    by_cases hn : n + 1 ≤ N
    · have hp : 1 ≤ (2 : ℕ) ^ (n + 1) := Nat.one_le_pow' (n + 1) 1
      rw [ite_eq_left hn, Nat.cast_sub hp, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one, coeff_unsignedCircular_small hn]
    · have hN : N ≤ n := by omega
      have hf : (nStepLucasList N n).length = n := by
        simpa using congrArg List.length ih
      have hr : n - N + N = n := Nat.sub_add_cancel hN
      rw [ite_eq_right hn, hf, ← List.sum_eq_foldl, Nat.cast_list_sum, List.map_drop, ih]
      have hdrop : ((List.range n).map (fun i => coeff (i + 1) (unsignedCircular N))).drop (n - N)
          = (List.range N).map (fun i => coeff (n - N + i + 1) (unsignedCircular N)) := by
        have hrange : List.range n = List.range (n - N) ++
            (List.range N).map (fun i => n - N + i) :=
          (congrArg List.range hr).symm.trans List.range_add
        rw [hrange, List.map_append]
        have hlen : ((List.range (n - N)).map
            (fun i => coeff (i + 1) (unsignedCircular N))).length = n - N := by simp
        conv_lhs => arg 1; rw [← hlen]
        rw [List.drop_left, List.map_map]
        rfl
      rw [hdrop, list_sum_range, unsignedCircular_recurrence, ite_eq_right hn, Nat.cast_zero,
        zero_add, min_eq_right (by omega : N ≤ n + 1)]
      apply sum_congr rfl
      intro i _
      exact congrArg (fun j => coeff j (unsignedCircular N)) (by omega)

private theorem coeff_unsigned_circular {N n : ℕ} (hN : 0 < N) (hn : 0 < n) :
    coeff n (unsignedCircular N) = (nStepLucas N n : ℚ) := by
  cases N with
  | zero => omega
  | succ N =>
    have h := congrArg List.getLast? (lucas_prefix (N + 1) n)
    rw [List.getLast?_map, List.getLast?_map, List.getLast?_range,
      ite_eq_right (by omega : n ≠ 0)] at h
    have h' := congrArg (fun o : Option ℚ => o.getD 0) h.symm
    have hs : n - 1 + 1 = n := by omega
    cases hl : (nStepLucasList (N + 1) n).getLast? <;>
      simpa [hl, nStepLucas, hs] using h'

-- The coefficients of this geometric series record the multiples of its period.
private noncomputable def multiples (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun i => if i % k = 0 then 1 else 0

private theorem one_sub_X_pow_mul_multiples {k : ℕ} (hk : 0 < k) :
    (1 - (X : PowerSeries ℚ) ^ k) * multiples k = 1 := by
  ext i
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', multiples, coeff_mk, coeff_one]
  by_cases hi : k ≤ i
  · rw [ite_eq_left hi, coeff_mk, ← Nat.mod_eq_sub_mod hi, sub_self,
      ite_eq_right (by omega : i ≠ 0)]
  · rw [ite_eq_right hi, sub_zero, Nat.mod_eq_of_lt (by omega : i < k)]

private theorem coeff_one_add_parts (N i : ℕ) :
    coeff i (1 + parts N) = if i ≤ N then 1 else 0 := by
  rw [map_add, coeff_one, coeff_parts]
  cases i with
  | zero => simp
  | succ i =>
    have hi : 1 ≤ i + 1 := by omega
    simp [hi]

private theorem prefix_product (N : ℕ) :
    (1 - X) * (1 + parts N) = 1 - X ^ (N + 1) := by
  ext i
  rw [sub_mul, one_mul, map_sub, map_sub, coeff_one_add_parts]
  cases i with
  | zero => simp [coeff_zero_X_mul, coeff_X_pow]
  | succ i =>
    rw [coeff_succ_X_mul, coeff_one_add_parts, coeff_one, coeff_X_pow,
      ite_eq_right (Nat.succ_ne_zero i)]
    split_ifs <;> norm_num <;> exfalso <;> omega

private theorem one_mod_succ_iff {k n : ℕ} (hk : 1 < k) :
    (n + 1) % k = 1 ↔ n % k = 0 := by
  rw [← Nat.mod_add_mod]
  have hl := Nat.mod_lt n (by omega : 0 < k)
  by_cases he : n % k + 1 = k
  · rw [he, Nat.mod_self]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : n % k + 1 < k)]
    omega

private theorem coeff_signed_linear {N n : ℕ} (hN : 0 < N) (hn : 0 < n) :
    coeff n ((1 + parts N)⁻¹) = if n % (N + 1) = 0 then 1 else
      if n % (N + 1) = 1 then -1 else 0 := by
  have h : (1 + parts N) * ((1 - X) * multiples (N + 1)) = 1 := by
    rw [← mul_assoc, mul_comm (1 + parts N), prefix_product,
      one_sub_X_pow_mul_multiples (Nat.succ_pos N)]
  rw [inverse_of_product (by simp [coeff_zero_parts]) h]
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  change coeff (i + 1) ((1 - X) * multiples (N + 1)) = _
  rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul]
  simp only [multiples, coeff_mk, one_mod_succ_iff (by omega : 1 < N + 1)]
  have hsep : ¬ ((i + 1) % (N + 1) = 0 ∧ i % (N + 1) = 0) := by
    intro ⟨h₀, h₁⟩
    have := (one_mod_succ_iff (by omega : 1 < N + 1)).mpr h₁
    omega
  split_ifs with h₀ h₁ h₁
  · exact (hsep ⟨h₀, h₁⟩).elim
  · norm_num
  · norm_num
  · norm_num

-- Differentiate the finite geometric identity before multiplying by the periodic series.
private theorem pointed_prefix_product (N : ℕ) :
    (1 - X) * pointedParts N = X * (1 + parts N)
      - C (↑(N + 1) : ℚ) * X ^ (N + 1) := by
  have h := congrArg (PowerSeries.derivative (R := ℚ)) (prefix_product N)
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_sub, derivative_one, derivative_X,
    derivative_X_pow_succ, zero_add, zero_sub] at h
  calc
    _ = X * ((1 - X) * PowerSeries.derivative (parts N) + (1 + parts N) * (-1)) +
        X * (1 + parts N) := by ring
    _ = _ := by
      rw [h, pow_succ, Nat.cast_add, map_add, Nat.cast_one]
      ring

private theorem coeff_signed_circular {N n : ℕ} (hn : 0 < n) :
    coeff n (pointedParts N * (1 + parts N)⁻¹) =
      if n % (N + 1) = 0 then -(N : ℚ) else 1 := by
  have hm := one_sub_X_pow_mul_multiples (k := N + 1) (Nat.succ_pos N)
  have hp : (1 + parts N) * ((1 - X) * multiples (N + 1)) = 1 := by
    rw [← mul_assoc, mul_comm (1 + parts N), prefix_product, hm]
  have h₁ : (1 + parts N) * multiples (N + 1) = multiples 1 := by
    have hleft : (1 - X) * ((1 + parts N) * multiples (N + 1)) = 1 := by
      rw [← mul_assoc, prefix_product, hm]
    have hright : (1 - X) * multiples 1 = 1 := by
      simpa using one_sub_X_pow_mul_multiples (k := 1) Nat.one_pos
    have hc : (1 - (X : PowerSeries ℚ)).constantCoeff = 1 := by simp
    exact (inverse_of_product hc hleft).symm.trans (inverse_of_product hc hright)
  rw [inverse_of_product (by simp [coeff_zero_parts]) hp, ← mul_assoc,
    mul_comm (pointedParts N) (1 - X), pointed_prefix_product, sub_mul, map_sub, mul_assoc X, h₁,
    mul_assoc (C _), coeff_C_mul, coeff_X_pow_mul']
  have hX : coeff n (X * multiples 1) = 1 := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp [coeff_succ_X_mul, multiples, Nat.mod_one]
  rw [hX]
  by_cases hnk : N + 1 ≤ n
  · rw [ite_eq_left hnk, multiples, coeff_mk, ← Nat.mod_eq_sub_mod hnk]
    split_ifs <;> push_cast <;> ring
  · rw [ite_eq_right hnk, Nat.mod_eq_of_lt (by omega : n < N + 1), ite_eq_right hn.ne']
    ring

/-- Theorem 12: for `N ≥ 2` and `n ≥ 1`, with `[N] = {1, …, N}`,
`b([N], 2, 0; n) = F^{(N)}_{n+1}/2 + ε`, `b([N], 2, 1; n) = F^{(N)}_{n+1}/2 - ε` where
`ε = 1/2, -1/2, 0` according as `n ≡ 0, n ≡ 1`, or neither modulo `N + 1`, and
`c([N], 2, 0; n) = L^{(N)}_n/2 + δ`, `c([N], 2, 1; n) = L^{(N)}_n/2 - δ` where `δ = N/2` if
`n ≡ 0 (mod N + 1)` and `δ = -1/2` otherwise. For `n ≥ 1` the paper's `N`-step Lucas number
`L^{(N)}_n` (Noe and Post: `L_0 = N`, `L_{<0} = -1`, sum of the `N` preceding terms) is
`nStepLucas N n` (`2ⁿ - 1` for `1 ≤ n ≤ N`, sum of the `N` preceding terms afterwards).

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Theorem 12 (`jis-2024-24.3.6-thm-12`). -/
public theorem compositionCountMod_Icc_two {N n : ℕ} (hN : 2 ≤ N) (hn : 0 < n) :
    (compositionCountMod (setMultiplicity (Set.Icc 1 N)) 2 0 n : ℚ)
        = (nStepFibonacci N (n + 1) : ℚ) / 2
          + (if n % (N + 1) = 0 then 1 / 2 else if n % (N + 1) = 1 then -1 / 2 else 0) ∧
      (compositionCountMod (setMultiplicity (Set.Icc 1 N)) 2 1 n : ℚ)
        = (nStepFibonacci N (n + 1) : ℚ) / 2
          + (if n % (N + 1) = 0 then -1 / 2 else if n % (N + 1) = 1 then 1 / 2 else 0) ∧
      (circularCompositionCountMod (setMultiplicity (Set.Icc 1 N)) 2 0 n : ℚ)
        = (nStepLucas N n : ℚ) / 2 + (if n % (N + 1) = 0 then (N : ℚ) / 2 else -1 / 2) ∧
      (circularCompositionCountMod (setMultiplicity (Set.Icc 1 N)) 2 1 n : ℚ)
        = (nStepLucas N n : ℚ) / 2 + (if n % (N + 1) = 0 then -(N : ℚ) / 2 else 1 / 2) := by
  have hpos : 0 < N := by omega
  obtain ⟨hb₀, hc₀⟩ :=
    compositionCountMod_two_generatingFunctions (Set.Icc 1 N) (q := 0) (by decide)
  obtain ⟨hb₁, hc₁⟩ :=
    compositionCountMod_two_generatingFunctions (Set.Icc 1 N) (q := 1) (by decide)
  have b₀ := congrArg (coeff n) hb₀
  have b₁ := congrArg (coeff n) hb₁
  have c₀ := congrArg (coeff n) hc₀
  have c₁ := congrArg (coeff n) hc₁
  simp only [coeff_mk, map_add, coeff_smul, smul_eq_mul, pow_zero, pow_one, zero_add,
    one_mul, neg_one_mul, map_neg, Nat.reduceAdd, neg_one_sq] at b₀ b₁ c₀ c₁
  change _ = _ * coeff n ((1 - parts N)⁻¹) + _ * coeff n ((1 + parts N)⁻¹) at b₀
  change _ = _ * coeff n ((1 - parts N)⁻¹) + _ * -coeff n ((1 + parts N)⁻¹) at b₁
  rw [coeff_unsigned_linear, coeff_signed_linear hpos hn] at b₀ b₁
  simp only [neg_mul, map_neg] at c₀
  change _ = _ * coeff n (unsignedCircular N) +
    _ * -coeff n (pointedParts N * (1 + parts N)⁻¹) at c₀
  change _ = _ * coeff n (unsignedCircular N) +
    _ * coeff n (pointedParts N * (1 + parts N)⁻¹) at c₁
  rw [coeff_unsigned_circular hpos hn, coeff_signed_circular hn] at c₀ c₁
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [b₀]
    split_ifs <;> ring
  · rw [b₁]
    split_ifs <;> ring
  · rw [c₀]
    split_ifs <;> ring
  · rw [c₁]
    split_ifs <;> ring

end MetaMathlibExt
