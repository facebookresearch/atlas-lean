/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LexMinimalExtensionMonoid
import MathlibExt.NumberTheory.BinomidPartialSum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A preperiod bound for lex-minimal extensions

For a lex-minimal extension of a prefix of length `m`, let `k` be a length in `[1, m]` of
maximal prefix average. At or beyond `k * (m * (m + 1) / 2)`, increasing the length of a prefix
by `k` adds the sum of the first `k` entries. First differences then have period `k`.

## References

* Jonathan Caalim and Yu-ichi Tanaka, *Generalized Binomial Coefficients and the Monoid of
  Lexicographically Minimal Extensions*, INTEGERS **26** (2026), Article A113, pp. 1–14,
  Theorem 2 (pp. 7–9). We use the exact knapsack representation of Proposition 2 (pp. 4–5)
  and perform a single exchange of equal weight before removing one maximizing item.
  <https://math.colgate.edu/~integers/aa113/aa113.pdf>
-/

namespace MetaMathlibExt

open Finset

-- Isolate the changed coordinate without subtracting a truncated weighted sum.
private theorem sum_update_mul_add_eq {s : Finset ℕ} {i : ℕ} (hi : i ∈ s)
    (c f : ℕ → ℕ) (a : ℕ) :
    (∑ j ∈ s, Function.update c i a j * f j) + c i * f i =
      (∑ j ∈ s, c j * f j) + a * f i := by
  have h : ∑ j ∈ s.erase i, Function.update c i a j * f j = ∑ j ∈ s.erase i, c j * f j := by
    apply sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (ne_of_mem_erase hj)]
  have hnew := sum_erase_add s (fun j => Function.update c i a j * f j) hi
  have hold := sum_erase_add s (fun j => c j * f j) hi
  rw [Function.update_self, h] at hnew
  omega

/-- **Late prefix sums grow by one maximizing block.** If `η` is a lex-minimal extension of its
first `m` entries and `k` maximizes the prefix average among the lengths from `1` to `m`, then
for any `n ≥ k * (m * (m + 1) / 2)` the sum through length `n + k` equals the sum through length
`n` plus the sum through length `k`. -/
public theorem IsLexMinimalExtensionOf.prefixSum_add_eq_of_preperiod_bound
    {η : ℕ → ℕ} {m : ℕ} (hη : IsLexMinimalExtensionOf η m) {k : ℕ}
    (hk : k ∈ maxAverageIndices η m) {n : ℕ} (hn : k * (m * (m + 1) / 2) ≤ n) :
    (∑ l ∈ range (n + k), η l) = (∑ l ∈ range n, η l) + ∑ l ∈ range k, η l := by
  obtain ⟨hkmem, hbest⟩ := mem_maxAverageIndices_iff.mp hk
  obtain ⟨hkpos, hkm⟩ := mem_Icc.mp hkmem
  have hm := hkpos.trans hkm
  obtain rfl | hnpos := Nat.eq_zero_or_pos n
  · simp
  let s := Icc 1 m
  let S (j : ℕ) := ∑ l ∈ range j, η l
  let W (c f : ℕ → ℕ) := ∑ i ∈ s, c i * f i
  change S (n + k) = S n + S k
  apply le_antisymm
  · obtain ⟨c, hw, hv, _⟩ := hη.exists_knapsack hm (show 1 ≤ n + k by omega)
    have htriangle : ∑ i ∈ s, i = m * (m + 1) / 2 := by
      dsimp [s]
      rw [← Ico_add_one_right_eq_Icc]
      have h := sum_range_add_sum_Ico (fun i : ℕ => i) (show 1 ≤ m + 1 by omega)
      simp only [sum_range_one, zero_add, sum_range_id, Nat.add_sub_cancel] at h
      simpa only [Nat.mul_comm] using h
    -- If no item occurs at least k times, the total weight cannot exceed the bound.
    have hlarge : ∃ i ∈ s, k ≤ c i := by
      by_contra! h
      have hle : ∑ i ∈ s, c i * i ≤ ∑ i ∈ s, k * i :=
        sum_le_sum fun i hi => Nat.mul_le_mul_right i (h i hi).le
      rw [← mul_sum, htriangle] at hle
      change W c id ≤ _ at hle
      change W c id = n + k at hw
      omega
    obtain ⟨i, hi, hci⟩ := hlarge
    have hipos := (mem_Icc.mp hi).1
    -- Exchange k items of weight i for i items of weight k, but keep one out.
    let d := Function.update c i (c i - k)
    let e := Function.update d k (d k + (i - 1))
    have hremove (f : ℕ → ℕ) : W d f + k * f i = W c f := by
      have h := sum_update_mul_add_eq hi c f (c i - k)
      have hc : (c i - k) * f i + k * f i = c i * f i := by
        rw [← add_mul, Nat.sub_add_cancel hci]
      change W d f + c i * f i = W c f + (c i - k) * f i at h
      omega
    have hadd (f : ℕ → ℕ) : W e f = W d f + (i - 1) * f k := by
      have h := sum_update_mul_add_eq hkmem d f (d k + (i - 1))
      change W e f + d k * f k = W d f + (d k + (i - 1)) * f k at h
      rw [add_mul] at h
      omega
    have hmul (x : ℕ) : (i - 1) * x + x = i * x := by
      simpa only [add_mul, one_mul] using
        congrArg (· * x) (Nat.sub_add_cancel hipos)
    have hweight : W e id = n := by
      have hr := hremove id
      have ha := hadd id
      change W c id = n + k at hw
      simp only [id_eq, Nat.mul_comm k i] at hr ha
      have h := hmul k
      omega
    have hvalue : W c S ≤ W e S + S k := by
      have hr := hremove S
      have ha := hadd S
      have h := hmul (S k)
      have hle : k * S i ≤ i * S k := by
        simpa only [Nat.mul_comm] using hbest i hi
      omega
    obtain ⟨u, _, hu, hopt⟩ := hη.exists_knapsack hm hnpos
    calc
      S (n + k) = W c S := hv
      _ ≤ W e S + S k := hvalue
      _ ≤ S n + S k := by
        have ho : W e S ≤ W u S := hopt e hweight.le
        change S n = W u S at hu
        exact Nat.add_le_add_right (ho.trans_eq hu.symm) _
  · have h := (isBinomidIndex_iff_partialSum η).1.mp hη.isBinomidIndex k (n + k) hkpos
      (Nat.lt_add_of_pos_left hnpos)
    simpa only [Nat.add_sub_cancel] using h

/-- **A preperiod bound for lex-minimal extensions.** Let $m \ge 0$, let
$\eta = (e_1, e_2, \dots)$ be the lex-minimal extension of its first $m$ entries, with averages
$A_i = (e_1 + \dots + e_i)/i$, and let $1 \le k \le m$ with
$A_k = \max \{A_i \mid 1 \le i \le m\}$. Then $\eta$ is periodic after position
$N = k m (m + 1)/2$: there is $p \ge 1$ with $e_{i+p} = e_i$ for all $i > N$.

Source: Caalim and Tanaka, *Generalized Binomial Coefficients and the Monoid
of Lexicographically Minimal Extensions*, INTEGERS 26 (2026), Article A113,
Theorem 2 (`integers-2026-A113-thm-2`). -/
public theorem IsLexMinimalExtensionOf.exists_period_from_preperiod_bound
    {η : ℕ → ℕ} {m : ℕ} (hη : IsLexMinimalExtensionOf η m) {k : ℕ}
    (hk : k ∈ maxAverageIndices η m) :
    ∃ p, 0 < p ∧ ∀ j, k * (m * (m + 1) / 2) ≤ j → η (j + p) = η j := by
  have hkpos := (Finset.mem_Icc.mp (mem_maxAverageIndices_iff.mp hk).1).1
  refine ⟨k, hkpos, fun j hj => ?_⟩
  have h := hη.prefixSum_add_eq_of_preperiod_bound hk hj
  have hnext := hη.prefixSum_add_eq_of_preperiod_bound hk (n := j + 1) (by omega)
  rw [Nat.add_right_comm j 1 k, Finset.sum_range_succ _ (j + k),
    Finset.sum_range_succ _ j] at hnext
  omega

end MetaMathlibExt
