/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The Meta notice covers only adaptation and integration changes.
Original upstream code retains its original notice and license above.
-/

module

public import MathlibExt.NumberTheory.OeisA179537Defs
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.LinearCombination

/-!
# Weighted sum divisibility for OEIS A179537

This module proves `MathlibExt.NumberTheory.OeisA179537Wanted.weightedSumDivisibility_holds`.
The column identities and summation by parts follow the [reference proof](
https://github.com/lefttosolve2/open-math-agents/blob/f97ead2fcafe1e6643ad7760676cbe567e7fb1a4/proofs/OeisA179537.conjecture3.lean).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.OeisA179537Wanted

section Helpers

open Finset

private def binom (n m : ℕ) : ℤ := n.choose m

private lemma binom_right (n m : ℕ) :
    ((m : ℤ) + 1) * binom n (m + 1) = (n - (m : ℤ)) * binom n m := by
  by_cases hm : m ≤ n
  · have h := congrArg (fun k : ℕ => (k : ℤ)) (Nat.choose_succ_right_eq n m)
    push_cast [hm] at h
    dsimp [binom]
    linear_combination h
  · unfold binom
    rw [Nat.choose_eq_zero_of_lt (by omega : n < m),
      Nat.choose_eq_zero_of_lt (by omega : n < m + 1)]
    simp

private lemma binom_top (n m : ℕ) :
    ((n : ℤ) + 1 - m) * binom (n + 1) m = ((n : ℤ) + 1) * binom n m := by
  by_cases hm : m ≤ n + 1
  · have h := congrArg (fun k : ℕ => (k : ℤ)) (Nat.choose_mul_succ_eq n m)
    push_cast [hm] at h
    dsimp [binom]
    linear_combination -h
  · unfold binom
    rw [Nat.choose_eq_zero_of_lt (by omega : n < m),
      Nat.choose_eq_zero_of_lt (by omega : n + 1 < m)]
    simp

private def plainColumn (n m : ℕ) : ℤ :=
  ∑ k ∈ range n, (-1 : ℤ) ^ k * binom k m ^ 2

private def weightedColumn (n m : ℕ) : ℤ :=
  ∑ k ∈ range n, (-1 : ℤ) ^ k * binom k m ^ 2 * (2 * (k : ℤ) - m + 1)

-- The two-column combinations telescope in the upper summation limit.
private lemma column_certificates (n m : ℕ) :
    let d : ℤ := (m : ℤ) + 1
    let s : ℤ := (m : ℤ) + 2
    let edge := -(-1 : ℤ) ^ n * (((n : ℤ) - m) * binom n m) ^ 2
    d ^ 2 * s * (d * plainColumn n m + 4 * s * plainColumn n (m + 2)) =
        edge * (d * (5 * (m : ℤ) + 8) + n * (2 * (n : ℤ) - 6 * m - 8)) ∧
    d * s ^ 2 * (s * weightedColumn n m + 4 * d * weightedColumn n (m + 2)) =
        edge * (4 * (n : ℤ) ^ 3 - (14 * (m : ℤ) + 20) * n ^ 2 +
          (16 * (m : ℤ) ^ 2 + 44 * m + 28) * n -
          (5 * (m : ℤ) ^ 3 + 18 * (m : ℤ) ^ 2 + 18 * m + 4)) := by
  dsimp only
  induction n with
  | zero =>
    cases m <;> simp [binom, plainColumn, weightedColumn]
  | succ n ih =>
    have hright := binom_right n (m + 1)
    push_cast at hright
    have htwo :
        ((m : ℤ) + 1) * ((m : ℤ) + 2) * binom n (m + 2) =
          ((n : ℤ) - m) * ((n : ℤ) - m - 1) * binom n m := by
      linear_combination ((m : ℤ) + 1) * hright +
        ((n : ℤ) - m - 1) * binom_right n m
    have hsq := congrArg (fun z : ℤ => z ^ 2) htwo
    have plainSucc (r : ℕ) :
        plainColumn (n + 1) r = plainColumn n r + (-1 : ℤ) ^ n * binom n r ^ 2 :=
      sum_range_succ _ _
    have weightedSucc (r : ℕ) :
        weightedColumn (n + 1) r =
          weightedColumn n r + (-1 : ℤ) ^ n * binom n r ^ 2 * (2 * (n : ℤ) - r + 1) :=
      sum_range_succ _ _
    obtain ⟨hp, hw⟩ := ih
    simp only [plainSucc, weightedSucc, Nat.cast_succ, pow_succ (a := (-1 : ℤ))]
    rw [binom_top]
    constructor
    · linear_combination hp + 4 * (-1 : ℤ) ^ n * hsq
    · linear_combination hw + 4 * (-1 : ℤ) ^ n * (2 * (n : ℤ) - m - 1) * hsq

private lemma boundary_binom {n : ℕ} (hn : 0 < n) (m : ℕ) :
    (((n : ℤ) - m) * binom n m = n * binom (n - 1) m) ∧
    ((n : ℤ) * binom (n - 1) m = ((m : ℤ) + 1) * binom n (m + 1)) ∧
    (((n : ℤ) + 1) * binom n (m + 1) = ((m : ℤ) + 2) * binom (n + 1) (m + 2)) := by
  have h := binom_top (n - 1) m
  rw [show n - 1 + 1 = n by omega, show ((n - 1 : ℕ) : ℤ) + 1 = n by omega] at h
  refine ⟨h, h.symm.trans (binom_right n m).symm, ?_⟩
  unfold binom
  have hnext := congrArg (fun z : ℕ => (z : ℤ)) (Nat.add_one_mul_choose_eq n (m + 1))
  push_cast at hnext
  linear_combination hnext

private lemma plain_pair_dvd {n : ℕ} (hn : 0 < n) (m : ℕ) :
    (n : ℤ) ∣ ((m : ℤ) + 1) * plainColumn n m + 4 * ((m : ℤ) + 2) * plainColumn n (m + 2) := by
  let d : ℤ := (m : ℤ) + 1
  let s : ℤ := (m : ℤ) + 2
  let D := binom (n - 1) m
  let T := binom n (m + 1)
  let L := binom (n + 1) (m + 2)
  let e := -(-1 : ℤ) ^ n
  let h : ℤ := 5 * (m : ℤ) + 8
  let g : ℤ := 2 * (n : ℤ) - 6 * m - 8
  let x := d * plainColumn n m + 4 * s * plainColumn n (m + 2)
  change (n : ℤ) ∣ x
  obtain ⟨hedge, hT, hL⟩ := boundary_binom hn m
  change (n : ℤ) * D = d * T at hT
  change ((n : ℤ) + 1) * T = s * L at hL
  have cert := (column_certificates n m).1
  rw [hedge] at cert
  change d ^ 2 * s * x = e * ((n : ℤ) * D) ^ 2 * (d * h + n * g) at cert
  have scaled : d ^ 2 * s * (((n : ℤ) + 1) * x) =
      d ^ 2 * s * ((n : ℤ) * (e * L * (D * h + T * g))) := calc
    _ = (n : ℤ) * e * ((n + 1 : ℤ) * (n * D) * (d * D * h + (n * D) * g)) := by
      linear_combination ((n : ℤ) + 1) * cert
    _ = _ := by
      rw [hT]
      linear_combination (n : ℤ) * e * d ^ 2 * (D * h + T * g) * hL
  have eq := mul_left_cancel₀ (show d ^ 2 * s ≠ 0 by dsimp [d, s]; positivity) scaled
  exact ⟨e * L * (D * h + T * g) - x, by linear_combination eq⟩

private lemma weighted_pair_dvd {n : ℕ} (hn : 0 < n) (j : ℕ) :
    (n : ℤ) ∣ ((j : ℤ) + 1) * weightedColumn n (2 * j) +
      2 * (2 * (j : ℤ) + 1) * weightedColumn n (2 * j + 2) := by
  let m := 2 * j
  let d : ℤ := 2 * (j : ℤ) + 1
  let s : ℤ := 2 * (j : ℤ) + 2
  let D := binom (n - 1) m
  let L := binom (n + 1) (m + 2)
  let e := -(-1 : ℤ) ^ n
  let h : ℤ := -(10 * (j : ℤ) ^ 2 + 8 * j + 1)
  let g : ℤ := 2 * (n : ℤ) ^ 2 - (14 * (j : ℤ) + 10) * n +
    32 * (j : ℤ) ^ 2 + 44 * j + 14
  let x := ((j : ℤ) + 1) * weightedColumn n m + 2 * d * weightedColumn n (m + 2)
  change (n : ℤ) ∣ x
  obtain ⟨hedge, hT, hL⟩ := boundary_binom hn m
  have edge : ((n : ℤ) + 1) * ((n : ℤ) * D) = d * s * L := by
    dsimp [D, L, d, s]
    norm_num [m, Nat.cast_mul] at hT hL ⊢
    linear_combination ((n : ℤ) + 1) * hT + d * hL
  have raw := (column_certificates n m).2
  rw [hedge] at raw
  have cert : d * s ^ 2 * x = e * ((n : ℤ) * D) ^ 2 * (s * h + n * g) := by
    dsimp [d, s, x, D, h, g, e]
    norm_num [m, Nat.cast_mul] at raw ⊢
    apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
    linear_combination raw
  let q := e * (((n : ℤ) + 1) * D * L * h + d * L ^ 2 * g)
  have scaled : d * s ^ 2 * (((n : ℤ) + 1) ^ 2 * x) = d * s ^ 2 * ((n : ℤ) * q) := calc
    _ = e * (((n : ℤ) + 1) * ((n : ℤ) * D)) ^ 2 * (s * h + n * g) := by
      linear_combination ((n : ℤ) + 1) ^ 2 * cert
    _ = _ := by
      rw [edge]
      dsimp [q]
      linear_combination -e * d * s ^ 2 * L * h * edge
  have eq := mul_left_cancel₀ (show d * s ^ 2 ≠ 0 by dsimp [d, s]; positivity) scaled
  exact ⟨q - ((n : ℤ) + 2) * x, by linear_combination eq⟩

private lemma weighted_column_dvd {n : ℕ} (hn : 0 < n) (j : ℕ) :
    (n : ℤ) ∣ (Nat.centralBinom j : ℤ) * weightedColumn n (2 * j) := by
  induction j with
  | zero =>
    have h0 (k : ℕ) : weightedColumn k 0 = -(-1 : ℤ) ^ k * k := by
      induction k with
      | zero => simp [weightedColumn]
      | succ k ih =>
        simp only [weightedColumn, sum_range_succ, Nat.cast_zero, sub_zero, binom,
          Nat.choose_zero_right, Nat.cast_one, one_pow, mul_one] at ih ⊢
        rw [ih, pow_succ]
        push_cast
        ring
    exact ⟨-((-1 : ℤ) ^ n), by
      simpa [Nat.centralBinom, h0] using mul_comm (-((-1 : ℤ) ^ n)) (n : ℤ)⟩
  | succ j ih =>
    obtain ⟨c, hc⟩ := Nat.succ_dvd_centralBinom j
    have hc' : (Nat.centralBinom j : ℤ) = ((j : ℤ) + 1) * c := by exact_mod_cast hc
    have step := congrArg (fun z : ℕ => (z : ℤ)) (Nat.succ_mul_centralBinom_succ j)
    push_cast at step
    have hnxt : (Nat.centralBinom (j + 1) : ℤ) = 2 * (2 * (j : ℤ) + 1) * c := by
      apply mul_left_cancel₀ (show (j : ℤ) + 1 ≠ 0 by positivity)
      linear_combination step + 2 * (2 * (j : ℤ) + 1) * hc'
    have hpair := dvd_mul_of_dvd_right (weighted_pair_dvd hn j) (c : ℤ)
    have he :
        (c : ℤ) * (((j : ℤ) + 1) * weightedColumn n (2 * j) +
          2 * (2 * (j : ℤ) + 1) * weightedColumn n (2 * j + 2)) =
        (Nat.centralBinom j : ℤ) * weightedColumn n (2 * j) +
          (Nat.centralBinom (j + 1) : ℤ) * weightedColumn n (2 * (j + 1)) := by
      rw [hc', hnxt, show 2 * (j + 1) = 2 * j + 2 by omega]
      ring
    rw [he] at hpair
    simpa only [add_sub_cancel_left] using dvd_sub hpair ih

private def pascalEntry (j k : ℕ) : ℤ := binom (j + k) j

private def squareRowSum (j : ℕ) : ℤ :=
  ∑ k ∈ range (j + 1), pascalEntry j k ^ 2

private lemma pascal_entry_step (j k : ℕ) :
    pascalEntry (j + 1) (k + 1) = pascalEntry j (k + 1) + pascalEntry (j + 1) k := by
  unfold pascalEntry binom
  rw [show j + 1 + (k + 1) = (j + k + 1) + 1 by omega, Nat.choose_succ_succ]
  push_cast
  rw [show j + (k + 1) = j + k + 1 by omega, show j + 1 + k = j + k + 1 by omega]

-- The row sums supply the coefficients for summation by parts over the even columns.
private lemma row_sum_step (j : ℕ) :
    (42 * ((j : ℤ) + 1) + 16) * (Nat.centralBinom (j + 1) : ℤ) ^ 2 +
      8 * ((j : ℤ) + 1) * squareRowSum j =
    16 * (2 * ((j : ℤ) + 1) + 1) * squareRowSum (j + 1) := by
  have prefixSum (k : ℕ) :
      2 * (2 * (j : ℤ) + 3) * (∑ i ∈ range k, pascalEntry (j + 1) i ^ 2) -
        ((j : ℤ) + 1) * (∑ i ∈ range k, pascalEntry j i ^ 2) =
      (2 * (k : ℤ) + 3 * ((j : ℤ) + 1)) *
        (pascalEntry (j + 1) k - pascalEntry j k) ^ 2 := by
    induction k with
    | zero => simp [pascalEntry, binom]
    | succ k ih =>
      have h := congrArg (fun z : ℕ => (z : ℤ)) (Nat.add_one_mul_choose_eq (j + k) j)
      have ratio : ((j : ℤ) + k + 1) * pascalEntry j k =
          ((j : ℤ) + 1) * pascalEntry (j + 1) k := by
        unfold pascalEntry binom
        rw [show j + 1 + k = j + k + 1 by omega]
        push_cast at h
        linear_combination h
      rw [sum_range_succ, sum_range_succ, pascal_entry_step]
      push_cast
      linear_combination ih +
        (2 * pascalEntry j k - 4 * pascalEntry (j + 1) k) * ratio
  have hmid : pascalEntry (j + 1) (j + 1) = 2 * pascalEntry j (j + 1) := by
    have hsym : pascalEntry (j + 1) j = pascalEntry j (j + 1) := by
      unfold pascalEntry binom
      rw [Nat.choose_symm_add, Nat.add_comm]
    rw [pascal_entry_step, hsym]
    ring
  have hc : (Nat.centralBinom (j + 1) : ℤ) = pascalEntry (j + 1) (j + 1) := by
    unfold Nat.centralBinom pascalEntry binom
    rw [two_mul]
  have h := prefixSum (j + 1)
  rw [hmid] at h
  rw [show squareRowSum (j + 1) =
    (∑ i ∈ range (j + 1), pascalEntry (j + 1) i ^ 2) + pascalEntry (j + 1) (j + 1) ^ 2
    from sum_range_succ _ _, hc, hmid]
  unfold squareRowSum
  push_cast at h
  linear_combination -8 * h

private def columnTerm (n j : ℕ) : ℤ :=
  (-16 : ℤ) ^ j * (Nat.centralBinom j : ℤ) ^ 2 * (42 * (j : ℤ) + 16) * plainColumn n (2 * j)

private def columnBoundary (n j : ℕ) : ℤ :=
  (-16 : ℤ) ^ j * (8 * (j : ℤ) * squareRowSum (j - 1)) * plainColumn n (2 * j)

private lemma column_step (n j : ℕ) :
    columnTerm n j + columnBoundary n j - columnBoundary n (j + 1) =
      ((2 * (j : ℤ) + 1) * plainColumn n (2 * j) +
        4 * (2 * (j : ℤ) + 2) * plainColumn n (2 * j + 2)) *
        (16 * (-16 : ℤ) ^ j * squareRowSum j) := by
  cases j with
  | zero =>
    norm_num [columnTerm, columnBoundary, squareRowSum, pascalEntry, binom, Nat.centralBinom]
    ring
  | succ j =>
    have h := row_sum_step j
    simp only [columnTerm, columnBoundary, Nat.add_sub_cancel, Nat.cast_succ, pow_succ]
    rw [show 2 * (j + 1 + 1) = 2 * (j + 1) + 2 by omega]
    linear_combination (-16 : ℤ) ^ j * (-16) * plainColumn n (2 * (j + 1)) * h

private lemma plain_columns_dvd {n : ℕ} (hn : 0 < n) :
    (n : ℤ) ∣ ∑ j ∈ range n, columnTerm n j := by
  have telescope (m : ℕ) : (n : ℤ) ∣ (∑ j ∈ range m, columnTerm n j) - columnBoundary n m := by
    induction m with
    | zero => simp [columnBoundary]
    | succ m ih =>
      have step := plain_pair_dvd hn (2 * m)
      push_cast at step
      have h := dvd_mul_of_dvd_left step (16 * (-16 : ℤ) ^ m * squareRowSum m)
      rw [← column_step] at h
      rw [sum_range_succ]
      convert dvd_add ih h using 1
      ring
  have cutoff : plainColumn n (2 * n) = 0 := by
    apply sum_eq_zero
    intro k hk
    have hk' := mem_range.mp hk
    simp [binom, Nat.choose_eq_zero_of_lt (by omega : k < 2 * n)]
  simpa [columnBoundary, cutoff] using telescope n

private lemma row_reindex {k n : ℕ} (hk : k < n) :
    a k = ∑ j ∈ range n, (-16 : ℤ) ^ j * (Nat.centralBinom j : ℤ) ^ 2 * binom k (2 * j) ^ 2 := by
  unfold a
  calc
    _ = ∑ j ∈ range (k + 1), (-16 : ℤ) ^ j * (Nat.centralBinom j : ℤ) ^ 2 *
        binom k (2 * j) ^ 2 := by
      apply sum_congr rfl
      intro j _
      have h := Nat.choose_mul (n := k) (k := 2 * j) (s := j) (by omega)
      rw [show 2 * j - j = j by omega] at h
      have hcast := congrArg (fun z : ℕ => (z : ℤ)) h
      push_cast at hcast
      unfold Nat.centralBinom binom
      linear_combination -(-16 : ℤ) ^ j * congrArg (fun z : ℤ => z ^ 2) hcast
    _ = _ := sum_subset (range_mono (by omega)) fun j _ hj => by
      have hj' : k + 1 ≤ j := by simpa using hj
      simp [binom, Nat.choose_eq_zero_of_lt (by omega : k < 2 * j)]

end Helpers

/-- Zhi-Wei Sun, July 17, 2010. Source clause 3: for every n ≥ 1, n divides ∑_{k<n} (42k + 37)(−1)^k
a(k).

Moved from `OpenConjectures/NumberTheory/OeisA179537`. -/
public theorem weightedSumDivisibility_holds : weightedSumDivisibility := by
  intro n hn
  have rearrange :
      (∑ k ∈ Finset.range n, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * a k)) =
      (∑ j ∈ Finset.range n, columnTerm n j) +
        ∑ j ∈ Finset.range n, (21 * (-16 : ℤ) ^ j * (Nat.centralBinom j : ℤ)) *
          ((Nat.centralBinom j : ℤ) * weightedColumn n (2 * j)) := by
    open Finset in
    calc
      _ = ∑ k ∈ range n, ∑ j ∈ range n, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k) *
          ((-16 : ℤ) ^ j * (Nat.centralBinom j : ℤ) ^ 2 * binom k (2 * j) ^ 2) := by
        apply sum_congr rfl
        intro k hk
        rw [row_reindex (mem_range.mp hk), mul_sum]
      _ = ∑ j ∈ range n, ∑ k ∈ range n, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k) *
          ((-16 : ℤ) ^ j * (Nat.centralBinom j : ℤ) ^ 2 * binom k (2 * j) ^ 2) := sum_comm
      _ = _ := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        simp only [columnTerm, plainColumn, weightedColumn, mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro k _
        push_cast
        ring
  rw [rearrange]
  exact dvd_add (plain_columns_dvd hn) (Finset.dvd_sum fun j _ =>
    dvd_mul_of_dvd_right (weighted_column_dvd hn j) _)

end MathlibExt.NumberTheory.OeisA179537Wanted
