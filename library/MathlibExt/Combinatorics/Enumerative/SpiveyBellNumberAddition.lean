/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Combinatorics.Enumerative.Stirling

@[expose] public section

namespace MetaMathlibExt

section

open scoped BigOperators

private theorem stirling_collect (m : ℕ) (F : ℕ → ℕ) :
    (∑ j ∈ Finset.range (m + 2), (m + 1).stirlingSecond j * F j)
    = ∑ j ∈ Finset.range (m + 1), m.stirlingSecond j * (j * F j + F (j + 1)) := by
  rw [Finset.sum_range_succ' (fun j => (m + 1).stirlingSecond j * F j) (m + 1)]
  simp only [Nat.stirlingSecond_succ_zero, zero_mul, add_zero, Nat.stirlingSecond_succ_succ,
    add_mul (_ * _), mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun j => m.stirlingSecond j * (j * F j)) m]
  simp [Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self m), mul_assoc, mul_left_comm]

private def weightedSum (j : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), n.choose k * (j ^ (n - k) * f k)

private theorem weightedSum_succ (j : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    weightedSum j f (n + 1) = j * weightedSum j f n + weightedSum j (fun k => f (k + 1)) n := by
  have h := Finset.sum_choose_succ_mul (fun i k => j ^ k * f i) n
  simp only [Nat.cast_id] at h
  unfold weightedSum
  rw [h, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.succ_sub (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), pow_succ]
  ac_rfl

private theorem key_identity (j n : ℕ) :
    weightedSum j Nat.bell (n + 1) =
      j * weightedSum j Nat.bell n + weightedSum (j + 1) Nat.bell n := by
  -- The Bell recurrence is the binomial transform with weight one.
  have bell : (fun k => (k + 1).bell) = weightedSum 1 Nat.bell := by
    funext k
    rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic, weightedSum,
      ← Finset.sum_range_reflect (fun i => k.choose i * (k - i).bell) (k + 1)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    simp [Nat.choose_symm h, Nat.sub_sub_self h]
  -- Prove the composition rule for arbitrary sequences so it also applies to their shifts.
  have comp (n : ℕ) (f : ℕ → ℕ) :
      weightedSum j (weightedSum 1 f) n = weightedSum (j + 1) f n := by
    induction n generalizing f with
    | zero => simp [weightedSum]
    | succ n ih =>
      rw [weightedSum_succ, weightedSum_succ (j + 1), ih, add_mul, one_mul, add_assoc]
      congr 1
      simp only [weightedSum_succ 1, one_mul]
      rw [← ih f, ← ih (fun k => f (k + 1))]
      simp only [weightedSum, mul_add, Finset.sum_add_distrib]
  rw [weightedSum_succ, bell, comp]

/-- **Spivey's Bell number formula.** For all natural numbers $m$ and $n$,

$$B_{n+m} = \sum_{j=0}^{m} \sum_{k=0}^{n} j^{n-k} \, S(m, j) \binom{n}{k} B_k,$$

where $B_k$ is the $k$-th Bell number, $S(m, j)$ is the Stirling number of the second kind, and
$0^0 = 1$.

Source: Michael Z. Spivey, *A Generalized Recurrence for Bell Numbers*,
Journal of Integer Sequences 11 (2008), Article 08.2.5, equation `Bell_Gen`,
lines 113–117,
<https://cs.uwaterloo.ca/journals/JIS/VOL11/Spivey/spivey25.tex>.

Proves `Wanted` entry `spivey_bell_number_add`.
-/
theorem spivey_bell_number_add (m n : ℕ) : (n + m).bell = ∑ j ∈ Finset.range (m + 1), ∑ k ∈
  Finset.range (n + 1), j ^ (n - k) * m.stirlingSecond j * n.choose k * k.bell := by
  suffices h : (n + m).bell = ∑ j ∈ Finset.range (m + 1),
      m.stirlingSecond j * weightedSum j Nat.bell n by
    simp only [weightedSum, Finset.mul_sum] at h
    simpa only [mul_assoc, mul_comm, mul_left_comm] using h
  induction m generalizing n with
  | zero =>
    simp only [Nat.add_zero, Nat.zero_add, Finset.sum_range_one, Nat.stirlingSecond_zero, one_mul]
    rw [weightedSum, Finset.sum_range_succ, Finset.sum_eq_zero]
    · simp
    · intro k hk
      simp [zero_pow (Nat.sub_pos_of_lt (Finset.mem_range.mp hk)).ne']
  | succ m ih =>
    rw [Nat.add_succ, ← Nat.succ_add, ih, stirling_collect m (fun j => weightedSum j Nat.bell n)]
    simp_rw [key_identity]

end

/-- **Spivey's recurrence for Bell numbers.** For all natural numbers $n$ and $m$,

$$B_{n+m} = \sum_{k=0}^{n} \sum_{j=0}^{m} j^{n-k} \, S(m, j) \binom{n}{k} B_k,$$

where $B_k$ is the $k$-th Bell number, $S(m, j)$ is the Stirling number of the second kind, and
$0^0 = 1$. This is Spivey's Bell number formula with the two finite sums interchanged.

Source: Jacob Katriel, "On a Generalized Recurrence for Bell Numbers",
Journal of Integer Sequences 11 (2008), Article 08.3.8, equation (Spivey),
lines 77–81,
https://cs.uwaterloo.ca/journals/JIS/VOL11/Katriel/katriel6.tex
(quoting Michael Z. Spivey, "A generalized recurrence for Bell numbers",
Journal of Integer Sequences 11 (2008), Article 08.2.5).

Proves `Wanted` entry `spivey_bell_recurrence`.
-/
theorem spivey_bell_recurrence (n m : ℕ) :
    Nat.bell (n + m) =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        j ^ (n - k) * Nat.stirlingSecond m j * Nat.choose n k * Nat.bell k := by
  exact (spivey_bell_number_add m n).trans Finset.sum_comm

end MetaMathlibExt
