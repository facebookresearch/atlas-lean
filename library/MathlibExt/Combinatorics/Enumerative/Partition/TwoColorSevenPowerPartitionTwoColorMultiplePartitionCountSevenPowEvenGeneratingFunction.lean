/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.Topology.Instances.Rat
public import MathlibExt.Combinatorics.Enumerative.Partition.TwoColorSevenPowerPartition
import all MathlibExt.Combinatorics.Enumerative.Partition.TwoColorSevenPowerPartitionTwoColorMultiplePartitionCountSevenPowOddGeneratingFunction

/-!
# Two-color partition progressions for even powers of seven

The two progressions alternate between extracting residues six and two. Both steps use the
same huffing identity for powers of the eta ratio as the odd-power progression.
-/

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

namespace EvenProgression

local notation "S" => ℚ⟦X⟧
local notation "f₁" => euler ℚ 1
local notation "f₇" => euler ℚ 7
local notation "E" => expand 7 (by decide : (7 : ℕ) ≠ 0)
local notation "B" => basis (K := ℚ)
local notation "z" => garvanParameter (K := ℚ)

-- A step in row 4i + 2 can reach column 7i + 4. Keep one extra unit of slack before it.
private theorem support (k b i : ℕ) (hk : 1 ≤ k)
    (hi : 7 ^ (2 * k + b - 1) < 2 * i + 1 + b % 2) : garvanYEven k (b + 1) i = 0 := by
  induction b generalizing i with
  | zero => exact (garvanYEven_one k i).trans (x_support _ i (by omega) (by simpa using hi))
  | succ b ih =>
    have he : 2 * k + (b + 1) - 1 = (2 * k + b - 1) + 1 := by omega
    rw [he, pow_succ] at hi
    rw [garvanYEven]
    apply sum_eq_zero
    intro j _
    by_cases hj : 7 ^ (2 * k + b - 1) < 2 * j + 1 + b % 2
    · rw [ih j hj, zero_mul]
    · split_ifs with h
      · rw [matrix_zero _ _ (Or.inr (by omega)), mul_zero]
      · rw [matrix_zero _ _ (Or.inr (by omega)), mul_zero]

-- Reindex the huffed row at i + j. The matrix support removes both truncated tails.
private theorem shiftedRow (i N : ℕ) (hi : 1 ≤ i) (hN : 2 * i + 1 ≤ N) :
    ∑ j ∈ Icc 1 (2 * (4 * i + 2)), (garvanM (4 * i + 2) j : S) * z ^ j =
      z ^ i * ∑ j ∈ Icc 1 (7 * N), (garvanM (4 * i + 2) (i + j) : S) * z ^ j := by
  rw [mul_sum]
  have hs : Icc 1 (7 * i + 4) ⊆ Icc 1 (7 * N) := Icc_subset_Icc_right (by omega)
  rw [← sum_subset hs (fun j hj hj' => by
    rw [mem_Icc] at hj hj'
    rw [matrix_zero _ _ (Or.inr (by omega)), Nat.cast_zero, zero_mul, mul_zero])]
  symm
  refine sum_of_injOn (i + ·) (fun _ _ _ _ h => Nat.add_left_cancel h) ?_ ?_ ?_
  · intro j hj
    have hj' := mem_Icc.mp hj
    apply mem_Icc.mpr
    change 1 ≤ i + j ∧ i + j ≤ 2 * (4 * i + 2)
    omega
  · intro j hj hj'
    have hj₁ := mem_Icc.mp hj
    have hji : j ≤ i := by
      by_contra! h
      exact hj' ⟨j - i, mem_Icc.mpr (by omega), Nat.add_sub_of_le (by omega)⟩
    rw [matrix_zero _ _ (Or.inl (by omega)), Nat.cast_zero, zero_mul]
  · intro j hj
    rw [pow_add]
    ring

-- The factor from the second color is a series in X⁷, so extraction pulls it out.
private theorem stepSix (i N : ℕ) (hi : 1 ≤ i) (hN : 2 * i + 1 ≤ N) :
    extract 7 6 (B i * f₇⁻¹ ^ 2) =
      ∑ j ∈ Icc 1 (7 * N), (garvanM (4 * i) (i + j) : S) * (B j * f₁⁻¹ ^ 2) := by
  have he : E f₁⁻¹ = f₇⁻¹ := by
    simpa using inv_euler_expand (K := ℚ) 7 1 (by decide) one_ne_zero
  rw [sq, ← mul_assoc, ← he, extract_mul_expand' (by decide), he,
    (matrix_transition rational_matrix i N hi hN).1, sum_mul]
  apply sum_congr rfl
  intro j _
  ring

-- Multiplying by the expanded parameter turns the shifted basis into the (4i + 2)-th eta power.
private theorem stepTwo (i N : ℕ) (hi : 1 ≤ i) (hN : 2 * i + 1 ≤ N) :
    extract 7 2 (B i * f₁⁻¹ ^ 2) =
      ∑ j ∈ Icc 1 (7 * N), (garvanM (4 * i + 2) (i + j) : S) * (B j * f₇⁻¹ ^ 2) := by
  have hc := euler_inv_cancel (K := ℚ) 7 (by decide)
  have hf : f₇ ≠ 0 := (mul_ne_zero_iff.mp (hc ▸ one_ne_zero)).1
  have shifted : X ^ 5 * (B i * f₁⁻¹ ^ 2) * E (z ^ i * f₇ ^ 2) =
      etaRatio ^ (4 * i + 2) := by
    rw [map_mul, map_pow _ f₇, expand_seventh, pow_add, ← basis_expand i hi]
    unfold etaRatio
    ring
  apply mul_left_cancel₀ (X_ne_zero (R := ℚ))
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero i z_ne_zero) (pow_ne_zero 2 hf))
  rw [← extract_shift 7 2 (by decide), ← extract_mul_expand 7 (by decide),
    show 7 - 2 = 5 by decide, shifted, rational_matrix _ (by omega), shiftedRow i N hi hN]
  rw [mul_sum, mul_sum, sum_mul]
  apply sum_congr rfl
  intro j hj
  rw [← basis_mul_X j (mem_Icc.mp hj).1]
  have hu : f₇⁻¹ ^ 2 * f₇ ^ 2 = 1 := by rw [← mul_pow, mul_comm, hc, one_pow]
  linear_combination -(z ^ i * (garvanM (4 * i + 2) (i + j) : S) * (X * B j)) * hu

private theorem initial (s : ℕ) (hs : 1 ≤ s) (ho : s % 2 = 1) :
    extract (7 ^ s) ((10 * 7 ^ s + 7 ^ s * 7 + 1) / 24)
        (PowerSeries.mk fun n => (twoColorMultiplePartitionCount (7 ^ s * 7) n : ℚ)) =
      ∑ i ∈ Icc 1 (7 ^ s), (garvanX s i : S) * (B i * f₇⁻¹ ^ 2) := by
  have hN : 7 ^ s ≠ 0 := pow_ne_zero _ (by decide)
  have hR : (10 * 7 ^ s + 7 ^ s * 7 + 1) / 24 = ordinaryOffset s := by
    delta ordinaryOffset
    rw [ite_eq_left ho]
    omega
  have hr : ordinaryOffset s < 7 ^ s := by
    have hp : 1 < 7 ^ s := one_lt_pow₀ (by decide) (by omega)
    delta ordinaryOffset
    rw [ite_eq_left ho]
    omega
  rw [hR, twoColor_series _ (mul_ne_zero hN (by decide)),
    ← inv_euler_expand (7 ^ s) 7 hN (by decide), extract_mul_expand' hr,
    ordinary_progressions rational_matrix s hs, ite_eq_left ho, sum_mul]
  apply sum_congr rfl
  intro i _
  ring

private theorem progression (k b : ℕ) (hk : 1 ≤ k) :
    let N := 7 ^ (2 * k + b - 1)
    let l := 7 ^ (2 * k)
    extract N (((if b % 2 = 0 then 10 else 22) * N + l + 1) / 24)
        (PowerSeries.mk fun n => (twoColorMultiplePartitionCount l n : ℚ)) =
      ∑ i ∈ Icc 1 N, (garvanYEven k (b + 1) i : S) *
        (B i * (if b % 2 = 0 then f₇⁻¹ ^ 2 else f₁⁻¹ ^ 2)) := by
  dsimp only
  induction b with
  | zero =>
    have hl : (7 : ℕ) ^ (2 * k) = 7 ^ (2 * k - 1) * 7 := by
      conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ 2 * k by omega), pow_succ]
    simpa only [Nat.add_zero, Nat.zero_add, Nat.zero_mod, ite_true, garvanYEven_one, hl] using
      initial (2 * k - 1) (by omega) (by omega)
  | succ b ih =>
    let N := 7 ^ (2 * k + b - 1)
    have he : 2 * k + (b + 1) - 1 = (2 * k + b - 1) + 1 := by omega
    have hr : ((if (b + 1) % 2 = 0 then 10 else 22) * (N * 7) + 7 ^ (2 * k) + 1) / 24 =
        N * (if b % 2 = 0 then 6 else 2) +
          ((if b % 2 = 0 then 10 else 22) * N + 7 ^ (2 * k) + 1) / 24 := by
      split_ifs <;> omega
    have hsup (i : ℕ) (hi : N < 2 * i + 1) : garvanYEven k (b + 1) i = 0 :=
      support k b i hk (by dsimp [N] at hi; omega)
    have hrec (j : ℕ) : garvanYEven k (b + 1 + 1) j =
        ∑ i ∈ Icc 1 N, garvanYEven k (b + 1) i *
          (if (b + 1) % 2 = 1 then garvanM (4 * i) (i + j) else garvanM (4 * i + 2) (i + j)) := by
      rw [garvanYEven]
    rw [he, pow_succ, hr, ← extract_extract, ih]
    simp_rw [hrec]
    by_cases h : b % 2 = 0
    · have hn : (b + 1) % 2 = 1 := by omega
      simp only [h, hn, ite_true, Nat.one_ne_zero, ite_false]
      simpa only [Nat.add_zero, mul_comm 7] using extract_vector N 6 0 _ _ _ hsup
        (fun i hi hN => by simpa using stepSix i N hi hN)
    · have hn : (b + 1) % 2 = 0 := by omega
      simp only [h, hn, ite_true, Nat.zero_ne_one, ite_false]
      simpa only [mul_comm 7] using extract_vector N 2 2 _ _ _ hsup
        (fun i hi hN => stepTwo i N hi hN)

private theorem fullProgression (k b : ℕ) (hk : 1 ≤ k) :
    let N := 7 ^ (2 * k + b - 1)
    let l := 7 ^ (2 * k)
    PowerSeries.mk (fun n => (twoColorMultiplePartitionCount l
        (N * n + ((if b % 2 = 0 then 10 else 22) * N + l + 1) / 24) : ℚ)) =
      ∑ i ∈ Icc 1 (7 ^ (2 * k + b)), (garvanYEven k (b + 1) i : S) *
        (B i * (if b % 2 = 0 then f₇⁻¹ ^ 2 else f₁⁻¹ ^ 2)) := by
  dsimp only
  rw [← sum_subset (Icc_subset_Icc_right (Nat.pow_le_pow_right (by decide : 0 < 7)
    (Nat.sub_le (2 * k + b) 1))) (fun i hi hn => by
      have hi₁ := (mem_Icc.mp hi).1
      rw [mem_Icc] at hn
      rw [support k b i hk (by omega), Nat.cast_zero, zero_mul])]
  rw [← progression k b hk]
  ext n
  rw [coeff_extract, coeff_mk, coeff_mk]

private theorem basisForms (i : ℕ) (hi : 1 ≤ i) :
    (B i * f₇⁻¹ ^ 2 = X ^ (i - 1) * f₇ ^ (4 * i - 2) * (f₁ ^ (4 * i))⁻¹) ∧
    (B i * f₁⁻¹ ^ 2 = X ^ (i - 1) * f₇ ^ (4 * i) * (f₁ ^ (4 * i + 2))⁻¹) := by
  delta basis
  simp only [mul_pow, ← PowerSeries.inv_pow]
  constructor
  · have he : 4 * i = (4 * i - 2) + 2 := by omega
    rw [congrArg (f₇ ^ ·) he, pow_add]
    have hu : f₇ ^ 2 * f₇⁻¹ ^ 2 = 1 := by rw [← mul_pow, euler_inv_cancel 7 (by decide), one_pow]
    linear_combination (X ^ (i - 1) * f₇ ^ (4 * i - 2) * f₁⁻¹ ^ (4 * i)) * hu
  · ring

end EvenProgression

/-- **Generating functions for $p_{1,7^{2k}}$ on progressions.** Let $p_{1,\ell}(n)$ be the
number of 2-color partitions of $n$ in which the parts of the second color are multiples of
$\ell$, let $f_k = \prod_{n \ge 1} (1 - q^{kn})$ in $\mathbb{Q}[[q]]$, and let $y^{(2k)}_\beta$ be
the coefficient vectors for even powers of $7$. For all $k \ge 1$ and $\beta \ge 0$, with
$N = 7^{2k+2\beta-1}$,
$$\sum_{n \ge 0} p_{1,7^{2k}}\Bigl(N n + \frac{10 N + 7^{2k} + 1}{24}\Bigr) q^n
= \sum_{i=1}^{7N} y^{(2k)}_{2\beta+1,i}\, q^{i-1} \frac{f_7^{4i-2}}{f_1^{4i}}$$
and
$$\sum_{n \ge 0} p_{1,7^{2k}}\Bigl(7N n + \frac{22 \cdot 7N + 7^{2k} + 1}{24}\Bigr) q^n
= \sum_{j=1}^{49N} y^{(2k)}_{2\beta+2,j}\, q^{j-1} \frac{f_7^{4j}}{f_1^{4j+2}}$$
as formal power series over $\mathbb{Q}$.

Both numerators are divisible by $24$. The sums stop at $7N$, resp. $49N$, above the supports of
the vectors.

Source: D. S. Gireesh, C. Shivashankar, and B. Hemanthkumar, *On 2-Color Partitions in Which
the Parts of One Color Are Restricted to Multiples of 7^k*, INTEGERS 26 (2026), Article A94,
Theorem 3 (`integers-2026-A94-thm-3`). -/
public theorem twoColorMultiplePartitionCount_seven_pow_even_generatingFunction
    (k β : ℕ) (hk : 1 ≤ k) :
    let f : ℕ → ℚ⟦X⟧ := fun k => ∏' n : ℕ, (1 - X ^ (k * (n + 1)))
    PowerSeries.mk (fun n => (twoColorMultiplePartitionCount (7 ^ (2 * k))
        (7 ^ (2 * k + 2 * β - 1) * n + (10 * 7 ^ (2 * k + 2 * β - 1) + 7 ^ (2 * k) + 1) / 24) :
          ℚ)) =
        ∑ i ∈ Finset.Icc 1 (7 ^ (2 * k + 2 * β)), (garvanYEven k (2 * β + 1) i : ℚ⟦X⟧) *
          (X ^ (i - 1) * f 7 ^ (4 * i - 2) * (f 1 ^ (4 * i))⁻¹) ∧
      PowerSeries.mk (fun n => (twoColorMultiplePartitionCount (7 ^ (2 * k))
        (7 ^ (2 * k + 2 * β) * n + (22 * 7 ^ (2 * k + 2 * β) + 7 ^ (2 * k) + 1) / 24) : ℚ)) =
        ∑ j ∈ Finset.Icc 1 (7 ^ (2 * k + 2 * β + 1)), (garvanYEven k (2 * β + 2) j : ℚ⟦X⟧) *
          (X ^ (j - 1) * f 7 ^ (4 * j) * (f 1 ^ (4 * j + 2))⁻¹) := by
  dsimp only
  constructor
  · have hfirst := EvenProgression.fullProgression k (2 * β) hk
    simp only [show 2 * β % 2 = 0 by omega, ite_true] at hfirst
    refine hfirst.trans (sum_congr rfl ?_)
    intro i hi
    exact congrArg (_ * ·) (EvenProgression.basisForms i (mem_Icc.mp hi).1).1
  · have hsecond := EvenProgression.fullProgression k (2 * β + 1) hk
    have he : 2 * k + (2 * β + 1) = 2 * k + 2 * β + 1 := by omega
    simp only [he, Nat.add_sub_cancel, show (2 * β + 1) % 2 ≠ 0 by omega, ite_false] at hsecond
    refine hsecond.trans (sum_congr rfl ?_)
    intro j hj
    exact congrArg (_ * ·) (EvenProgression.basisForms j (mem_Icc.mp hj).1).2

end MetaMathlibExt
