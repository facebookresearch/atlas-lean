/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real

/-- **Rank and Shannon lengths under model mismatch.**
List a finite alphabet of $N$ letters in decreasing order of their positive design probabilities
$p_i$, starting at index zero. The true law $q$ can have zeros. For the binary injective rank
code, assigning length $\lfloor\log_2(i+1)\rfloor$ to letter $i$, the mean length under $q$
is at most $H(q)+D(q\Vert p)$. For the binary Shannon lengths $\lceil-\log_2 p_i\rceil$ the
mean lies between this same quantity and one bit more. Both entropy and divergence use bits;
zero-weight terms are zero. Ties in design probability may be ordered arbitrarily.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part II, Exercise II.10(a–b), p. 267. The exercise asks for mismatched
expected lengths of the discrete rank compressor and Shannon code in bits. The positive finite
design-law version using an ordered index set, including true laws with zero masses, is proved
here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem mismatched_source_lengths {N : ℕ} (p q : Fin N → ℝ) (hp : ∀ i, 0 < p i)
    (order : Antitone p) (pn : ∑ i, p i = 1) (hq : ∀ i, 0 ≤ q i) (qn : ∑ i, q i = 1) :
    let H := -∑ i, q i * logb 2 (q i)
    let D := ∑ i, q i * logb 2 (q i / p i)
    let rank := ∑ i, q i * (Nat.log 2 (i.val + 1) : ℝ)
    let shan := ∑ i, q i * (⌈-logb 2 (p i)⌉₊ : ℝ)
    rank ≤ H + D ∧ H + D ≤ shan ∧ shan ≤ H + D + 1 := by
  intro H D rank shan
  let I := fun i => -logb 2 (p i)
  have cross : H + D = ∑ i, q i * I i := by
    dsimp only [H,D]; rw [← sum_neg_distrib,← sum_add_distrib]
    apply sum_congr rfl; intro i _; by_cases z : q i = 0
    · simp [z]
    · rw [logb_div z (hp i).ne']; dsimp [I]; ring
  have cap i : (i.val + 1 : ℝ) * p i ≤ 1 := by
    have sub := sum_le_sum (s := Iic i) fun j hj => order (mem_Iic.mp hj)
    have all := sum_le_sum_of_subset_of_nonneg (subset_univ (Iic i)) (fun j _ _ => (hp j).le)
    rw [pn] at all; simpa [nsmul_eq_mul] using sub.trans all
  have len i : (Nat.log 2 (i.val+1) : ℝ) ≤ I i := by
    have b : (i.val+1 : ℝ) ≤ (p i)⁻¹ := (le_div_iff₀ (hp i)).mpr (cap i) |>.trans_eq (one_div _)
    have z := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) b
    rw [logb_inv] at z; exact (natLog_le_logb (i.val+1) 2).trans (by simpa using z)
  have lo i : I i ≤ (⌈I i⌉₊ : ℝ) := Nat.le_ceil _
  have hi i : (⌈I i⌉₊ : ℝ) ≤ I i + 1 := (Nat.ceil_lt_add_one
    ((Nat.cast_nonneg _).trans (len i))).le
  rw [cross]; refine ⟨sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (len i) (hq i)),
    sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (lo i) (hq i)),?_⟩
  have hh := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hi i) (hq i)
  simpa only [mul_add,mul_one,sum_add_distrib,qn] using hh

end InformationTheory
