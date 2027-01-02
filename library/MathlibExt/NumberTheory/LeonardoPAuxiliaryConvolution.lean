/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LeonardoPCompanionQPowApply
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Convolution identity for the Leonardo auxiliary recurrence

Evaluate the established Hankel/companion-matrix shift at its first entry and separate its
three row ranges. Source: Kuhapatanakul and Ruankong, *On Generalized Leonardo p-Numbers*,
Journal of Integer Sequences 27 (2024), Article 24.4.6, Corollary 11.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.LeonardoPWanted

open Finset

/-- **Convolution identity for sequences in $H(p)$.** Let $p \ge 2$ be a natural number and let
$\mathcal{H} : \mathbb{Z} \to \mathbb{Z}$ be a sequence in $H(p)$, that is,
$\mathcal{H}(t) = \mathcal{H}(t-1) + \mathcal{H}(t-p) - \mathcal{H}(t-2p-1)$ for every integer
$t$. Then for all natural numbers $m \ge 1$ and $n \in \mathbb{N}$,
$$
\mathcal{H}(m+n) = \mathcal{H}(m)A_p(n+1) + \sum_{i=1}^{p-1} \mathcal{H}(m-i)B_p(n-p+i+1) -
\sum_{i=0}^{p} \mathcal{H}(m-p-i)A_p(n-p+i),
$$
where $A_p, B_p : \mathbb{Z} \to \mathbb{Z}$ are the sequences in $H(p)$ with $A_p(t) = 1$ for
$1 \le t \le p$ and $A_p(t) = 0$ for $-p \le t \le 0$, and with $B_p(t) = 1$ for $1 \le t \le p$
and for $t = -p+1$ and $B_p(t) = 0$ for the other $-p \le t \le 0$.

Source: "On Generalized Leonardo `p`-Numbers", Journal
of Integer Sequences 27 (2024), Article 24.4.6,
Corollary 11.
The source assumes $n \ge 1$; the case $n = 0$ is derived here. -/
theorem h_add_eq (p : ℕ) (hp : 2 ≤ p) (H : ℤ → ℤ)
    (hH : ∀ n : ℤ, H n = H (n - 1) + H (n - p) - H (n - 2 * p - 1))
    (m n : ℕ) (hm : 1 ≤ m) :
    H ((m : ℤ) + n) =
      H (m : ℤ) * seqAZ p ((n : ℤ) + 1) +
        ∑ i ∈ Finset.Icc 1 (p - 1), H ((m : ℤ) - i) *
          seqBZ p ((n : ℤ) - p + i + 1) -
        ∑ i ∈ Finset.range (p + 1), H ((m : ℤ) - p - i) *
          seqAZ p ((n : ℤ) - p + i) := by
  let z : Fin (2 * p + 1) := ⟨0, by omega⟩
  let f (i : ℕ) : ℤ := H ((m : ℤ) - i) *
    (if i = 0 then seqAZ p ((n : ℤ) + 1)
     else if i ≤ p - 1 then seqBZ p ((n : ℤ) - p + 1 + i)
     else -seqAZ p ((n : ℤ) - (2 * p - i)))
  have hM := congrArg (fun M : Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) ℤ => M z z)
    (rMatrix_mul_companionQ_pow p hp H hH m n hm)
  have hF : (∑ i : Fin (2 * p + 1), f i.val) = H ((m + n : ℕ) : ℤ) := by
    simpa only [Matrix.mul_apply, rMatrix_apply, z, Nat.cast_zero, sub_zero,
      companionQ_pow_apply p n hp, qPowEntry, f] using hM
  have h := (Fin.sum_univ_eq_sum_range f (2 * p + 1)).symm.trans hF
  rw [show 2 * p + 1 = p + (p + 1) by omega, sum_range_add] at h
  have hhead := sum_range_succ' f (p - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at hhead
  rw [hhead] at h
  have hzero : f 0 = H (m : ℤ) * seqAZ p ((n : ℤ) + 1) := by simp [f]
  have hmid : (∑ i ∈ range (p - 1), f (i + 1)) =
      ∑ i ∈ Icc 1 (p - 1), H ((m : ℤ) - i) * seqBZ p ((n : ℤ) - p + i + 1) := by
    rw [← Ico_add_one_right_eq_Icc, Nat.sub_add_cancel (by omega : 1 ≤ p),
      sum_Ico_eq_sum_range]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    simp only [f, ite_eq_right (by omega : i + 1 ≠ 0),
      ite_eq_left (by omega : i + 1 ≤ p - 1)]
    congr 2 <;> omega
  have htail : (∑ i ∈ range (p + 1), f (p + i)) =
      -∑ i ∈ range (p + 1), H ((m : ℤ) - p - i) * seqAZ p ((n : ℤ) - p + i) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    simp only [f, ite_eq_right (by omega : p + i ≠ 0),
      ite_eq_right (by omega : ¬p + i ≤ p - 1)]
    have h₁ : (m : ℤ) - (p + i : ℕ) = (m : ℤ) - p - i := by push_cast; ring
    have h₂ : (n : ℤ) - (2 * (p : ℤ) - (p + i : ℕ)) = (n : ℤ) - p + i := by
      push_cast
      ring
    rw [h₁, h₂, mul_neg]
  rw [hzero, hmid, htail] at h
  simp only [Nat.cast_add] at h
  omega

end MathlibExt.NumberTheory.LeonardoPWanted
