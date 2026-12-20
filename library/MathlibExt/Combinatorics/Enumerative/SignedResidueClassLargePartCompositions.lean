/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.EvenOddCompositions
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.SignedLargePartCompositions
import MathlibExt.Combinatorics.Enumerative.SignedResiduePartCompositions

/-!
# Signed counts of residue-class compositions with parts at least $2r - s$

For $r > s \ge 0$ and $n \ge 1$, set $k = 2r - s$. The signed count of compositions
of $n + k - 1$ with parts at least $k$ and congruent to $k + s$ modulo $r$ vanishes
unless $n = rq + s + 1$ for a natural number $q$. In that case the residue-restricted
sum agrees with the same sum at $(k,r,s) = (2,1,0)$ and index $q + 1$. This reduces
the signed count to that for compositions of $q + 2$ with parts greater than one.

## References

* Jia Huang, *Even and Odd Compositions with Restricted Parts*, Journal of Integer Sequences
  **27** (2024), Article 24.6.5, pp. 1–10, Corollary 13, Theorems 5 and 10.
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Huang/huang9.html
* The proof uses `compositionOddMinusEven_parts_ge_modEq` from
  `SignedResiduePartCompositions` and `compositionOddMinusEven_parts_gt_one` from
  `SignedLargePartCompositions`.
-/

namespace MetaMathlibExt

/-- **Signed count of residue-class compositions with parts at least $2r - s$.** Let $r > s \ge 0$,
let $k = 2r - s$ and let $n \ge 1$. Among the compositions of $n + k - 1$ whose parts are all at
least $k$ and congruent to $k + s$ modulo $r$, let $b^{r,s}_{k,n}$ be the number with an odd
number of parts minus the number with an even number of parts. Then $b^{r,s}_{k,n} = (-1)^j$ if
$n = 3rj + s + 1$ or $n = 3rj + r + s + 1$ for some $j \ge 0$, and $b^{r,s}_{k,n} = 0$ otherwise.

The source record writes this quantity as $d^{r,s}_{k,n}$; the paper's proof computes
$b^{r,s}_{k,n}$, the quantity stated here.

Source: Jia Huang, *Even and Odd Compositions with Restricted Parts*, Journal
of Integer Sequences 27 (2024), Article 24.6.5, Corollary 13
(`jis-2024-24.6.5-cor-13`). -/
public theorem compositionOddMinusEven_parts_ge_modEq_two_mul_sub (n r s : ℕ)
    (hn : 1 ≤ n) (hsr : s < r) :
    (∀ j : ℕ, n = 3 * r * j + s + 1 ∨ n = 3 * r * j + r + s + 1 →
        compositionOddMinusEven (n + (2 * r - s) - 1)
          (fun c => ∀ a ∈ c.blocks, 2 * r - s ≤ a ∧ a % r = (2 * r - s + s) % r)
          = (-1) ^ j) ∧
      ((∀ j : ℕ, n ≠ 3 * r * j + s + 1 ∧ n ≠ 3 * r * j + r + s + 1) →
        compositionOddMinusEven (n + (2 * r - s) - 1)
          (fun c => ∀ a ∈ c.blocks, 2 * r - s ≤ a ∧ a % r = (2 * r - s + s) % r) = 0) := by
  have hr : 0 < r := by omega
  rw [compositionOddMinusEven_parts_ge_modEq (2 * r - s) n r s (by omega) hn hsr]
  have hindex (i j : ℕ) :
      r * i + j * (2 * r - s + s) + s + 1 = r * (i + 2 * j) + s + 1 := by
    rw [Nat.sub_add_cancel (show s ≤ 2 * r by omega)]
    ring
  have hfirst (j : ℕ) : 3 * r * j + s + 1 = r * (3 * j) + s + 1 := by ring
  have hsecond (j : ℕ) : 3 * r * j + r + s + 1 = r * (3 * j + 1) + s + 1 := by ring
  simp only [hindex, hfirst, hsecond, ne_eq, eq_comm (a := n)]
  by_cases h : ∃ q, r * q + s + 1 = n
  · obtain ⟨q, hq⟩ := h
    have hquot (m : ℕ) : r * m + s + 1 = n ↔ m = q := by
      constructor
      · intro hm
        exact Nat.eq_of_mul_eq_mul_left hr (by omega)
      · rintro rfl
        exact hq
    simp only [hquot]
    -- Shrinking the summation ranges preserves every pair with `i + 2 * j = q`.
    have hqn : q + 1 ≤ n := by
      have hle : q ≤ r * q := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right q (show 1 ≤ r from hr)
      omega
    have hsum :
        (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          if i + 2 * j = q then (-1 : ℤ) ^ j * ((i + j).choose i : ℤ) else 0) =
        ∑ i ∈ Finset.range (q + 1 + 1), ∑ j ∈ Finset.range (q + 1 + 1),
          if i + 2 * j = q then (-1 : ℤ) ^ j * ((i + j).choose i : ℤ) else 0 := by
      simp only [← Finset.sum_product']
      symm
      have hsub := Finset.range_mono (Nat.add_le_add_right hqn 1)
      apply Finset.sum_subset (Finset.product_subset_product hsub hsub)
      rintro ⟨i, j⟩ _ hij
      refine ite_eq_right fun hi => hij (Finset.mem_product.mpr ⟨?_, ?_⟩)
      · exact Finset.mem_range.mpr (by omega)
      · exact Finset.mem_range.mpr (by omega)
    rw [hsum]
    -- The smaller sum is exactly the residue formula with modulus one and cutoff two.
    have hsmall :=
      compositionOddMinusEven_parts_ge_modEq 2 (q + 1) 1 0 (by decide) (by omega) (by decide)
    rw [show q + 1 + 2 - 1 = q + 1 + 1 by omega] at hsmall
    simp only [Nat.succ_le_iff, Nat.mod_one, and_true, one_mul, Nat.add_zero, Nat.add_left_inj,
      Nat.mul_comm _ 2] at hsmall
    rw [← hsmall]
    obtain ⟨hpos, hzero⟩ := compositionOddMinusEven_parts_gt_one (q + 1)
    refine ⟨fun j hj => hpos j (by omega), fun hz => hzero fun j => ?_⟩
    have hj := hz j
    omega
  · have hvanish (i j : ℕ) : r * (i + 2 * j) + s + 1 ≠ n := fun hij => h ⟨_, hij⟩
    simp only [hvanish, ite_false, Finset.sum_const_zero]
    refine ⟨fun j hj => ?_, fun _ => trivial⟩
    rcases hj with hj | hj
    · exact (h ⟨_, hj⟩).elim
    · exact (h ⟨_, hj⟩).elim

end MetaMathlibExt
