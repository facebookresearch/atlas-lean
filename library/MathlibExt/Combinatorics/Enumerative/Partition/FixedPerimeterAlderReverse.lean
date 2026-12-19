/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.FixedPerimeterAlder
import MathlibExt.Combinatorics.Enumerative.Partition.FixedPerimeterAlderCounting
import MathlibExt.Combinatorics.Enumerative.Partition.FixedPerimeterDistinctArmLeg
import MathlibExt.Combinatorics.Enumerative.Partition.FixedPerimeterPMResidueArmLeg
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Reverse Alder-type inequality for fixed perimeter partitions

For positive integers $d$, $a$ and $n$ with $2a < d+3$, the number of $d$-distinct partitions
of perimeter $n$ with parts at least $a$ is at most the number of partitions of perimeter $n$
with parts congruent to $a$ or $-a$ modulo $d+3$. A nonempty distinct-part fiber of length $j+1$
is matched to the residue fiber with largest part the $(j+1)$st positive allowable part.

## References

* Ling Chen, Isabelle Hernandez, Zain Shields, and Holly Swisher, *Analogues of Alder-Type
  Partition Inequalities for Fixed Perimeter Partitions*, INTEGERS 24 (2024), Article A102,
  pp. 1–17, Theorem 2 and Section 4.2, pp. 13–14. We use the binomial refinements from Lemmas 1
  and 4 directly and compare the even and odd terms as in the proof of Theorem 2.
-/

open scoped BigOperators

namespace MetaMathlibExt

-- The allowable largest parts, in increasing order and indexed from zero.
private def residueArm (d a j : ℕ) : ℕ :=
  (d + 3) * (j / 2) + if j % 2 = 0 then a else d + 3 - a

private theorem residueArm_strictMono {d a : ℕ} (ha : 0 < a) (had : 2 * a < d + 3) :
    StrictMono (residueArm d a) := by
  apply strictMono_nat_of_lt_succ
  intro j
  by_cases hj : j % 2 = 0
  · simp only [residueArm, ite_eq_left hj, ite_eq_right (show (j + 1) % 2 ≠ 0 by omega),
      show (j + 1) / 2 = j / 2 by omega]
    omega
  · simp only [residueArm, ite_eq_right hj, ite_eq_left (show (j + 1) % 2 = 0 by omega),
      show (j + 1) / 2 = j / 2 + 1 by omega, Nat.mul_add, mul_one]
    omega

private theorem le_residueArm {d a : ℕ} (had : 2 * a < d + 3) (j : ℕ) :
    a ≤ residueArm d a j := by
  unfold residueArm
  split <;> omega

private theorem residueArm_le {d a : ℕ} (hd : 0 < d) (ha : 0 < a) (j : ℕ) :
    residueArm d a j ≤ a + (d + 1) * j := by
  have hmul := Nat.mul_le_mul_right (j / 2) (show d + 3 ≤ (d + 1) * 2 by omega)
  rw [Nat.mul_assoc] at hmul
  have hj : (d + 1) * j = (d + 1) * (2 * (j / 2)) + (d + 1) * (j % 2) := by
    rw [← Nat.mul_add, Nat.div_add_mod]
  rw [hj, residueArm]
  split_ifs with h
  · simp only [h, mul_zero, add_zero]
    omega
  · simp only [show j % 2 = 1 by omega, mul_one]
    omega

private theorem perimeterPMResidueArmLegCount_residueArm {d a j k : ℕ} (hd : 0 < d)
    (ha : 0 < a) (had : 2 * a < d + 3) (hk : 0 < k) :
    perimeterPMResidueArmLegCount d a (residueArm d a j) k = (j + (k - 1)).choose (k - 1) := by
  let m := residueArm d a j
  let q := j / 2
  have ham : a ≤ m := le_residueArm had j
  have h := perimeterPMResidueArmLegCount_ne_zero_iff_and_eq_choose hd ha (ha.trans_le ham) hk had
  have hmodulus : 0 < d + 3 := by omega
  by_cases hj : j % 2 = 0
  · have hm : m = (d + 3) * q + a := by simp [m, q, residueArm, hj]
    have hr : (m : ℤ) ≡ a [ZMOD d + 3] := by
      simp only [hm, Int.natCast_add, Int.natCast_mul]
      exact Int.modulus_mul_add_modEq_iff.mpr Int.ModEq.rfl
    have hdiv : (m - a) / (d + 3) = q := by
      rw [hm, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hmodulus]
    rw [h.2.1 ham hr, hdiv]
    congr 1
    dsimp [q]
    omega
  · have hm : m = (d + 3) * q + (d + 3 - a) := by simp [m, q, residueArm, hj]
    have hsum : m + a = (d + 3) * (q + 1) := by rw [hm, Nat.mul_succ]; omega
    have hsumInt : (m : ℤ) + (a : ℤ) = ((d : ℤ) + 3) * ((q : ℤ) + 1) := by
      simpa only [Int.natCast_add, Int.natCast_mul, Int.natCast_one,
        show ((3 : ℕ) : ℤ) = (3 : ℤ) by rfl] using congrArg (fun x : ℕ => (x : ℤ)) hsum
    have hr : (m : ℤ) ≡ -a [ZMOD d + 3] := by
      rw [show (m : ℤ) = ((d : ℤ) + 3) * ((q : ℤ) + 1) + -(a : ℤ) by omega]
      exact Int.modulus_mul_add_modEq_iff.mpr Int.ModEq.rfl
    have hdiv : (m + a) / (d + 3) = q + 1 := by
      rw [hsum, Nat.mul_div_cancel_left _ hmodulus]
    rw [h.2.2 ham hr, hdiv]
    congr 1
    dsimp [q]
    omega

/-- **Reverse Alder-type inequality for fixed perimeter partitions.** Let $d$, $n$ and $a$ be
positive integers with $a < (d + 3)/2$. Then the number $h_d^{(a)}(n)$ of partitions of perimeter
$n$ into $d$-distinct parts (no part repeats and any two parts differ by at least $d$), all at
least $a$, is at most the number $\ell_d^{(a)}(n)$ of partitions of perimeter $n$ into parts
congruent to $a$ or $-a$ modulo $d + 3$. Here the perimeter of a partition is its largest part
plus its number of parts minus $1$.

Source: Ling Chen, Isabelle Hernandez, Zain Shields, and Holly Swisher, *Analogues of Alder-Type
Partition Inequalities for Fixed Perimeter Partitions*, INTEGERS 24 (2024), Article A102,
Theorem 2. -/
public theorem perimeterDistinctCount_le_perimeterPMResidueCount {d a n : ℕ} (hd : 0 < d)
    (hn : 0 < n) (ha : 0 < a) (had : 2 * a < d + 3) :
    perimeterDistinctCount d a n ≤ perimeterPMResidueCount d a n := by
  let distinct (j : ℕ) := perimeterDistinctArmLegCount d a (n - j) (j + 1)
  let residue (m : ℕ) := perimeterPMResidueArmLegCount d a m (n + 1 - m)
  let support := (Finset.range (n - a + 1)).filter fun j => a + (d + 1) * j ≤ n
  have hsupport : support ⊆ Finset.range n :=
    (Finset.filter_subset _ _).trans (Finset.range_mono (Nat.sub_lt hn ha))
  have hD (j : ℕ) (hj : j < n) :=
    perimeterDistinctArmLegCount_ne_zero_iff_and_eq_choose (m := n - j) (k := j + 1)
      hd ha (by omega) (Nat.succ_pos _) (show a ≤ d + 1 by omega)
  have harm (j : ℕ) (hj : j ∈ support) : residueArm d a j ≤ n :=
    (residueArm_le hd ha j).trans (Finset.mem_filter.mp hj).2
  rw [perimeterDistinctCount_eq_sum_armLegCount, perimeterPMResidueCount_eq_sum_armLegCount]
  change ∑ j ∈ Finset.range n, distinct j ≤ ∑ m ∈ Finset.Icc 1 n, residue m
  calc
    _ = ∑ j ∈ support, distinct j := by
      symm
      refine Finset.sum_subset hsupport fun j hj hj' => ?_
      by_contra hne
      have h := (hD j (Finset.mem_range.mp hj)).1.mp hne
      rw [Nat.add_one_sub_one] at h
      apply hj'
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      rw [Nat.add_mul, one_mul]
      omega
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_injOn (residueArm d a)
        (residueArm_strictMono ha had).injective.injOn
        ?_ (fun j hj => ?_) (fun m _ _ => Nat.zero_le (residue m))
      · intro m hm
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
        exact Finset.mem_Icc.mpr ⟨ha.trans_le (le_residueArm had j), harm j hj⟩
      · have hjlt := Finset.mem_range.mp (hsupport hj)
        have hjn := (Finset.mem_filter.mp hj).2
        rw [Nat.add_mul, one_mul] at hjn
        have hmul : (d - 1) * j + j = d * j := by
          rw [← Nat.succ_mul, show (d - 1).succ = d by omega]
        have htop : n - j - a - (d - 1) * j = n - a - d * j := by omega
        have hcount := (hD j hjlt).2 (by rw [Nat.add_one_sub_one]; omega)
        rw [Nat.add_one_sub_one, htop] at hcount
        let m := residueArm d a j
        have hm : m ≤ n := harm j hj
        have hk : 0 < n + 1 - m := by omega
        change perimeterDistinctArmLegCount d a (n - j) (j + 1) ≤
          perimeterPMResidueArmLegCount d a m (n + 1 - m)
        rw [hcount, perimeterPMResidueArmLegCount_residueArm hd ha had hk,
          show n + 1 - m - 1 = n - m by omega,
          ← Nat.choose_symm_of_eq_add (a := j) (b := n - m) rfl]
        have hmj : m ≤ a + (d + 1) * j := residueArm_le hd ha j
        rw [Nat.add_mul, one_mul] at hmj
        exact Nat.choose_le_choose j (by omega)

end MetaMathlibExt
