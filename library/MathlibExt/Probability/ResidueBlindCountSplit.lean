/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

/-!
# Locate movable count factors from two unpaired blank-residue surveys

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22.
-/

@[expose] public section

namespace MathlibExt.Probability.ResidueBlindCountSplit
open Finset PowerSeries

-- Reading `p` as a count's generating series, multiplying `arm m t p` by a second count's
-- generating series gives the total-count histogram restricted to that first-count residue
-- under independence; nothing here proves this reading.
/-- **Size coefficients retained by a residue audit of one count.**
For a real power series $p$ and natural numbers $m,t$, the $i$-th coefficient is that of
$p$ when $i \bmod m = t$ and $0$ otherwise; for $m=0$ only the coefficient of index $t$ is
kept, since $i \bmod 0 = i$. The selection itself does not renormalize the retained mass.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22. Vadhan treats independent repetitions. This audit of a summand in
an independent total is defined here. -/
noncomputable def arm (m t : ℕ) (p : PowerSeries ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (fun i ↦ if i%m=t then coeff i p else 0)

private theorem restricted {m : ℕ} (g : PowerSeries ℝ) (v : PowerSeries ℝ)
    (base : constantCoeff g ≠ 0)
    (left : ∀ i, ¬m ∣ i → coeff i g = 0) (both : ∀ i, ¬m ∣ i → coeff i (g * v) = 0) :
    ∀ i, ¬m ∣ i → coeff i v = 0 := by
  intro i; induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro miss
    have zero := both i miss
    rw [coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ coeff x g * coeff y v) i] at zero
    have only (j : ℕ) (hj : j ∈ range (i+1)) (non : j≠0) : coeff j g * coeff (i-j) v=0 := by
      by_cases ok : m ∣ j
      · have le : j ≤ i := by simpa using mem_range.mp hj
        have no : ¬m ∣ i-j := fun h ↦ miss (Nat.sub_add_cancel le ▸ dvd_add h ok)
        rw [ih (i-j) (by omega) no,mul_zero]
      · rw [left j ok,zero_mul]
    rw [sum_eq_single_of_mem 0 (by simp) only, Nat.sub_zero,
      coeff_zero_eq_constantCoeff_apply] at zero
    exact (mul_eq_zero.mp zero).resolve_left base

private theorem selectMul (m t : ℕ) (p v : PowerSeries ℝ)
    (supp : ∀ i, ¬m ∣ i → coeff i v = 0) : arm m t (p*v)=arm m t p*v := by
  apply PowerSeries.ext; intro k
  have cm (x y : PowerSeries ℝ) : coeff k (x*y) = ∑ i ∈ range (k+1),coeff i x*coeff (k-i) y := by
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i x*coeff j y) k]
  simp only [arm,coeff_mk,cm]
  split_ifs with test
  · apply sum_congr rfl; intro i hi
    have le : i ≤ k := by simpa using mem_range.mp hi
    by_cases h : m ∣ k-i
    · have e : k%m=i%m := by
        calc k%m = (i+(k-i))%m := by rw [Nat.add_sub_of_le le]
             _ = i%m := by simp [Nat.add_mod,Nat.mod_eq_zero_of_dvd h]
      rw [ite_eq_left (e ▸ test)]
    · rw [supp _ h,mul_zero,mul_zero]
  · symm; apply sum_eq_zero; intro i hi
    have le : i ≤ k := by simpa using mem_range.mp hi
    split_ifs with e
    · have no : ¬m ∣ k-i := by
        intro h; apply test
        calc k%m = (i+(k-i))%m := by rw [Nat.add_sub_of_le le]
             _ = t := by simpa [Nat.add_mod,Nat.mod_eq_zero_of_dvd h] using e
      rw [supp _ no,mul_zero]
    · exact zero_mul _

/-- **Two blank-residue audits locate exactly the factors movable between hidden counts.**
Two independent-count models have identical total-size histograms. At each of two
known moduli, the only extra histogram records total size when the first
count is a multiple of that modulus. The instruments need not see the same trials.
Matching just these two extra histograms is equivalent to transferring one common
series between summands, supported only on multiples of the least common multiple.
Consequently all individual residue histograms at that finer resolution already agree.
The transfers may be signed, and are not asserted to be independent physical counts.
For the formal-series statement, coefficients are real; the first factor of the first
model and the second factor of the rival have nonzero constant terms. With probability
generating functions those conditions say that zero is possible for the named counts.
No degree bound, analytic convergence or nonnegativity is needed for the inference.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22. Vadhan discusses independence in repeated trials. The
factor-transfer classification and the unobserved fine residue histograms are proved here. -/
theorem splitAudit (m n : ℕ) (p q u v : PowerSeries ℝ)
    (start : constantCoeff p ≠ 0) (cancel : constantCoeff v ≠ 0) (total : p * q = u * v) :
    let L := m.lcm n
    let matchZero := arm m 0 p*q=arm m 0 u*v ∧ arm n 0 p*q=arm n 0 u*v
    (matchZero ↔ ∃ f : PowerSeries ℝ, u=p*f ∧ q=v*f ∧ ∀ i, ¬L ∣ i → coeff i f=0) ∧
      (matchZero → ∀ t, arm L t p*q=arm L t u*v) := by
  intro L matchZero
  obtain ⟨V,Veq⟩ : IsUnit v := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr cancel)
  let f : PowerSeries ℝ := q * ↑V⁻¹
  have back : q=v*f := by rw [← Veq]; dsimp only [f]; simp [mul_left_comm]
  have cu : IsUnit v := ⟨V,Veq⟩
  have front : u=p*f := cu.mul_right_cancel (by rw [←total,back]; ring)
  have branch (k : ℕ) (h : arm k 0 p*q=arm k 0 u*v) : ∀ i, ¬k ∣ i → coeff i f=0 := by
    have z : arm k 0 p*f=arm k 0 u := cu.mul_right_cancel (by rw [←h,back]; ring)
    have base : constantCoeff (arm k 0 p)≠0 := by
      simpa only [←coeff_zero_eq_constantCoeff_apply,arm,coeff_mk,Nat.zero_mod,ite_true] using start
    have skipped (g : PowerSeries ℝ) (i : ℕ) (hi : ¬k ∣ i) : coeff i (arm k 0 g)=0 := by
      simp [arm,show i%k≠0 from fun e ↦ hi (Nat.dvd_of_mod_eq_zero e)]
    exact restricted (arm k 0 p) f base (skipped p) (fun i hi ↦ z ▸ skipped u i hi)
  have forward (mz : matchZero) : ∃ f : PowerSeries ℝ, u=p*f ∧ q=v*f ∧
      ∀ i, ¬L ∣ i → coeff i f=0 := by
    refine ⟨f,front,back,?_⟩; intro i miss
    by_cases K : m ∣ i
    · exact branch n mz.2 i (fun h ↦ miss (Nat.lcm_dvd K h))
    · exact branch m mz.1 i K
  constructor
  · refine ⟨forward,?_⟩; rintro ⟨g,eu,eq,supp⟩
    have one (k : ℕ) (d : k ∣ L) : arm k 0 p*q=arm k 0 u*v := by
      rw [eu,eq,selectMul k 0 p g (fun i h ↦ supp i (fun z ↦ h (d.trans z)))]; ring
    exact ⟨one m (Nat.dvd_lcm_left ..),one n (Nat.dvd_lcm_right ..)⟩
  · intro mz t; obtain ⟨g,eu,eq,supp⟩ := forward mz
    rw [eu,eq,selectMul L t p g supp]; ring

end MathlibExt.Probability.ResidueBlindCountSplit
