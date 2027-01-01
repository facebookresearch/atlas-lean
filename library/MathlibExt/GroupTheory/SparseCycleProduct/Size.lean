/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SparseCycleProduct.Classes
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Tactic.NormNum

/-!
# Large alternating classes have few cycles

If there are many cycles, a short length has large multiplicity. Its factorial
divides the symmetric centralizer order, including when the length is one.
Comparison with the class size after raising to a common power gives a contradiction.
-/

public section

namespace MathlibExt.GroupTheory.SparseCycleProduct

variable {α : Type} [Fintype α] [DecidableEq α]

private theorem frequent (s : Multiset ℕ) (h : s.sum ≤ 256 * s.card) :
    ∃ k, s.sum ≤ 262144 * s.count k := by
  let t := s.filter (· < 512)
  let u := s.filter (fun i => ¬ i < 512)
  have he : t + u = s := Multiset.filter_add_not _ _
  have hsum := congrArg Multiset.sum he
  have hcard := congrArg Multiset.card he
  rw [Multiset.sum_add] at hsum
  rw [Multiset.card_add] at hcard
  have hu : u.card • 512 ≤ u.sum :=
    Multiset.card_nsmul_le_sum (fun _ hi => le_of_not_gt (Multiset.mem_filter.mp hi).2)
  rw [smul_eq_mul] at hu
  let S := Finset.range 512
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image S (fun k => s.count k)
    ⟨0, Finset.mem_range.mpr (by decide)⟩
  have ht : t.card ≤ S.card • s.count k := by
    rw [← Multiset.sum_count_eq_card (s := S) (m := t)
      (fun _ hi => Finset.mem_range.mpr (Multiset.mem_filter.mp hi).2)]
    exact Finset.sum_le_card_nsmul _ _ _ fun i hi =>
      (Multiset.count_le_of_le i (Multiset.filter_le _ _)).trans (hk i hi)
  rw [smul_eq_mul, show S.card = 512 from Finset.card_range _] at ht
  exact ⟨k, by omega⟩

-- Include the alternating class into the symmetric one, with the same representative.
private theorem class_le (a : alternatingGroup α) :
    Nat.card (ConjClasses.mk a).carrier ≤ Nat.card {g : Equiv.Perm α | IsConj a.val g} := by
  have h (x : (ConjClasses.mk a).carrier) : IsConj a.val x.val.val := by
    have he := ConjClasses.mem_carrier_iff_mk_eq.mp x.property
    obtain ⟨u, hu⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp he.symm)
    exact isConj_iff.mpr ⟨u.val, congrArg Subtype.val hu⟩
  exact Nat.card_le_card_of_injective (fun x => ⟨x.val.val, h x⟩)
    (fun _ _ he => Subtype.ext (Subtype.ext (congrArg
      (fun v : {g : Equiv.Perm α | IsConj a.val g} => v.val) he)))

private theorem class_bound (a : alternatingGroup α) (k : ℕ) :
    Nat.card (ConjClasses.mk a).carrier * (a.val.partition.parts.count k).factorial ≤
      (Fintype.card α).factorial := by
  have hd := Equiv.Perm.card_isConj_mul_eq a.val
  have hp := Nat.factorial_pos (Fintype.card α)
  rw [← hd] at hp ⊢
  apply Nat.mul_le_mul (class_le a)
  apply Nat.le_of_dvd (Nat.pos_of_mul_pos_left hp)
  rw [Equiv.Perm.parts_partition, Multiset.count_add, ← Equiv.Perm.sum_cycleType,
    Multiset.count_replicate]
  by_cases he : 1 = k
  · subst k
    have hn : 1 ∉ a.val.cycleType := fun h =>
      (by have := Equiv.Perm.two_le_of_mem_cycleType h; omega)
    rw [ite_eq_left rfl, Multiset.count_eq_zero_of_notMem hn, zero_add]
    exact (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  · rw [ite_eq_right he, add_zero]
    by_cases hm : k ∈ a.val.cycleType
    · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _
        (Multiset.mem_toFinset.mpr hm)) _
    · rw [Multiset.count_eq_zero_of_notMem hm, Nat.factorial_zero]
      exact one_dvd _

-- The last r factors in (2r)! dominate r^r.
private theorem lower {n m d : ℕ} (hn : 1099511627776 ≤ n) (hm : n ≤ 262144 * m)
    (hd : d = 4194304) : n ^ (2 * n) ≤ m.factorial ^ d := by
  let r := m / 2
  have hr : 1048576 ≤ r := by unfold r; omega
  have hnr : n ≤ 1048576 * r := by unfold r; omega
  have hs : n ≤ r ^ 2 := by
    rw [pow_two]
    exact hnr.trans (Nat.mul_le_mul_right _ hr)
  have hf : r ^ r ≤ m.factorial := by
    calc
      _ ≤ (r + 1) ^ r := Nat.pow_le_pow_left (Nat.le_succ _) _
      _ ≤ (r + 1).ascFactorial r := Nat.pow_succ_le_ascFactorial _ _
      _ ≤ r.factorial * (r + 1).ascFactorial r := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
      _ = (r + r).factorial := Nat.factorial_mul_ascFactorial _ _
      _ ≤ m.factorial := Nat.factorial_le (by unfold r; omega)
  calc
    _ ≤ (r ^ 2) ^ (2 * n) := Nat.pow_le_pow_left hs _
    _ ≤ (r ^ r) ^ d := by
      rw [← pow_mul, ← pow_mul, hd]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := Nat.pow_le_pow_left hf _

private theorem upper {n m a g d : ℕ} (hn : 1099511627776 ≤ n)
    (hd : d = 4194304) (hg : 2 * g = n.factorial)
    (ha : a * m.factorial ≤ n.factorial) (he : g ^ (d - 1) ≤ a ^ d) :
    m.factorial ^ d < n ^ (2 * n) := by
  have hpos : 0 < g := by have := Nat.factorial_pos n; omega
  have hbound : m.factorial ^ d ≤ 2 ^ (d - 1) * n.factorial := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := d - 1) hpos)
    calc
      _ ≤ a ^ d * m.factorial ^ d := Nat.mul_le_mul_right _ he
      _ ≤ n.factorial ^ d := by rw [← mul_pow]; exact Nat.pow_le_pow_left ha _
      _ = n.factorial ^ (d - 1) * n.factorial := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      _ = _ := by rw [← mul_assoc, ← mul_pow, Nat.mul_comm g 2, hg]
  have hlt : 2 ^ (d - 1) < n ^ n :=
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (show d - 1 < n by omega)).trans_le
      (Nat.pow_le_pow_left (by omega) _)
  calc
    _ ≤ _ := hbound
    _ < n ^ n * n.factorial := Nat.mul_lt_mul_of_pos_right hlt (Nat.factorial_pos _)
    _ ≤ n ^ n * n ^ n := Nat.mul_le_mul_left _ (Nat.factorial_le_pow _)
    _ = _ := by rw [← pow_add, two_mul]

private theorem powers {g a : ℕ}
    (h : (g : ℝ) ^ (1 - 1 / (2 : ℝ) ^ 22) ≤ a) : g ^ (4194304 - 1) ≤ a ^ 4194304 := by
  have hp : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have he : (1 - 1 / (2 : ℝ) ^ 22) * ((4194304 : ℕ) : ℝ) = ((4194304 - 1 : ℕ) : ℝ) := by
    norm_num
  have h' := pow_le_pow_left₀ (Real.rpow_nonneg hp _) h 4194304
  rw [← Real.rpow_mul_natCast hp, he, Real.rpow_natCast, ← Nat.cast_pow, ← Nat.cast_pow] at h'
  exact Nat.cast_le.mp h'

/-- On a finite alphabet of size at least `2 ^ 40`, an alternating permutation
whose alternating class has size at least the group order to the power
`1 - 1 / 2 ^ 22` has fewer than one cycle per 256 letters, including fixed points. -/
theorem sparse (a : alternatingGroup α) (hn : 2 ^ 40 ≤ Fintype.card α)
    (h : (Nat.card (alternatingGroup α) : ℝ) ^ (1 - 1 / (2 : ℝ) ^ 22) ≤
      Nat.card (ConjClasses.mk a).carrier) :
    256 * MetaMathlibExt.cycleQuotientCount a.val < Fintype.card α := by
  have hn' : 1099511627776 ≤ Fintype.card α := hn
  let _ : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hg := two_mul_nat_card_alternatingGroup (α := α)
  rw [Nat.card_eq_fintype_card (α := Equiv.Perm α), Fintype.card_perm] at hg
  by_contra! hc
  rw [← parts_card] at hc
  obtain ⟨k, hk⟩ := frequent a.val.partition.parts (a.val.partition.parts_sum.le.trans hc)
  rw [a.val.partition.parts_sum] at hk
  exact (upper hn' rfl hg (class_bound a k) (powers h)).not_ge (lower hn' hk rfl)

end MathlibExt.GroupTheory.SparseCycleProduct
