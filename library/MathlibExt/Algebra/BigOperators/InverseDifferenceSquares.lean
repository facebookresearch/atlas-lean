/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.CastCard
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A sum identity for inverse differences

For pairwise distinct `z i` in a field in which `3 ≠ 0`, indexed by a finite type of size `n`,
`∑ i, z i ^ 2 (∑_{j ≠ i} (z i - z j)⁻¹)² = ∑ i, ∑_{j ≠ i} z i ^ 2 (z i - z j)⁻² + n (n - 1) (n - 2) / 3`.
The case of a field of characteristic zero is a special case.

## Main declarations

* `Finset.sum_sq_mul_sum_inv_sub_sq`
-/

@[expose] public section


namespace Finset

/-- For pairwise distinct `z i` in a field in which `3 ≠ 0`,
`∑ i, z i ^ 2 (∑_{j ≠ i} (z i - z j)⁻¹)² =
∑ i, ∑_{j ≠ i} z i ^ 2 (z i - z j)⁻² + n (n - 1) (n - 2) / 3`.
The case of a field of characteristic zero is a special case. -/
theorem sum_sq_mul_sum_inv_sub_sq
    {𝕜 ι : Type*} [Field 𝕜] [NeZero (3 : 𝕜)]
    [Fintype ι] [DecidableEq ι]
    (z : ι → 𝕜) (hz : ∀ i j, i ≠ j → z i ≠ z j) :
    (∑ i, (z i)^2 * (∑ j with j ≠ i, ((z i - z j)⁻¹))^2) =
      (∑ i, ∑ j with j ≠ i, (z i)^2 * (z i - z j)⁻¹ ^ 2) +
        ((Fintype.card ι : 𝕜) * ((Fintype.card ι : 𝕜) - 1) *
          ((Fintype.card ι : 𝕜) - 2)) / 3 := by
  let U : 𝕜 := ∑ i, ∑ j with j ≠ i, ∑ k with k ≠ i ∧ k ≠ j,
    (z i)^2 / ((z i - z j) * (z i - z k))
  have hswapij : U = ∑ i, ∑ j with j ≠ i, ∑ k with k ≠ i ∧ k ≠ j,
      (z j)^2 / ((z j - z i) * (z j - z k)) := by
    dsimp [U]
    simp_rw [Finset.sum_filter]
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : i = j
    · subst j
      simp
    · simp only [h, Ne.symm h]
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hki : k = i
      · simp [hki]
      · by_cases hkj : k = j
        · simp [hkj]
        · simp [hki, hkj]
  have hswapik : U = ∑ i, ∑ j with j ≠ i, ∑ k with k ≠ i ∧ k ≠ j,
      (z k)^2 / ((z k - z i) * (z k - z j)) := by
    rw [hswapij]
    apply Finset.sum_congr rfl
    intro i hi
    let S := Finset.univ.filter fun j : ι => j ≠ i
    have hfilter (j : ι) : (Finset.univ.filter fun k : ι => k ≠ i ∧ k ≠ j) =
        S.filter fun k => k ≠ j := by
      ext k
      simp [S]
    change (∑ j ∈ S, ∑ k with k ≠ i ∧ k ≠ j,
        (z j)^2 / ((z j - z i) * (z j - z k))) =
      ∑ j ∈ S, ∑ k with k ≠ i ∧ k ≠ j,
        (z k)^2 / ((z k - z i) * (z k - z j))
    simp_rw [hfilter, Finset.sum_filter]
    change (∑ j ∈ S, ∑ k ∈ S, if k ≠ j then
        (z j)^2 / ((z j - z i) * (z j - z k)) else 0) =
      ∑ j ∈ S, ∑ k ∈ S, if k ≠ j then
        (z k)^2 / ((z k - z i) * (z k - z j)) else 0
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hkj : k = j
    · simp [hkj]
    · simp [hkj, Ne.symm hkj]
  have hthree : 3 * U = ∑ i, ∑ j with j ≠ i, ∑ k with k ≠ i ∧ k ≠ j,
      ((z i)^2 / ((z i - z j) * (z i - z k)) +
        (z j)^2 / ((z j - z i) * (z j - z k)) +
        (z k)^2 / ((z k - z i) * (z k - z j))) := by
    calc
      3 * U = U + U + U := by ring
      _ = U +
          (∑ i, ∑ j with j ≠ i, ∑ k with k ≠ i ∧ k ≠ j,
            (z j)^2 / ((z j - z i) * (z j - z k))) +
          (∑ i, ∑ j with j ≠ i, ∑ k with k ≠ i ∧ k ≠ j,
            (z k)^2 / ((z k - z i) * (z k - z j))) := by
        rw [← hswapij, ← hswapik]
      _ = _ := by
        dsimp [U]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hterm (i j k : ι) (hji : j ≠ i) (hki : k ≠ i) (hkj : k ≠ j) :
      (z i)^2 / ((z i - z j) * (z i - z k)) +
        (z j)^2 / ((z j - z i) * (z j - z k)) +
        (z k)^2 / ((z k - z i) * (z k - z j)) = 1 := by
    have hij : z i ≠ z j := hz i j (Ne.symm hji)
    have hik : z i ≠ z k := hz i k (Ne.symm hki)
    have hjk : z j ≠ z k := hz j k (Ne.symm hkj)
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    have hi_j : z i - z j ≠ 0 := sub_ne_zero.mpr hij
    have hi_k : z i - z k ≠ 0 := sub_ne_zero.mpr hik
    have hj_i : z j - z i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
    have hj_k : z j - z k ≠ 0 := sub_ne_zero.mpr hjk
    have hk_i : z k - z i ≠ 0 := sub_ne_zero.mpr (Ne.symm hik)
    have hk_j : z k - z j ≠ 0 := sub_ne_zero.mpr (Ne.symm hjk)
    rw [mul_inv, mul_inv, mul_inv]
    field_simp [hi_j, hi_k, hj_i, hj_k, hk_i, hk_j]
    ring
  have hU : U = ((Fintype.card ι : 𝕜) * ((Fintype.card ι : 𝕜) - 1) *
      ((Fintype.card ι : 𝕜) - 2)) / 3 := by
    apply (mul_left_cancel₀ (three_ne_zero : (3 : 𝕜) ≠ 0))
    rw [hthree]
    have hsum : (∑ i, ∑ j with j ≠ i, ∑ k with k ≠ i ∧ k ≠ j,
        ((z i)^2 / ((z i - z j) * (z i - z k)) +
          (z j)^2 / ((z j - z i) * (z j - z k)) +
          (z k)^2 / ((z k - z i) * (z k - z j)))) =
        ∑ i : ι, ∑ j : ι with j ≠ i, ∑ k : ι with k ≠ i ∧ k ≠ j, (1 : 𝕜) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro k hk
      exact hterm i j k (Finset.mem_filter.mp hj).2
        (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2
    rw [hsum]
    have hcard (i j : ι) (hij : j ≠ i) :
        ((Finset.univ.filter fun k : ι => k ≠ i ∧ k ≠ j).card : 𝕜) =
          (Fintype.card ι : 𝕜) - 2 := by
      have heq : (Finset.univ.filter fun k : ι => k ≠ i ∧ k ≠ j) =
          (Finset.univ.erase i).erase j := by
        ext k
        simp [and_comm]
      rw [heq, Finset.cast_card_erase_of_mem]
      · rw [Finset.cast_card_erase_of_mem (Finset.mem_univ i)]
        simp only [Finset.card_univ]
        ring
      · simp [hij]
    have hcard₁ (i : ι) : ((Finset.univ.filter fun j : ι => j ≠ i).card : 𝕜) =
        (Fintype.card ι : 𝕜) - 1 := by
      rw [Finset.filter_ne', Finset.cast_card_erase_of_mem (Finset.mem_univ i)]
      simp
    have hreduce : (∑ i : ι, ∑ j : ι with j ≠ i,
        ∑ k : ι with k ≠ i ∧ k ≠ j, (1 : 𝕜)) =
        ∑ i : ι, ∑ j : ι with j ≠ i, ((Fintype.card ι : 𝕜) - 2) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_const, nsmul_eq_mul, hcard i j (Finset.mem_filter.mp hj).2]
      ring
    rw [hreduce]
    simp_rw [Finset.sum_const, nsmul_eq_mul, hcard₁]
    rw [Finset.sum_const, nsmul_eq_mul]
    simp only [Finset.card_univ]
    have h3 : (3 : 𝕜) * 3⁻¹ = 1 := mul_inv_cancel₀ three_ne_zero
    linear_combination (-((Fintype.card ι : 𝕜) * 2 - (Fintype.card ι : 𝕜) ^ 2 * 3 +
      (Fintype.card ι : 𝕜) ^ 3)) * h3
  rw [← hU]
  dsimp [U]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  let S := Finset.univ.filter fun j : ι => j ≠ i
  have hfilter (j : ι) : (Finset.univ.filter fun k : ι => k ≠ i ∧ k ≠ j) =
      S.filter fun k => k ≠ j := by
    ext k
    simp [S]
  change (z i)^2 * (∑ j ∈ S, (z i - z j)⁻¹)^2 =
    (∑ j ∈ S, (z i)^2 * (z i - z j)⁻¹ ^ 2) +
      ∑ j ∈ S, ∑ k with k ≠ i ∧ k ≠ j,
        (z i)^2 / ((z i - z j) * (z i - z k))
  simp_rw [hfilter]
  rw [show (∑ j ∈ S, (z i - z j)⁻¹)^2 =
      (∑ j ∈ S, (z i - z j)⁻¹) * (∑ k ∈ S, (z i - z k)⁻¹) by ring]
  rw [show (∑ j ∈ S, (z i - z j)⁻¹) * (∑ k ∈ S, (z i - z k)⁻¹) =
      ∑ x ∈ S ×ˢ S, (z i - z x.1)⁻¹ * (z i - z x.2)⁻¹ by
    rw [Finset.sum_product]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mul_sum]]
  have hsplit : (∑ x ∈ S ×ˢ S,
      (z i)^2 * ((z i - z x.1)⁻¹ * (z i - z x.2)⁻¹)) =
      (∑ x ∈ (S ×ˢ S).filter fun x => x.1 = x.2,
        (z i)^2 * ((z i - z x.1)⁻¹ * (z i - z x.2)⁻¹)) +
      ∑ x ∈ (S ×ˢ S).filter fun x => x.1 ≠ x.2,
        (z i)^2 * ((z i - z x.1)⁻¹ * (z i - z x.2)⁻¹) := by
    exact (Finset.sum_filter_add_sum_filter_not (S ×ˢ S) (fun x => x.1 = x.2)
      (fun x => (z i)^2 * ((z i - z x.1)⁻¹ * (z i - z x.2)⁻¹))).symm
  rw [Finset.mul_sum, hsplit]
  have hdiag : (∑ x ∈ (S ×ˢ S).filter fun x => x.1 = x.2,
      (z i)^2 * ((z i - z x.1)⁻¹ * (z i - z x.2)⁻¹)) =
      ∑ j ∈ S, (z i)^2 * (z i - z j)⁻¹ ^ 2 := by
    rw [Finset.sum_finset_product ((S ×ˢ S).filter fun x => x.1 = x.2)
      S (fun j => {j})]
    · simp [pow_two]
    · intro p
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h₁, h₂⟩, h⟩
        exact ⟨h₁, h.symm⟩
      · rintro ⟨h₁, h⟩
        exact ⟨⟨h₁, h ▸ h₁⟩, h.symm⟩
  rw [hdiag]
  congr 1
  have hoff : (∑ x ∈ (S ×ˢ S).filter fun x => x.1 ≠ x.2,
      (z i)^2 * ((z i - z x.1)⁻¹ * (z i - z x.2)⁻¹)) =
      ∑ j ∈ S, ∑ k ∈ S.filter (fun k => k ≠ j),
        (z i)^2 * ((z i - z j)⁻¹ * (z i - z k)⁻¹) := by
    rw [Finset.sum_finset_product]
    intro p
    simp [ne_eq, eq_comm, and_assoc]
  rw [hoff]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  rw [div_eq_mul_inv, mul_inv]

end Finset
