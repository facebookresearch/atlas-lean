/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PartitionCongruences.EtaEdges
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.Tactic

/-!
# From the eta tables to a congruence subgroup

Assume `0 < p ≤ N`, `1 < N`, and `table p N r = true`.
Follow a word in the generators of the modular group, keeping a product
of verified matrices on the left and a representative on the right.
If the word belongs to `Γ₀(N)`, its final representative is the identity.
-/

open Matrix ModularGroup CongruenceSubgroup
open scoped MatrixGroups

namespace MathlibExt.PartitionCongruences.Eta

private def firstRep (i : ℕ) : SL(2, ℤ) :=
  ⟨!![0, -1; 1, (i : ℤ)], by simp [det_fin_two]⟩

private def secondRep (p i : ℕ) : SL(2, ℤ) :=
  ⟨!![1, 0; ((p * i : ℕ) : ℤ), 1], by simp [det_fin_two]⟩

private def Rep (p N : ℕ) (γ : SL(2, ℤ)) : Prop :=
  (∃ i < N, γ = firstRep i) ∨ ∃ i < N / p, γ = secondRep p i

variable {p N r : ℕ}

private theorem initial (hp : 0 < p) (hN : p ≤ N) : Rep p N 1 := by
  refine Or.inr ⟨0, Nat.div_pos hN hp, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [secondRep]

private theorem terminal (hN : 1 < N) {γ : SL(2, ℤ)}
    (hγ : Rep p N γ) (hc : γ ∈ Gamma0 N) : γ = 1 := by
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hc
  rcases hγ with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · change (N : ℤ) ∣ 1 at hc
    have := Int.le_of_dvd one_pos hc
    omega
  · change (N : ℤ) ∣ ((p * i : ℕ) : ℤ) at hc
    have hlt : p * i < N := by
      have hp : p ≠ 0 := by rintro rfl; simp at hi
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hi (Nat.pos_of_ne_zero hp))
        (Nat.mul_div_le N p)
    have hz := Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.mp hc) hlt
    ext a b
    fin_cases a <;> fin_cases b <;> simp [secondRep, hz]

private theorem step {γ : SL(2, ℤ)}
    (h : edge p N r (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) = true) :
    ∃ δ, Rep p N δ ∧
      valid N r ((γ * δ⁻¹) 0 0) ((γ * δ⁻¹) 0 1) ((γ * δ⁻¹) 1 0) ((γ * δ⁻¹) 1 1) = true := by
  simp only [edge, Bool.or_eq_true, List.any_eq_true, List.mem_range] at h
  rcases h with ⟨i, hi, ok⟩ | ⟨i, hi, ok⟩
  · refine ⟨firstRep i, Or.inl ⟨i, hi, rfl⟩, ?_⟩
    change (fun B : Matrix (Fin 2) (Fin 2) ℤ ↦ valid N r (B 0 0) (B 0 1) (B 1 0) (B 1 1))
      (γ.val * adjugate (firstRep i).val) = true
    simpa [firstRep, adjugate_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg] using ok
  · refine ⟨secondRep p i, Or.inr ⟨i, hi, rfl⟩, ?_⟩
    change (fun B : Matrix (Fin 2) (Fin 2) ℤ ↦ valid N r (B 0 0) (B 0 1) (B 1 0) (B 1 1))
      (γ.val * adjugate (secondRep p i).val) = true
    simpa [secondRep, adjugate_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg, mul_assoc] using ok

private theorem outgoing (ht : table p N r = true) {γ : SL(2, ℤ)} (hγ : Rep p N γ)
    {g : SL(2, ℤ)} (hg : g ∈ ({S, T, S⁻¹, T⁻¹} : Set SL(2, ℤ))) :
    edge p N r ((γ * g) 0 0) ((γ * g) 0 1) ((γ * g) 1 0) ((γ * g) 1 1) = true := by
  simp only [table, Bool.and_eq_true, List.all_eq_true, List.mem_range] at ht
  have hv : vertex p N r (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) = true := by
    rcases hγ with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ht.1 i hi
    · exact ht.2 i hi
  simp only [vertex, Bool.and_eq_true] at hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · simpa [SpecialLinearGroup.coe_mul, coe_S, Matrix.mul_apply,
      Fin.sum_univ_two] using hv.1.2
  · simpa [SpecialLinearGroup.coe_mul, coe_T, Matrix.mul_apply,
      Fin.sum_univ_two] using hv.1.1.1
  · simpa [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, coe_S, adjugate_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two] using hv.2
  · simpa [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, coe_T, adjugate_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg, add_comm] using hv.1.1.2

/-- Every matrix passing the integer test is in the congruence subgroup
of the indicated level. -/
public theorem valid_mem {γ : SL(2, ℤ)}
    (h : valid N r (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) = true) :
    γ ∈ Gamma0 N := by
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold valid at h
  split at h
  · contradiction
  · rename_i hc
    simp only [bne_iff_ne, ne_eq, not_not] at hc
    exact Int.dvd_of_emod_eq_zero hc

/-- If the table for `0 < p ≤ N`, `1 < N` and exponent `r` passes, every
identity-containing multiplicatively closed predicate on integral
determinant-one matrices that holds for all matrices passing `valid N r`
holds throughout `Γ₀(N)`. -/
public theorem of_table (hp : 0 < p) (hpN : p ≤ N) (hN : 1 < N)
    (ht : table p N r = true) (P : SL(2, ℤ) → Prop)
    (one : P 1) (mul : ∀ g h, P g → P h → P (g * h))
    (test : ∀ g : SL(2, ℤ), valid N r (g 0 0) (g 0 1) (g 1 0) (g 1 1) = true → P g)
    (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 N) : P γ := by
  let Q (g : SL(2, ℤ)) := ∃ δ, Rep p N δ ∧ g * δ⁻¹ ∈ Gamma0 N ∧ P (g * δ⁻¹)
  have advance (x y : SL(2, ℤ)) (hx : Q x) (hy : y ∈ ({S, T, S⁻¹, T⁻¹} : Set SL(2, ℤ))) :
      Q (x * y) := by
    obtain ⟨v, hv, h1, h2⟩ := hx
    obtain ⟨w, hw, good⟩ := step (γ := v * y) (outgoing ht hv hy)
    refine ⟨w, hw, ?_⟩
    rw [show x * y * w⁻¹ = x * v⁻¹ * (v * y * w⁻¹) by group]
    exact ⟨(Gamma0 N).mul_mem h1 (valid_mem (γ := v * y * w⁻¹) good), mul _ _ h2 (test _ good)⟩
  have all (g : SL(2, ℤ)) : Q g := by
    have hg : g ∈ Subgroup.closure ({S, T} : Set SL(2, ℤ)) := by
      rw [SpecialLinearGroup.SL2Z_generators]
      exact Subgroup.mem_top _
    induction hg using Subgroup.closure_induction_right with
    | one => exact ⟨1, initial hp hpN, by simp, by simpa using one⟩
    | mul_right x _ y hy ih =>
      apply advance x y ih
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
      tauto
    | mul_inv_cancel x _ y hy ih =>
      apply advance x y⁻¹ ih
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
      rcases hy with rfl | rfl <;> tauto
  obtain ⟨v, hv, h, h'⟩ := all γ
  have hv' : v ∈ Gamma0 N := by
    simpa using (Gamma0 N).inv_mem ((Gamma0 N).mul_mem ((Gamma0 N).inv_mem hγ) h)
  simpa [terminal hN hv hv'] using h'

end MathlibExt.PartitionCongruences.Eta
