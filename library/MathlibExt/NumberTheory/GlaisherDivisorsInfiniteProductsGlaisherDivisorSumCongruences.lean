/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.RingTheory.PowerSeries.Expand
public import MathlibExt.Combinatorics.Enumerative.Partition.Overpartition
public import MathlibExt.NumberTheory.GlaisherOverpartitionDivisors
public import MathlibExt.NumberTheory.GlaisherPartitionSigmaConvolutionModFive
public import MathlibExt.RingTheory.PowerSeries.SeriesDivisorCalculus
public import MathlibExt.RingTheory.PowerSeries.SeriesDivisorInverseConvolution
public import MathlibExt.RingTheory.PowerSeries.PowerRecursion
public import MathlibExt.RingTheory.PowerSeries.PowerRecursionZPow
public import MathlibExt.RingTheory.PowerSeries.SeriesDivisorProduct
public import MathlibExt.RingTheory.PowerSeries.SeriesDivisorPowRecursion
public import MathlibExt.NumberTheory.GlaisherDivisorsInfiniteProductsGlaisherPartitionRecurrences
public import MathlibExt.NumberTheory.GlaisherDivisorsInfiniteProductsGlaisherDivisorsSeriesDivisorRecurrences
public import MathlibExt.NumberTheory.GlaisherDivisorsInfiniteProductsSigmaTriangularShiftSumModFive

import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.NumberTheory.ModularForms.NormTrace
import MathlibExt.NumberTheory.ModularForms.Gamma0Index
import MathlibExt.NumberTheory.ModularForms.OldForms
import MathlibExt.NumberTheory.ModularForms.SturmBoundGamma0
import MathlibExt.NumberTheory.ModularForms.QParamProduct
import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionCongruence
import MathlibExt.NumberTheory.GeneralizedTau
import MathlibExt.NumberTheory.SquareRepresentationCongruences
import MathlibExt.NumberTheory.SumSquares.JacobiFourSquares
import MathlibExt.NumberTheory.TriangularRepresentationWindow

/-!
# Glaisher's congruences for divisor sums over squares and triangular numbers

This file proves `MetaMathlibExt.glaisher_divisor_sum_congruences`.
-/

open PowerSeries
open scoped ArithmeticFunction.sigma

namespace MetaMathlibExt

@[expose] public section

/-- `σ(m)` as an integer. -/
local notation "σ₁" m:max => ((σ 1 m : ℕ) : ℤ)
/-- `d_F(m) = ∑_{d ∣ m} (-1)^(d-1) d`. -/
local notation "dF" m:max => ∑ d ∈ Nat.divisors m, (-1 : ℤ) ^ (d - 1) * (d : ℤ)
/-- `σ̄₃(m) = ∑_{d ∣ m, m/d odd} d³`. -/
local notation "σbar₃" m:max => ∑ d ∈ Nat.divisors m with Odd (m / d), (d : ℤ) ^ 3
section Helpers

open Finset

private def triangle (j : ℕ) : ℕ := j * (j + 1) / 2

private lemma le_triangle (j : ℕ) : j ≤ triangle j := by
  unfold triangle
  apply (Nat.le_div_iff_mul_le (by decide)).2
  nlinarith [Nat.le_mul_self j]

private lemma triangle_fiber (n : ℕ) :
    ((Set.ncard {j : ℕ | triangle j = n} : ℕ) : ℤ) = coeff n triangularThetaSeries := by
  have h : {j : ℕ | triangle j = n} = ↑((range (n + 1)).filter (fun j ↦ triangle j = n)) := by
    ext j
    simp only [Set.mem_ofPred_eq, mem_coe, mem_filter, mem_range]
    exact ⟨fun hj ↦ ⟨by have := le_triangle j; omega, hj⟩, And.right⟩
  rw [h, Set.ncard_coe_finset, triangularThetaSeries, coeff_mk]
  rfl

private lemma triangular_mod_five (n : ℕ) (hn : 0 < n) (h₅ : ¬ 5 ∣ n) :
    (∑ j ∈ range (n + 1), σ₁ (2 * n + 1 - j * (j + 1))) ≡ 0 [ZMOD 5] := by
  classical
  have h : ¬ ∃ j : ℕ, 5 * j * (j + 1) / 2 = n := by
    rintro ⟨j, hj⟩
    rw [Nat.mul_assoc, Nat.mul_div_assoc 5 (Nat.even_mul_succ_self j).two_dvd] at hj
    exact h₅ ⟨_, hj.symm⟩
  simpa only [ite_eq_right h] using sigma_triangular_shift_sum_mod_five n hn

private lemma coeff_count_mul (s : Finset ℕ) (f : ℕ → ℕ) (w : ℤ) (A : ℤ⟦X⟧)
    (n : ℕ) (hA : coeff 0 A = 0) :
    coeff n ((∑ j ∈ s, C w * X ^ f j) * A) = ∑ j ∈ s, w * coeff (n - f j) A := by
  rw [sum_mul, map_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs with h
  · rfl
  · rw [Nat.sub_eq_zero_of_le (by omega), hA]

private lemma coeff_triangle_trunc (n m : ℕ) (hm : m ≤ n) :
    coeff m (∑ j ∈ range (n + 1), C (1 : ℤ) * X ^ triangle j) =
      coeff m triangularThetaSeries := by
  rw [map_sum]
  simp only [map_one, one_mul, coeff_X_pow, triangularThetaSeries, coeff_mk]
  have hf : (range (n + 1)).filter (fun j ↦ m = triangle j) =
      (range (m + 1)).filter (fun j ↦ triangle j = m) := by
    ext j
    simp only [mem_filter, mem_range]
    have := le_triangle j
    omega
  rw [sum_boole, hf]
  rfl

private lemma triangular_convolution (f : ℕ → ℤ) (hf : f 0 = 0) (n : ℕ) :
    coeff n (triangularThetaSeries * PowerSeries.mk f) =
      ∑ j ∈ range (n + 1), f (n - triangle j) := by
  rw [show coeff n (triangularThetaSeries * PowerSeries.mk f) =
      coeff n ((∑ j ∈ range (n + 1), C (1 : ℤ) * X ^ triangle j) * PowerSeries.mk f) by
    simp only [coeff_mul]
    exact sum_congr rfl fun p hp ↦ by rw [coeff_triangle_trunc _ _
      (by have := Finset.mem_antidiagonal.mp hp; omega)]]
  rw [coeff_count_mul _ _ _ (PowerSeries.mk f) _ (by simpa only [coeff_mk] using hf)]
  simp only [coeff_mk, one_mul]

private lemma signed_sigma_zero : (dF 0) = 0 := by simp

private lemma sigma_modEq_signed (m : ℕ) : σ₁ m ≡ dF m [ZMOD 4] := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.cast_sum]
  apply Int.ModEq.sum
  intro d hd
  have hd₀ := Nat.pos_of_mem_divisors hd
  rcases Nat.even_or_odd d with he | ho
  · obtain ⟨k, hk⟩ := he
    have hp : Odd (d - 1) := ⟨k - 1, by omega⟩
    rw [hp.neg_one_pow, neg_one_mul, Int.modEq_iff_dvd]
    exact ⟨-(k : ℤ), by omega⟩
  · obtain ⟨k, hk⟩ := ho
    have hp : Even (d - 1) := ⟨k, by omega⟩
    rw [hp.neg_one_pow, one_mul]

open Classical in
private lemma triangular_mod_four (n : ℕ) :
    (∑ j ∈ range (n + 1), σ₁ (n - triangle j)) ≡
      (if ∃ k, triangle k = n then (n : ℤ) else 0) [ZMOD 4] := by
  classical
  have hrec := (glaisher_divisors_series_divisor_recurrences n).2.2.2.2.2.2.1
  change (n : ℤ) * ((Set.ncard {j : ℕ | triangle j = n} : ℕ) : ℤ) =
    ∑ i ∈ Icc 1 n, (dF i) * ((Set.ncard {j : ℕ | triangle j = n - i} : ℕ) : ℤ) at hrec
  simp only [triangle_fiber] at hrec
  have hc : coeff n (triangularThetaSeries * PowerSeries.mk (fun m ↦ dF m)) =
      (n : ℤ) * coeff n triangularThetaSeries := by
    rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [coeff_mk]
    rw [sum_range_eq_add_Ico _ (Nat.succ_pos n), Nat.succ_eq_add_one, Ico_add_one_right_eq_Icc,
      signed_sigma_zero, zero_mul, zero_add]
    exact hrec.symm
  have ht : coeff n triangularThetaSeries = if ∃ k, triangle k = n then 1 else 0 := by
    rw [coeff_triangularThetaSeries]
    congr 1
    apply propext
    simp only [mem_image, mem_range, triangle]
    refine ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_, hk⟩⟩
    have := le_triangle k
    unfold triangle at this
    omega
  refine (Int.ModEq.sum fun j _ ↦ sigma_modEq_signed (n - triangle j)).trans ?_
  rw [← triangular_convolution (fun m ↦ dF m) signed_sigma_zero n, hc, ht]
  split_ifs <;> simp

private lemma coeff_pow_congr_of_le {A B : ℤ⟦X⟧} {n : ℕ}
    (h : ∀ m ≤ n, coeff m A = coeff m B) (k m : ℕ) (hm : m ≤ n) :
    coeff m (A ^ k) = coeff m (B ^ k) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ, coeff_mul]
    refine sum_congr rfl fun p hp ↦ ?_
    have := Finset.mem_antidiagonal.mp hp
    rw [h p.2 (by omega), ih p.1 (by omega)]

private lemma coeff_square_signed_trunc (n m : ℕ) (hm : m ≤ n) :
    coeff m (∑ j : {z : ℤ // z ∈ Icc (-(n : ℤ)) n}, X ^ (j.val.natAbs ^ 2)) =
      coeff m squareThetaSeries := by
  classical
  rw [map_sum, squareThetaSeries, coeff_mk]
  simp only [coeff_X_pow, sum_boole]
  have he : (univ.filter (fun j : {z : ℤ // z ∈ Icc (-(n : ℤ)) n} ↦
      m = j.val.natAbs ^ 2)).card =
      ((Icc (-(m : ℤ)) m).filter fun z : ℤ ↦ z ^ 2 = (m : ℤ)).card := by
    apply Finset.card_bij (fun j _ ↦ j.val)
    · intro j hj
      have h := (mem_filter.mp hj).2
      have hz : j.val ^ 2 = (m : ℤ) := by
        simpa only [Nat.cast_pow, Int.natAbs_sq] using congrArg (fun a : ℕ ↦ (a : ℤ)) h.symm
      have hp := Int.le_self_sq j.val
      have hn := Int.le_self_sq (-j.val)
      rw [neg_sq, hz] at hn
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hz⟩
    · intro j _ j' _ h
      exact Subtype.ext h
    · intro j hj
      obtain ⟨hj, hs⟩ := mem_filter.mp hj
      obtain ⟨h₁, h₂⟩ := mem_Icc.mp hj
      refine ⟨⟨j, mem_Icc.mpr ⟨by omega, by omega⟩⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      exact_mod_cast hs.symm.trans (Int.natAbs_sq j).symm
  simp only [he]

private lemma coeff_square_pow (n k : ℕ) :
    coeff n (squareThetaSeries ^ k) = (SumSquares.representationNumber k n : ℤ) := by
  classical
  let J := {z : ℤ // z ∈ Icc (-(n : ℤ)) n}
  rw [← coeff_pow_congr_of_le (fun m hm ↦ coeff_square_signed_trunc n m hm) k n le_rfl]
  rw [Fintype.sum_pow, map_sum]
  simp only [Finset.prod_pow_eq_pow_sum, coeff_X_pow, sum_boole]
  have he : {t : Fin k → J // n = ∑ i, (t i).val.natAbs ^ 2} ≃ SumSquares.solutions k n :=
    { toFun := fun t ↦ ⟨fun i ↦ (t.val i).val, by
        rw [SumSquares.mem_solutions, dotProduct]
        calc
          ∑ i, (t.val i).val * (t.val i).val =
              ∑ i, (((t.val i).val.natAbs ^ 2 : ℕ) : ℤ) := by
            exact sum_congr rfl fun i _ ↦ by rw [Nat.cast_pow, Int.natAbs_sq, pow_two]
          _ = (n : ℤ) := by rw [← Nat.cast_sum, ← t.property]⟩
      invFun := fun x ↦ ⟨fun i ↦ ⟨x.val i, by
        have hs := SumSquares.mem_solutions.mp x.property
        have hi := Finset.single_le_sum (f := fun j : Fin k ↦ x.val j ^ 2)
          (fun j _ ↦ sq_nonneg _) (mem_univ i)
        change (∑ j, x.val j * x.val j) = (n : ℤ) at hs
        simp only [pow_two] at hi
        rw [hs] at hi
        exact mem_Icc.mpr (abs_le.mp (by
          simpa only [Int.natCast_natAbs] using (Int.natAbs_le_self_sq (x.val i)).trans (by
            simpa only [pow_two] using hi)))⟩, by
        have hs := SumSquares.mem_solutions.mp x.property
        have h : (n : ℤ) = ∑ i, ((x.val i).natAbs : ℤ) ^ 2 := by
          simp only [Int.natAbs_sq]
          simpa only [dotProduct, pow_two] using hs.symm
        exact_mod_cast h⟩
      left_inv := fun x ↦ Subtype.ext (funext fun i ↦ Subtype.ext rfl)
      right_inv := fun x ↦ Subtype.ext rfl }
  have hcard := Nat.card_congr he
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
  rw [Nat.card_coe_set_eq] at hcard
  exact_mod_cast hcard

private lemma coeff_square_trunc (n m : ℕ) (hm : m ≤ n) :
    coeff m (1 + ∑ j ∈ Icc 1 n, C (2 : ℤ) * X ^ (j ^ 2)) = coeff m squareThetaSeries := by
  rw [map_add, map_sum, coeff_squareThetaSeries]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  have hf : (Icc 1 n).filter (fun j ↦ m = j ^ 2) = (Icc 1 m).filter (fun j ↦ m = j ^ 2) := by
    ext j
    simp only [mem_filter, mem_Icc]
    have := Nat.le_self_pow (by decide : 2 ≠ 0) j
    omega
  rw [← sum_filter, hf, sum_const]
  by_cases h : m = 0
  · subst m
    simp
  · simp only [coeff_one, h, ite_false, zero_add, nsmul_eq_mul]
    split_ifs with hs
    · obtain ⟨j, hj, he⟩ := mem_image.mp hs
      have hsingle : (Icc 1 m).filter (fun i ↦ m = i ^ 2) = {j} := by
        ext i
        simp only [mem_filter, mem_singleton]
        exact ⟨fun hi ↦ by nlinarith only [hi.2, he, sq_nonneg (i : ℤ), sq_nonneg (j : ℤ)],
          fun hi ↦ hi ▸ ⟨hj, he.symm⟩⟩
      simp [hsingle]
    · have he : (Icc 1 m).filter (fun j ↦ m = j ^ 2) = ∅ :=
        filter_eq_empty_iff.mpr fun j hj he ↦ hs (mem_image.mpr ⟨j, hj, he.symm⟩)
      simp [he]

private lemma square_mod_five (n : ℕ) (h₅ : ¬ 5 ∣ n) (h₄ : n % 4 = 3 ∨ n % 4 = 2) :
    (σ₁ n) + 2 * ∑ j ∈ Icc 1 n, σ₁ (n - j ^ 2) ≡ 0 [ZMOD 5] := by
  classical
  let S := squareThetaSeries
  let A := PowerSeries.mk (fun m ↦ σ₁ m)
  have hsub (j : ℕ) (hj : j ^ 2 ≤ n) : ¬ 4 ∣ n - j ^ 2 := by
    have hj₄ : j ^ 2 % 4 = 0 ∨ j ^ 2 % 4 = 1 := by
      rw [pow_two, Nat.mul_mod]
      have : j % 4 < 4 := Nat.mod_lt _ (by decide)
      interval_cases j % 4 <;> decide
    omega
  have hfour (j : ℕ) (hj : j ^ 2 ≤ n) : coeff (n - j ^ 2) (S ^ 4) =
      8 * coeff (n - j ^ 2) A := by
    have hn : 0 < n - j ^ 2 := by
      by_contra! h
      exact hsub j hj (by simp [show n - j ^ 2 = 0 by omega])
    dsimp only [S, A]
    rw [coeff_mk]
    rw [coeff_square_pow, SumSquares.representationNumber_four _ hn,
      ArithmeticFunction.sigma_one_apply]
    have hf : ((n - j ^ 2).divisors.filter fun d ↦ ¬ 4 ∣ d) = (n - j ^ 2).divisors := by
      apply filter_eq_self.mpr
      exact fun d hd h ↦ hsub j hj (h.trans (Nat.dvd_of_mem_divisors hd))
    rw [hf]
    push_cast
    ring
  have hconv : coeff n (S ^ 5) =
      8 * ((σ₁ n) + 2 * ∑ j ∈ Icc 1 n, σ₁ (n - j ^ 2)) := by
    rw [show S ^ 5 = S * S ^ 4 by ring]
    rw [show coeff n (S * S ^ 4) =
        coeff n ((1 + ∑ j ∈ Icc 1 n, C (2 : ℤ) * X ^ j ^ 2) * S ^ 4) by
      simp only [coeff_mul]
      exact sum_congr rfl fun p hp ↦ by rw [coeff_square_trunc _ _
        (by have := Finset.mem_antidiagonal.mp hp; omega)]]
    rw [add_mul, map_add, one_mul, sum_mul, map_sum]
    have hzero := hfour 0 (by simp)
    simp only [zero_pow (by decide : 2 ≠ 0), Nat.sub_zero, A, coeff_mk] at hzero
    rw [hzero, mul_add, ← mul_assoc, mul_sum]
    congr 1
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    by_cases h : j ^ 2 ≤ n
    · rw [ite_eq_left h, hfour j h]
      simp only [A, coeff_mk]
      ring
    · simp [h, Nat.sub_eq_zero_of_le (by omega : n ≤ j ^ 2)]
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let ρ : ℤ →+* ZMod 5 := Int.castRingHom _
  have hz : coeff n (map ρ (S ^ 5)) = 0 := by
    rw [map_pow, show (map ρ S) ^ 5 = expand 5 (by decide) (map ρ S) by
      simpa only [ZMod.card] using (FiniteField.PowerSeries.expand_card (map ρ S)).symm,
      coeff_expand_of_not_dvd _ _ _ h₅]
  rw [coeff_map, hconv, map_mul] at hz
  have h8 : ρ 8 ≠ 0 := by decide
  exact Int.modEq_zero_iff_dvd.mpr
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp ((mul_eq_zero.mp hz).resolve_left h8))

private lemma sigmaBar_eq (m : ℕ) :
    σbar₃ m = ((σ 3 m : ℕ) : ℤ) - if 2 ∣ m then ((σ 3 (m / 2) : ℕ) : ℤ) else 0 := by
  classical
  by_cases hm : m = 0
  · simp [hm]
  have hc (d : ℕ) (hd : d ∈ m.divisors) :
      Even (m / d) ↔ 2 * d ∣ m := by
    rw [even_iff_two_dvd, Nat.dvd_div_iff_mul_dvd (Nat.dvd_of_mem_divisors hd)]
    rw [mul_comm]
  have hsplit := Finset.sum_filter_add_sum_filter_not m.divisors
    (fun d ↦ Odd (m / d)) (fun d ↦ (d : ℤ) ^ 3)
  simp only [Nat.not_odd_iff_even] at hsplit
  have he : (∑ d ∈ m.divisors with Even (m / d), (d : ℤ) ^ 3) =
      if 2 ∣ m then ((σ 3 (m / 2) : ℕ) : ℤ) else 0 := by
    split_ifs with h
    · have hfilter : m.divisors.filter (fun d ↦ Even (m / d)) = (m / 2).divisors := by
        ext d
        rw [mem_filter, Nat.mem_divisors (m := m / 2)]
        refine ⟨fun ⟨hd, he⟩ ↦ ?_, fun hd ↦ ?_⟩
        · refine ⟨(Nat.dvd_div_iff_mul_dvd h).mpr (hc d hd |>.mp he), ?_⟩
          have := Nat.mul_div_cancel' h
          omega
        · have hd' : d ∈ m.divisors :=
            Nat.mem_divisors.mpr ⟨hd.1.trans (Nat.div_dvd_of_dvd h), hm⟩
          exact ⟨hd', (hc d hd').mpr ((Nat.dvd_div_iff_mul_dvd h).mp hd.1)⟩
      rw [hfilter, ArithmeticFunction.sigma_apply, Nat.cast_sum]
      push_cast
      rfl
    · apply sum_eq_zero
      intro d hd
      obtain ⟨hd, he⟩ := mem_filter.mp hd
      exact (h (dvd_trans (dvd_mul_right 2 d) ((hc d hd).mp he))).elim
  rw [ArithmeticFunction.sigma_apply, Nat.cast_sum]
  push_cast
  linarith

open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped MatrixGroups

open scoped Pointwise ModularForm

private lemma levelTwo_expansion (k : ℤ) (F : ModularForm 𝒮ℒ k) (d : ℕ)
    (hd : d ∣ 2) (hd₀ : d ≠ 0) :
    ∃ G : ModularForm (Gamma0 2) k,
      qExpansion 1 G = expand d hd₀ (qExpansion 1 F) := by
  let g := heckeDiagMatrix d
  have hle : (Gamma0 2 : Subgroup (GL (Fin 2) ℝ)) ≤ ConjAct.toConjAct g⁻¹ • 𝒮ℒ := by
    rintro _ ⟨γ, hγ, rfl⟩
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.toConjAct_inv, inv_inv,
      ConjAct.toConjAct_smul]
    obtain ⟨δ, _, hmat⟩ := CuspForm.exists_cocycle_rescale
      (show d * 1 ∣ 2 by simpa only [mul_one] using hd) hγ
    have heq : g * Matrix.SpecialLinearGroup.mapGL ℝ γ =
        Matrix.SpecialLinearGroup.mapGL ℝ δ * g := by
      refine Matrix.GeneralLinearGroup.ext fun i j ↦ ?_
      have hR := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ ↦ A.map (Int.castRingHom ℝ)) hmat
      simp only [Matrix.map_mul] at hR
      have hij := congrFun (congrFun hR i) j
      rw [Units.val_mul, Units.val_mul, show (g : Matrix (Fin 2) (Fin 2) ℝ) =
          !![(d : ℝ), 0; 0, 1] from val_heckeDiagMatrix hd₀,
        Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
      convert hij using 2 <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp
    exact ⟨δ, by rw [heq, mul_inv_cancel_right]⟩
  let G₀ := ModularForm.restrict hle (ModularForm.translate F g)
  let G : ModularForm (Gamma0 2) k := ((d : ℂ) ^ (k - 1))⁻¹ • G₀
  have hG (z : ℍ) : G z = F (g • z) := by
    rw [show (G : ℍ → ℂ) = ((d : ℂ) ^ (k - 1))⁻¹ • (⇑G₀ : ℍ → ℂ) from rfl,
      Pi.smul_apply, smul_eq_mul]
    simp only [G₀, ModularForm.coe_restrict, ModularForm.coe_translate]
    rw [ModularForm.slash_heckeDiagMatrix_apply k hd₀, ← mul_assoc,
      inv_mul_cancel₀ (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hd₀)), one_mul]
  refine ⟨G, ?_⟩
  let q (z : ℍ) := Function.Periodic.qParam 1 (z : ℂ)
  have hq (z : ℍ) : q (g • z) = q z ^ d := by
    simp only [q, g, coe_heckeDiagMatrix_smul hd₀, Function.Periodic.qParam, Complex.ofReal_one,
      div_one, ← Complex.exp_nat_mul]
    congr 1
    ring
  have hsum (z : ℍ) :
      HasSum (fun j ↦ coeff j (expand d hd₀ (qExpansion 1 F)) • q z ^ j) (G z) := by
    have h := UpperHalfPlane.hasSum_qExpansion one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex F one_mem_strictPeriods_SL)
      (ModularFormClass.holo F) (ModularFormClass.bdd_at_infty F) (g • z)
    rw [hG]
    have hinj : Function.Injective (d * ·) :=
      fun _ _ he ↦ Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd₀) he
    refine (hinj.hasSum_iff (fun j hj ↦ ?_)).mp ?_
    · rw [coeff_expand_of_not_dvd _ _ _ (by
        rintro ⟨m, rfl⟩
        exact hj ⟨m, rfl⟩), zero_smul]
    · change HasSum (fun m ↦ coeff m (qExpansion 1 F) • q (g • z) ^ m) (F (g • z)) at h
      simpa only [Function.comp_def, coeff_expand_mul, pow_mul, hq] using h
  ext n
  exact (ModularFormClass.qExpansion_coeff_unique (f := G) one_pos
    (by simp [strictPeriods_Gamma0]) hsum n).symm

private lemma discriminant_expansion :
    qExpansion 1 ModularForm.discriminant =
      map (Int.castRingHom ℂ) (X * pentagonalSeries ℤ ^ 24) := by
  have hmap : map (Int.castRingHom ℂ) (pentagonalSeries ℤ) = pentagonalSeries ℂ := by
    ext n
    by_cases hn : n ∈ Set.range pentagonal
    · obtain ⟨m, rfl⟩ := hn
      simp [-Int.coe_negOnePow]
    · simp [coeff_pentagonalSeries_eq_zero _ hn]
  simp only [map_mul, map_X, map_pow, hmap]
  let q (z : ℍ) := Function.Periodic.qParam 1 (z : ℂ)
  let E := pentagonalSeries ℂ
  have he (a : ℕ) (z : ℍ) :
      HasSum (fun n ↦ coeff n (E ^ a) * q z ^ n) (eulerFunction (q z) ^ a) := by
    induction a generalizing z with
    | zero =>
      simpa +contextual [coeff_one] using (hasSum_ite_eq (0 : ℕ) (1 : ℂ))
    | succ a ih =>
      simp only [pow_succ]
      exact ModularCurve.hasSum_qParam_mul 1 one_pos _ _ _ _ ih
        (fun w ↦ hasSum_eulerFunction_pentagonalSeries
          (Function.Periodic.norm_qParam_lt_one one_pos w.im_pos)) z
  have hx (z : ℍ) : HasSum (fun n ↦ coeff n (X : ℂ⟦X⟧) * q z ^ n) (q z) := by
    simpa +contextual [coeff_X] using (hasSum_ite_eq (1 : ℕ) (q z))
  ext n
  rw [← CuspForm.coe_discriminant]
  refine (ModularFormClass.qExpansion_coeff_unique (f := CuspForm.discriminant)
    (c := fun i ↦ coeff i (X * E ^ 24)) one_pos one_mem_strictPeriods_SL (fun z ↦ ?_) n).symm
  have hq := Function.Periodic.norm_qParam_lt_one (h := 1) one_pos z.im_pos
  change HasSum _ (ModularForm.discriminant z)
  rw [discriminant_eq_q_prod, ((hasProd_eulerFunction hq).pow 24).tprod_eq]
  simpa only [smul_eq_mul] using ModularCurve.hasSum_qParam_mul 1 one_pos _ _ _ _ hx (he 24) z

private lemma eisenstein_four_expansion :
    qExpansion 1 E₄ = 1 + 240 * map (Int.castRingHom ℂ)
      (PowerSeries.mk fun n ↦ ((σ 3 n : ℕ) : ℤ)) := by
  ext n
  rw [EisensteinSeries.E_qExpansion_coeff _ ⟨2, rfl⟩]
  by_cases hn : n = 0
  · subst n
    simp only [ite_true, map_add, coeff_one, coeff_ofNat_mul, coeff_map, coeff_mk]
    norm_num
  · norm_num [hn, show bernoulli 4 = -1 / 30 by decide +kernel]

-- After clearing the eta quotient's denominator and cubing, both sides have weight 24.
-- The Sturm bound at level two reduces their equality to degrees at most six.
private lemma triangular_eight_of_initial_coefficients (B : ℤ⟦X⟧)
    (hsmall : ∀ n ≤ 2, coeff n B = coeff n (triangularThetaSeries ^ 8))
    (hB : X * B = (PowerSeries.mk fun n ↦ ((σ 3 n : ℕ) : ℤ)) -
      expand 2 two_ne_zero (PowerSeries.mk fun n ↦ ((σ 3 n : ℕ) : ℤ))) :
    B = triangularThetaSeries ^ 8 := by
  let ρ := Int.castRingHom ℂ
  let T := triangularThetaSeries
  let P := pentagonalSeries ℤ
  let D := (X : ℤ⟦X⟧) * P ^ 24
  have hGauss : T * P = (expand 2 two_ne_zero P) ^ 2 :=
    triangularThetaSeries_mul_pentagonal
  have hD : (X * T ^ 8) ^ 3 * D = (expand 2 two_ne_zero D) ^ 2 := by
    simp only [D, map_mul, expand_X, map_pow]
    calc
      (X * T ^ 8) ^ 3 * (X * P ^ 24) = X ^ 4 * (T * P) ^ 24 := by ring
      _ = (X ^ 2 * expand 2 two_ne_zero P ^ 24) ^ 2 := by rw [hGauss]; ring
  have hlocal (n : ℕ) (hn : n ≤ 6) :
      coeff n ((X * B) ^ 3 * D) = coeff n ((expand 2 two_ne_zero D) ^ 2) := by
    rw [← hD]
    dsimp only [D]
    rw [show (X * B) ^ 3 * (X * P ^ 24) = X ^ 4 * (B ^ 3 * P ^ 24) by ring,
      show (X * T ^ 8) ^ 3 * (X * P ^ 24) = X ^ 4 * ((T ^ 8) ^ 3 * P ^ 24) by ring]
    simp only [coeff_X_pow_mul']
    split_ifs with h
    · simp only [coeff_mul]
      refine sum_congr rfl fun p hp ↦ ?_
      have := Finset.mem_antidiagonal.mp hp
      rw [coeff_pow_congr_of_le hsmall 3 p.1 (by omega)]
    · rfl
  obtain ⟨E₁, hE₁⟩ := levelTwo_expansion 4 E₄ 1 (by decide) (by decide)
  obtain ⟨E₂, hE₂⟩ := levelTwo_expansion 4 E₄ 2 (by decide) (by decide)
  let Δ := ModularFormClass.modularForm CuspForm.discriminant
  obtain ⟨D₁, hD₁⟩ := levelTwo_expansion 12 Δ 1 (by decide) (by decide)
  obtain ⟨D₂, hD₂⟩ := levelTwo_expansion 12 Δ 2 (by decide) (by decide)
  have hp : (1 : ℝ) ∈ (Gamma0 2 : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    simp [strictPeriods_Gamma0]
  let E : ModularForm (Gamma0 2) 4 := (240 : ℂ)⁻¹ • (E₁ - E₂)
  have hE : qExpansion 1 E = map ρ (X * B) := by
    have hs : qExpansion 1 (⇑E₁ - ⇑E₂) = (240 : ℂ) • map ρ (X * B) := by
      rw [ModularForm.qExpansion_sub one_pos hp E₁ E₂,
        hE₁, hE₂, expand_one_apply, eisenstein_four_expansion, hB, map_sub,
        map_add, map_one, map_mul, map_ofNat, ← map_expand]
      rw [smul_eq_C_mul, map_ofNat]
      ring
    change qExpansion 1 ((240 : ℂ)⁻¹ • (⇑(E₁ - E₂) : ℍ → ℂ)) = _
    rw [ModularForm.qExpansion_smul one_pos hp (240 : ℂ)⁻¹ (E₁ - E₂),
      FunLike.coe_sub, hs, smul_smul]
    norm_num
  let F₁ : ModularForm (Gamma0 2) 24 := ModularForm.mcast (by norm_num) ((E.pow 3).mul D₁)
  let F₂ : ModularForm (Gamma0 2) 24 := ModularForm.mcast (by norm_num) (D₂.mul D₂)
  let F : ModularForm (Gamma0 2) 24 := F₁ - F₂
  have hF : qExpansion 1 F =
      map ρ (((X * B) ^ 3 * D) - (expand 2 two_ne_zero D) ^ 2) := by
    change qExpansion 1 (⇑F₁ - ⇑F₂) = _
    rw [ModularForm.qExpansion_sub one_pos hp F₁ F₂]
    dsimp only [F₁, F₂]
    simp only [ModularForm.qExpansion_mcast]
    rw [ModularForm.qExpansion_mul one_pos hp,
      ModularForm.qExpansion_mul one_pos hp, ModularForm.qExpansion_pow one_pos hp,
      hE, hD₁, hD₂]
    change (map ρ (X * B)) ^ 3 * expand 1 one_ne_zero (qExpansion 1 ModularForm.discriminant) -
      expand 2 two_ne_zero (qExpansion 1 ModularForm.discriminant) *
        expand 2 two_ne_zero (qExpansion 1 ModularForm.discriminant) = _
    rw [discriminant_expansion, expand_one_apply, ← map_expand]
    simp only [D, P, ρ, map_sub, map_mul, map_pow, pow_two]
  have hzero : F = 0 := by
    apply ModularForm.sturm_bound_Gamma0 2
    intro n hn
    rw [ModularCurve.Gamma0_index, ArithmeticFunction.dedekindPsi_prime Nat.prime_two] at hn
    have hn' : n ≤ 6 := by simpa using hn
    rw [hF, coeff_map, map_sub, hlocal n hn', sub_self, map_zero]
  have hz : (((X * B) ^ 3 * D) - (expand 2 two_ne_zero D) ^ 2) = 0 := by
    apply PowerSeries.map_injective ρ Int.cast_injective
    rw [← hF, hzero, map_zero]
    exact UpperHalfPlane.qExpansion_zero 1
  have hpne : P ≠ 0 := isUnit_pentagonalSeries_int.ne_zero
  have hcancel : (X : ℤ⟦X⟧) ^ 4 * P ^ 24 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hpne)
  have hc : B ^ 3 = (T ^ 8) ^ 3 := by
    apply mul_right_cancel₀ hcancel
    calc
      B ^ 3 * (X ^ 4 * P ^ 24) = (X * B) ^ 3 * D := by dsimp [D]; ring
      _ = (X * T ^ 8) ^ 3 * D := (sub_eq_zero.mp hz).trans hD.symm
      _ = (T ^ 8) ^ 3 * (X ^ 4 * P ^ 24) := by dsimp [D]; ring
  have ht₀ : constantCoeff (T ^ 8) = 1 := by
    rw [map_pow, ← coeff_zero_eq_constantCoeff_apply, coeff_triangularThetaSeries_small.1, one_pow]
  have hb₀ : constantCoeff B = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hsmall 0 (by decide),
      coeff_zero_eq_constantCoeff_apply, ht₀]
  have hfactor : (B - T ^ 8) * (B ^ 2 + B * T ^ 8 + (T ^ 8) ^ 2) = 0 := by
    linear_combination hc
  refine sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right fun h ↦ ?_)
  have hz₀ := congrArg constantCoeff h
  norm_num [hb₀, ht₀] at hz₀

private lemma triangular_eight_coeff (n : ℕ) :
    coeff n (triangularThetaSeries ^ 8) = σbar₃ (n + 1) := by
  classical
  let B := PowerSeries.mk fun m ↦ σbar₃ (m + 1)
  have hsmall : ∀ m ≤ 2, coeff m B = coeff m (triangularThetaSeries ^ 8) := by
    intro m hm
    have hT := coeff_triangularThetaSeries_small
    have hs : ∀ j ≤ 2, coeff j (1 + X : ℤ⟦X⟧) = coeff j triangularThetaSeries := by
      intro j hj
      interval_cases j <;> norm_num [hT.1, hT.2.1, hT.2.2.1, coeff_one, coeff_X]
    rw [← coeff_pow_congr_of_le hs 8 m hm, add_comm (1 : ℤ⟦X⟧) X, add_pow]
    simp only [one_pow, mul_one, map_sum, coeff_mul_natCast, coeff_X_pow, B, coeff_mk]
    interval_cases m <;> decide +kernel
  have hB : X * B = (PowerSeries.mk fun m ↦ ((σ 3 m : ℕ) : ℤ)) -
      expand 2 two_ne_zero (PowerSeries.mk fun m ↦ ((σ 3 m : ℕ) : ℤ)) := by
    ext m
    cases m with
    | zero => simp
    | succ m => simp only [coeff_succ_X_mul, B, coeff_mk, map_sub, coeff_expand, sigmaBar_eq]
  rw [← triangular_eight_of_initial_coefficients B hsmall hB, coeff_mk]

private lemma triangular_mod_nine (n : ℕ) (hc : Nat.Coprime n 3) :
    (∑ j ∈ range (n + 2), σbar₃ (n + 1 - triangle j)) ≡ 0 [ZMOD 9] := by
  classical
  let T := triangularThetaSeries
  have hB : (PowerSeries.mk fun m ↦ σbar₃ m) = X * T ^ 8 := by
    ext m
    cases m with
    | zero => simp
    | succ m => simp only [coeff_mk, coeff_succ_X_mul, T, triangular_eight_coeff]
  have hsum := triangular_convolution (fun m ↦ σbar₃ m) (by simp) (n + 1)
  rw [← hsum, hB, show T * (X * T ^ 8) = X * T ^ 9 by ring, coeff_succ_X_mul]
  have hn : n ≠ 0 := by
    rintro rfl
    exact (by decide : ¬ Nat.Coprime 0 3) hc
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h := congrArg (coeff k) (PowerSeries.derivative_pow (R := ℤ) T 9)
  rw [coeff_derivative] at h
  have hd : (9 : ℤ) ∣ ((k + 1 : ℕ) : ℤ) * coeff (k + 1) (T ^ 9) := by
    refine ⟨coeff k (T ^ 8 * PowerSeries.derivative T), ?_⟩
    rw [mul_assoc, coeff_natCast_mul] at h
    simpa only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_add, Nat.cast_one,
      mul_comm (↑k + 1 : ℤ)] using h
  have hp : Nat.Coprime 9 (k + 1) := by
    simpa using hc.symm.pow_left 2
  have hnat : 9 ∣ (k + 1) * (coeff (k + 1) (T ^ 9)).natAbs := by
    have ha := Int.natAbs_dvd_natAbs.mpr hd
    rw [Int.natAbs_mul, Int.natAbs_natCast, show (9 : ℤ).natAbs = 9 from rfl] at ha
    exact ha
  exact Int.modEq_zero_iff_dvd.mpr
    (Int.natAbs_dvd_natAbs.mp (hp.dvd_of_dvd_mul_left hnat))

end Helpers

open Classical in
/-- **Glaisher's congruences for divisor sums over squares and triangular numbers.** Let
$n \ge 1$ be a natural number. Write $\sigma(m)$ for the sum of the positive divisors of $m$
and $\bar\sigma_3(m) = \sum_{d \mid m,\ m/d \text{ odd}} d^3$, and set
$\sigma(m) = \bar\sigma_3(m) = 0$ for every integer $m \le 0$. Then the following hold. If
$5 \nmid n$, then $\sum_{j=0}^{n} \sigma(2n+1-j(j+1)) \equiv 0 \pmod 5$. The sum
$\sum_{j=0}^{n} \sigma(n-j(j+1)/2)$ is congruent modulo $4$ to $n$ if $n = k(k+1)/2$ for some
natural number $k$, and to $0$ otherwise. If $5 \nmid n$ and $n \equiv 2$ or $3 \pmod 4$, then
$\sigma(n) + 2\sum_{j=1}^{n} \sigma(n-j^2) \equiv 0 \pmod 5$. If $n$ is coprime to $3$, then
$\sum_{j=0}^{n+1} \bar\sigma_3(n+1-j(j+1)/2) \equiv 0 \pmod 9$.

Source: Hartosh Singh Bal and Gaurav Bhatnagar, *Glaisher's Divisors and Infinite
Products*, Journal of Integer Sequences 27 (2024), Article 24.1.6, Theorem 20
(`jis-2024-24.1.6-thm-20`). -/
public theorem glaisher_divisor_sum_congruences (n : ℕ) (hn : 0 < n) :
    (¬ 5 ∣ n → ∑ j ∈ Finset.range (n + 1), σ₁ (2 * n + 1 - j * (j + 1)) ≡ 0 [ZMOD 5]) ∧
    ∑ j ∈ Finset.range (n + 1), σ₁ (n - j * (j + 1) / 2) ≡
      (if ∃ k : ℕ, k * (k + 1) / 2 = n then (n : ℤ) else 0) [ZMOD 4] ∧
    (¬ 5 ∣ n → (n % 4 = 3 ∨ n % 4 = 2) →
      (σ₁ n) + 2 * ∑ j ∈ Finset.Icc 1 n, σ₁ (n - j ^ 2) ≡ 0 [ZMOD 5]) ∧
    (Nat.Coprime n 3 →
      ∑ j ∈ Finset.range (n + 2), σbar₃ (n + 1 - j * (j + 1) / 2) ≡ 0 [ZMOD 9])
    := by
  refine ⟨fun h ↦ triangular_mod_five n hn h, triangular_mod_four n,
    fun h₅ h₄ ↦ square_mod_five n h₅ h₄, ?_⟩
  intro h
  exact triangular_mod_nine n h


end

end MetaMathlibExt
