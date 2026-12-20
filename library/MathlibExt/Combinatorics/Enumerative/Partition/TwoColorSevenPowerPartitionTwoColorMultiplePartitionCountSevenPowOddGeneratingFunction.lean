/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicVal.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.Topology.Instances.Rat
public import MathlibExt.Combinatorics.Enumerative.Partition.TwoColorSevenPowerPartition
public import
  MathlibExt.Combinatorics.Enumerative.Partition.TwoColorSevenPowerPartitionSevenPowDvdGarvanYEven

import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
import MathlibExt.Combinatorics.Enumerative.Partition.RamanujanPartitionCongruence
import MathlibExt.Combinatorics.Enumerative.PentagonalNumber
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.ComputeDegree

/-!
# Generating functions for two-color partitions on progressions with ratio a power of seven

The theorem `MetaMathlibExt.twoColorMultiplePartitionCount_seven_pow_odd_generatingFunction`
gives the generating functions on the specified progressions when the second color is restricted
to multiples of an odd power of seven.

Source: D. S. Gireesh, C. Shivashankar, and B. Hemanthkumar, *On 2-Color Partitions in Which
the Parts of One Color Are Restricted to Multiples of 7^k*, INTEGERS 26 (2026), Article A94,
Theorem 2.
-/

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

@[expose] public section

private noncomputable def euler (R : Type*) [CommRing R] [TopologicalSpace R] (k : ℕ) : R⟦X⟧ :=
  ∏' n : ℕ, (1 - X ^ (k * (n + 1)))

section Euler

variable {K : Type*} [Field K] [TopologicalSpace K] [T2Space K]

omit [T2Space K] in
private theorem hasProd_mappedEuler (k : ℕ) (hk : k ≠ 0) :
    HasProd (fun n : ℕ => (1 : K⟦X⟧) - X ^ (k * (n + 1)))
      (PowerSeries.map (Int.castRingHom K) (qEulerProduct k)) := by
  have hcont : Continuous (PowerSeries.map (Int.castRingHom K)) := by
    rw [continuous_iff_continuousAt]
    intro F
    rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
    intro n
    simp only [coeff_map]
    exact ((continuous_of_discreteTopology : Continuous (Int.castRingHom K : ℤ → K)).comp
      (WithPiTopology.continuous_coeff ℤ n)).tendsto F
  simpa [Function.comp_def] using
    (hasProd_qEulerProduct k hk).map (PowerSeries.map (Int.castRingHom K)) hcont

private theorem euler_eq_map (k : ℕ) (hk : k ≠ 0) :
    euler K k = PowerSeries.map (Int.castRingHom K) (qEulerProduct k) :=
  (hasProd_mappedEuler k hk).tprod_eq

private theorem euler_const (k : ℕ) (hk : k ≠ 0) : constantCoeff (euler K k) = 1 := by
  rw [euler_eq_map k hk, ← coeff_zero_eq_constantCoeff, coeff_map,
    coeff_zero_eq_constantCoeff,
    constantCoeff_qEulerProduct (Nat.one_le_iff_ne_zero.mpr hk), map_one]

private theorem expand_euler (p k : ℕ) (hp : p ≠ 0) (hk : k ≠ 0) :
    expand p hp (euler K k) = euler K (p * k) := by
  rw [euler_eq_map k hk, euler_eq_map (p * k) (mul_ne_zero hp hk),
    ← map_expand, expand_qEulerProduct p k hp hk]

private theorem partitionSeries_eq_inv :
    PowerSeries.mk (fun n => (partitionFunction n : K)) = (euler K 1)⁻¹ := by
  apply (eq_inv_iff_mul_eq_one (by simp [euler_const 1 one_ne_zero])).mpr
  rw [euler_eq_map 1 one_ne_zero, qEulerProduct_one]
  have h := congrArg (PowerSeries.map (Int.castRingHom K))
    mk_partitionFunction_mul_pentagonalSeries
  rw [map_mul, map_one] at h
  convert h using 2
  ext n
  simp [coeff_map]

private theorem inv_euler_expand (p k : ℕ) (hp : p ≠ 0) (hk : k ≠ 0) :
    expand p hp ((euler K k)⁻¹) = (euler K (p * k))⁻¹ := by
  apply (eq_inv_iff_mul_eq_one (by simp [euler_const _ (mul_ne_zero hp hk)])).mpr
  rw [← expand_euler p k hp hk, ← map_mul,
    PowerSeries.inv_mul_cancel _ (by simp [euler_const _ hk]), map_one]

private theorem twoColor_series (l : ℕ) (hl : l ≠ 0) :
    PowerSeries.mk (fun n => (twoColorMultiplePartitionCount l n : K)) =
      (euler K 1)⁻¹ * (euler K l)⁻¹ := by
  rw [← mul_one l, ← inv_euler_expand l 1 hl one_ne_zero, ← partitionSeries_eq_inv]
  simp only [mul_one]
  ext n
  simp only [twoColorMultiplePartitionCount, Nat.cast_sum, Nat.cast_mul, coeff_mk, coeff_mul]
  let g (j : ℕ) := (n - l * j, l * j)
  refine Finset.sum_of_injOn g ?_ ?_ ?_ ?_
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hl) (congrArg Prod.snd h)
  · intro j hj
    have h := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hl)).mp
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    exact Finset.mem_antidiagonal.mpr (Nat.sub_add_cancel (by simpa [mul_comm] using h))
  · intro ab hab hout
    rw [coeff_expand]
    split_ifs with hdiv
    · obtain ⟨j, hj⟩ := hdiv
      have hs := Finset.mem_antidiagonal.mp hab
      exfalso
      apply hout
      refine ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), Prod.ext ?_ hj.symm⟩
      · apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hl)).mpr
        rw [mul_comm, ← hj]
        omega
      · change n - l * j = ab.1
        rw [← hj]
        omega
    · rw [mul_zero]
  · intro j _
    simp only [g, coeff_expand_mul, coeff_mk, partitionFunction]

end Euler

section Extraction

variable {R : Type*} [CommRing R]

private noncomputable def extract (p r : ℕ) : R⟦X⟧ →+ R⟦X⟧ where
  toFun F := PowerSeries.mk fun n => coeff (p * n + r) F
  map_zero' := by ext n; simp
  map_add' F G := by ext n; simp

private theorem coeff_extract (p r n : ℕ) (F : R⟦X⟧) :
    coeff n (extract p r F) = coeff (p * n + r) F := by
  change coeff n (PowerSeries.mk fun m => coeff (p * m + r) F) = _
  rw [coeff_mk]

private theorem extract_mul_expand (p : ℕ) (hp : p ≠ 0) (F G : R⟦X⟧) :
    extract p 0 (F * expand p hp G) = extract p 0 F * G := by
  ext n
  simp only [coeff_extract, Nat.add_zero, coeff_mul]
  let g (ab : ℕ × ℕ) := (p * ab.1, p * ab.2)
  symm
  apply Finset.sum_of_injOn g ?_ ?_ ?_ ?_
  · intro a _ b _ h
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp) (congrArg Prod.fst h))
      (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp) (congrArg Prod.snd h))
  · intro ab hab
    exact Finset.mem_antidiagonal.mpr (by
      change p * ab.1 + p * ab.2 = p * n
      rw [← Nat.mul_add, Finset.mem_antidiagonal.mp hab])
  · intro ab hab hout
    rw [coeff_expand]
    split_ifs with hdiv
    · obtain ⟨b, hb⟩ := hdiv
      have hs := Finset.mem_antidiagonal.mp hab
      have hbn : b ≤ n := by
        apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hp)
        omega
      exfalso
      apply hout
      refine ⟨(n - b, b), Finset.mem_antidiagonal.mpr (Nat.sub_add_cancel hbn), ?_⟩
      exact Prod.ext (by simp only [g, Nat.mul_sub_left_distrib]; omega) hb.symm
    · rw [mul_zero]
  · intro ab _
    simp [g, coeff_expand_mul]

private theorem extract_shift (p r : ℕ) (hr : r < p) (F : R⟦X⟧) :
    extract p 0 (X ^ (p - r) * F) = X * extract p r F := by
  ext n
  cases n with
  | zero =>
    simp [coeff_extract, coeff_X_pow_mul', show p - r ≠ 0 by omega]
  | succ n =>
    rw [coeff_extract, Nat.add_zero, coeff_X_pow_mul', ite_eq_left (by
      rw [Nat.mul_succ]
      omega), ← pow_one (X : R⟦X⟧), coeff_X_pow_mul, coeff_extract]
    congr 2
    rw [Nat.mul_succ]
    omega

end Extraction

private theorem matrix_zero (i j : ℕ) (h : 7 * j < 2 * i ∨ 2 * i < j) :
    garvanM i j = 0 := by
  induction i using Nat.strong_induction_on generalizing j with
  | ind i ih =>
    by_cases hi : i < 8
    · rcases h with h | h
      · have hj : j < 2 := by omega
        interval_cases i <;> interval_cases j <;> first | omega | decide
      · have hj : j ≠ 0 := by omega
        interval_cases i <;> simp only [garvanM, garvanMTable, hj, or_false] <;>
          first
          | rfl
          | exact List.getD_eq_default _ _ (by simp; omega)
    · obtain ⟨a, rfl⟩ : ∃ a, i = a + 8 := ⟨i - 8, by omega⟩
      rcases j with _ | _ | _ | j
      · rfl
      · rfl
      · rfl
      rw [garvanM_rec]
      have zero (b c : ℕ) (hb : b < a + 8)
          (hlo : 7 * c + 2 * (a + 8) ≤ 7 * (j + 3) + 2 * b)
          (hhi : 2 * b + (j + 3) ≤ 2 * (a + 8) + c) : garvanM b c = 0 :=
        ih b hb c (by omega)
      simp only [zero (a + 5) (j + 2) (by omega) (by omega) (by omega),
        zero (a + 6) (j + 2) (by omega) (by omega) (by omega),
        zero (a + 7) (j + 2) (by omega) (by omega) (by omega),
        zero (a + 1) (j + 1) (by omega) (by omega) (by omega),
        zero (a + 2) (j + 1) (by omega) (by omega) (by omega),
        zero (a + 3) (j + 1) (by omega) (by omega) (by omega),
        zero (a + 4) (j + 1) (by omega) (by omega) (by omega),
        zero (a + 5) (j + 1) (by omega) (by omega) (by omega),
        zero (a + 6) (j + 1) (by omega) (by omega) (by omega),
        zero (a + 7) (j + 1) (by omega) (by omega) (by omega),
        mul_zero, add_zero]

private theorem vector_step_support {N : ℕ} {a : ℕ → ℕ}
    (ha : ∀ i, N < 2 * i + 1 → a i = 0) (d : ℕ) (hd : d ≤ 1)
    (j : ℕ) (hj : 7 * N < 2 * j + 1) :
    ∑ i ∈ Icc 1 N, a i * garvanM (4 * i + d) (i + j) = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases hi : N < 2 * i + 1
  · rw [ha i hi, zero_mul]
  · rw [matrix_zero _ _ (Or.inr (by omega)), mul_zero]

private theorem x_support (n i : ℕ) (hn : 1 ≤ n) (hi : 7 ^ n < 2 * i + 1) :
    garvanX n i = 0 := by
  obtain ⟨a, rfl⟩ : ∃ a, n = a + 1 := ⟨n - 1, by omega⟩
  induction a generalizing i with
  | zero =>
    have hi₁ : i ≠ 1 := by norm_num at hi; omega
    have hi₂ : i ≠ 2 := by norm_num at hi; omega
    simp [garvanX, hi₁, hi₂]
  | succ a ih =>
    rw [garvanX]
    rw [pow_succ, mul_comm] at hi
    split_ifs
    · simpa using vector_step_support (fun j hj => ih j (by omega) hj) 0 (by omega) i hi
    · exact vector_step_support (fun j hj => ih j (by omega) hj) 1 (by omega) i hi

private theorem y_support (k b i : ℕ) (hk : 1 ≤ k) (hi : 7 ^ (2 * k + b - 1) < 2 * i + 1) :
    garvanYOdd k (b + 1) i = 0 := by
  induction b generalizing i with
  | zero => exact (garvanYOdd_one k i).trans (x_support _ i (by omega) hi)
  | succ b ih =>
    rw [garvanYOdd]
    have he : 2 * k + (b + 1) - 1 = (2 * k + b - 1) + 1 := by omega
    rw [he, pow_succ, mul_comm] at hi
    exact vector_step_support (fun j hj => ih j hj) 1 (by omega) i hi

section Progressions

variable {K : Type*} [Field K] [TopologicalSpace K] [T2Space K]

local notation "f₁" => euler K 1
local notation "f₇" => euler K 7
local notation "f₄₉" => euler K 49
local notation "E" => expand 7 (by decide : (7 : ℕ) ≠ 0)
local notation "U" => extract 7 0

private noncomputable def etaRatio : K⟦X⟧ := X ^ 2 * f₄₉ * f₁⁻¹

private noncomputable def garvanParameter : K⟦X⟧ := X * (f₇ * f₁⁻¹) ^ 4

private noncomputable def basis (i : ℕ) : K⟦X⟧ :=
  X ^ (i - 1) * (f₇ * f₁⁻¹) ^ (4 * i)

local notation "ξ" => etaRatio (K := K)
local notation "z" => garvanParameter (K := K)
local notation "B" => basis (K := K)

private theorem euler_inv_cancel (n : ℕ) (hn : n ≠ 0) :
    euler K n * (euler K n)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [euler_const n hn])

private theorem z_ne_zero : z ≠ 0 := by
  unfold garvanParameter
  refine mul_ne_zero X_ne_zero (pow_ne_zero _ (mul_ne_zero ?_ ?_))
  · exact (mul_ne_zero_iff.mp (euler_inv_cancel (K := K) 7 (by decide) ▸ one_ne_zero)).1
  · exact (mul_ne_zero_iff.mp (euler_inv_cancel (K := K) 1 one_ne_zero ▸ one_ne_zero)).2

private theorem expand_first : E f₁ = f₇ := by
  simpa using expand_euler (K := K) 7 1 (by decide) one_ne_zero

private theorem expand_seventh : E f₇ = f₄₉ := expand_euler 7 7 (by decide) (by decide)

omit [TopologicalSpace K] [T2Space K] in
private theorem extract_mul_expand' {p r : ℕ} (hr : r < p) (F G : K⟦X⟧) :
    extract p r (F * expand p (by omega : p ≠ 0) G) = extract p r F * G := by
  apply X_pow_mul_injective (k := 1)
  simp only [pow_one]
  rw [← extract_shift p r hr, ← mul_assoc, extract_mul_expand, extract_shift p r hr, mul_assoc]

omit [TopologicalSpace K] [T2Space K] in
private theorem extract_natCast_mul (p r a : ℕ) (F : K⟦X⟧) :
    extract p r ((a : K⟦X⟧) * F) = (a : K⟦X⟧) * extract p r F := by
  ext n
  simp only [coeff_extract, coeff_natCast_mul]

omit [T2Space K] in
private theorem basis_mul_X (i : ℕ) (hi : 1 ≤ i) : X * B i = z ^ i := by
  unfold basis garvanParameter
  rw [mul_pow X, ← pow_mul, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hi]

private theorem basis_expand (i : ℕ) (hi : 1 ≤ i) :
    (X * B i) * E (z ^ i) = ξ ^ (4 * i) := by
  rw [basis_mul_X i hi, map_pow, ← mul_pow]
  unfold garvanParameter etaRatio
  have h : E ((euler K 1)⁻¹) = f₇⁻¹ := by
    simpa using inv_euler_expand (K := K) 7 1 (by decide) one_ne_zero
  simp only [map_mul, map_pow, expand_X, expand_seventh, h]
  rw [pow_mul (X ^ 2 * f₄₉ * f₁⁻¹)]
  congr 1
  calc
    _ = X ^ 8 * ((f₇ * f₇⁻¹) * (f₄₉ * f₁⁻¹)) ^ 4 := by ring
    _ = (X ^ 2 * f₄₉ * f₁⁻¹) ^ 4 := by rw [euler_inv_cancel 7 (by decide), one_mul]; ring

omit [T2Space K] in
private theorem finite_rows (i d N : ℕ) (hi : 1 ≤ i) (hd : d ≤ 1) (hN : 2 * i + 1 ≤ N) :
    ∑ j ∈ Icc 1 (2 * (4 * i + d)), (garvanM (4 * i + d) j : K⟦X⟧) * z ^ j =
      z ^ i * ∑ j ∈ Icc 1 (7 * N), (garvanM (4 * i + d) (i + j) : K⟦X⟧) * z ^ j := by
  rw [mul_sum]
  let L := 7 * i + 2 * d
  have hs : Icc 1 L ⊆ Icc 1 (7 * N) := Icc_subset_Icc_right (by dsimp [L]; omega)
  rw [← sum_subset hs (fun j hj hj' => by
    rw [mem_Icc] at hj hj'
    rw [matrix_zero _ _ (Or.inr (by dsimp [L] at hj'; omega))]
    simp)]
  symm
  refine sum_of_injOn (i + ·) (fun _ _ _ _ h => Nat.add_left_cancel h) ?_ ?_ ?_
  · intro j hj
    have hj' := mem_Icc.mp hj
    apply mem_Icc.mpr
    change 1 ≤ i + j ∧ i + j ≤ 2 * (4 * i + d)
    dsimp [L] at hj'
    omega
  · intro j hj hj'
    rw [mem_Icc] at hj
    have hji : j ≤ i := by
      by_contra! h
      exact hj' ⟨j - i, mem_Icc.mpr (by dsimp [L]; omega), Nat.add_sub_of_le (by omega)⟩
    rw [matrix_zero _ _ (Or.inl (by omega))]
    simp
  · intro j _
    rw [pow_add]
    ring

private theorem matrix_transition (M : ∀ (i : ℕ), 1 ≤ i →
      U (ξ ^ i) = ∑ j ∈ Icc 1 (2 * i), (garvanM i j : K⟦X⟧) * z ^ j)
    (i N : ℕ) (hi : 1 ≤ i) (hN : 2 * i + 1 ≤ N) :
    (extract 7 6 (B i * f₇⁻¹) =
        ∑ j ∈ Icc 1 (7 * N), (garvanM (4 * i) (i + j) : K⟦X⟧) * (B j * f₁⁻¹)) ∧
    (extract 7 4 (B i * f₁⁻¹) =
        ∑ j ∈ Icc 1 (7 * N), (garvanM (4 * i + 1) (i + j) : K⟦X⟧) * (B j * f₇⁻¹)) := by
  have hz : z ^ i ≠ 0 := pow_ne_zero _ z_ne_zero
  have cancel (l : ℕ) (hl : l ≠ 0) (F G : K⟦X⟧)
      (h : X * F * (z ^ i * euler K l) = z ^ i * G) :
      X * F = G * (euler K l)⁻¹ := by
    apply mul_right_cancel₀ hz
    calc
      X * F * z ^ i = (X * F * (z ^ i * euler K l)) * (euler K l)⁻¹ := by
        symm
        calc
          _ = (X * F * z ^ i) * (euler K l * (euler K l)⁻¹) := by ring
          _ = _ := by rw [euler_inv_cancel l hl, mul_one]
      _ = G * (euler K l)⁻¹ * z ^ i := by rw [h]; ring
  have cancel_shift (l d : ℕ) (F : K⟦X⟧)
      (h : X * F = (∑ j ∈ Icc 1 (7 * N),
        (garvanM (4 * i + d) (i + j) : K⟦X⟧) * z ^ j) * (euler K l)⁻¹) :
      F = ∑ j ∈ Icc 1 (7 * N),
        (garvanM (4 * i + d) (i + j) : K⟦X⟧) * (B j * (euler K l)⁻¹) := by
    apply mul_left_cancel₀ X_ne_zero
    rw [h, mul_sum, sum_mul]
    apply sum_congr rfl
    intro j hj
    rw [← basis_mul_X j (mem_Icc.mp hj).1]
    ring
  constructor
  · apply cancel_shift 1 0
    apply cancel 1 one_ne_zero
    rw [← extract_shift 7 6 (by decide), ← extract_mul_expand 7 (by decide)]
    have h : X * (B i * f₇⁻¹) * E (z ^ i * f₁) = ξ ^ (4 * i) := by
      rw [map_mul, expand_first, ← basis_expand i hi]
      calc
        _ = (X * B i) * E (z ^ i) * (f₇ * f₇⁻¹) := by ring
        _ = _ := by rw [euler_inv_cancel 7 (by decide), mul_one]
    rw [show 7 - 6 = 1 by decide, pow_one, h, M _ (by omega)]
    simpa using finite_rows (K := K) i 0 N hi (by decide) hN
  · apply cancel_shift 7 1
    apply cancel 7 (by decide)
    rw [← extract_shift 7 4 (by decide), ← extract_mul_expand 7 (by decide)]
    have h : X ^ 3 * (B i * f₁⁻¹) * E (z ^ i * f₇) = ξ ^ (4 * i + 1) := by
      rw [map_mul, expand_seventh, pow_succ ξ, ← basis_expand i hi]
      unfold etaRatio
      ring
    rw [show 7 - 4 = 3 by decide, h, M _ (by omega)]
    exact finite_rows i 1 N hi (by decide) hN

private theorem matrix_transition_both (M : ∀ (i : ℕ), 1 ≤ i →
      U (ξ ^ i) = ∑ j ∈ Icc 1 (2 * i), (garvanM i j : K⟦X⟧) * z ^ j)
    (i N : ℕ) (hi : 1 ≤ i) (hN : 2 * i + 1 ≤ N) :
    extract 7 4 (B i * f₁⁻¹ * f₇⁻¹) =
      ∑ j ∈ Icc 1 (7 * N), (garvanM (4 * i + 1) (i + j) : K⟦X⟧) *
        (B j * f₁⁻¹ * f₇⁻¹) := by
  have h : E (f₁⁻¹) = f₇⁻¹ := by
    simpa using inv_euler_expand (K := K) 7 1 (by decide) one_ne_zero
  rw [← h, extract_mul_expand' (by decide), (matrix_transition M i N hi hN).2, sum_mul]
  simp only [h]
  apply sum_congr rfl
  intro j _
  ring

omit [TopologicalSpace K] [T2Space K] in
private theorem extract_extract (p r q s : ℕ) (F : K⟦X⟧) :
    extract p r (extract q s F) = extract (q * p) (q * r + s) F := by
  ext n
  simp only [coeff_extract, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

omit [TopologicalSpace K] [T2Space K] in
private theorem extract_vector (N r d : ℕ) (a : ℕ → ℕ) (F G : ℕ → K⟦X⟧)
    (ha : ∀ i, N < 2 * i + 1 → a i = 0)
    (h : ∀ i, 1 ≤ i → 2 * i + 1 ≤ N →
      extract 7 r (F i) = ∑ j ∈ Icc 1 (7 * N), (garvanM (4 * i + d) (i + j) : K⟦X⟧) * G j) :
    extract 7 r (∑ i ∈ Icc 1 N, (a i : K⟦X⟧) * F i) =
      ∑ j ∈ Icc 1 (7 * N), ((∑ i ∈ Icc 1 N, a i * garvanM (4 * i + d) (i + j) : ℕ) :
        K⟦X⟧) * G j := by
  rw [map_sum]
  simp_rw [extract_natCast_mul, Nat.cast_sum, Nat.cast_mul, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  by_cases hb : N < 2 * i + 1
  · simp [ha i hb]
  · rw [h i (mem_Icc.mp hi).1 (by omega), mul_sum]
    apply sum_congr rfl
    intro j _
    rw [mul_assoc]

private def ordinaryOffset (s : ℕ) : ℕ :=
  ((if s % 2 = 1 then 17 else 23) * 7 ^ s + 1) / 24

private theorem ordinaryOffset_step (s : ℕ) :
    ordinaryOffset (s + 1) = 7 ^ s * (if s % 2 = 1 then 6 else 4) + ordinaryOffset s := by
  unfold ordinaryOffset
  rw [pow_succ]
  by_cases h : s % 2 = 1
  · have h' : (s + 1) % 2 ≠ 1 := by omega
    simp only [h, h', ite_true, ite_false]
    omega
  · have h' : (s + 1) % 2 = 1 := by omega
    simp only [h, h', ite_true, ite_false]
    omega

-- With the matrix expansion, extracting the next residue advances the ordinary partition vector.
private theorem ordinary_progressions (M : ∀ (i : ℕ), 1 ≤ i →
      U (ξ ^ i) = ∑ j ∈ Icc 1 (2 * i), (garvanM i j : K⟦X⟧) * z ^ j)
    (s : ℕ) (hs : 1 ≤ s) :
    extract (7 ^ s) (ordinaryOffset s) f₁⁻¹ =
      ∑ i ∈ Icc 1 (7 ^ s), (garvanX s i : K⟦X⟧) *
        (B i * (if s % 2 = 1 then f₇⁻¹ else f₁⁻¹)) := by
  obtain ⟨a, rfl⟩ : ∃ a, s = a + 1 := ⟨s - 1, by omega⟩
  induction a with
  | zero =>
    change extract 7 5 f₁⁻¹ = ∑ j ∈ Icc 1 7, (garvanX 1 j : K⟦X⟧) * (B j * f₇⁻¹)
    have hx : U (X ^ 2 * f₁⁻¹) * f₇ = U ξ := by
      rw [← extract_mul_expand 7 (by decide), expand_seventh]
      unfold etaRatio
      ring_nf
    have hu := M 1 (by decide)
    rw [pow_one] at hu
    rw [hu] at hx
    apply mul_left_cancel₀ X_ne_zero
    have h : X * extract 7 5 f₁⁻¹ = (∑ j ∈ Icc 1 2, (garvanM 1 j : K⟦X⟧) * z ^ j) * f₇⁻¹ := by
      rw [← extract_shift 7 5 (by decide), ← hx, mul_assoc, euler_inv_cancel 7 (by decide), mul_one]
    rw [h, sum_mul, mul_sum]
    have hsub : Icc 1 2 ⊆ Icc 1 7 := Icc_subset_Icc_right (by decide)
    rw [← sum_subset hsub (fun j hj hj' => by
      have h₁ : j ≠ 1 := fun e => hj' (e ▸ (by decide : 1 ∈ Icc 1 2))
      have h₂ : j ≠ 2 := fun e => hj' (e ▸ (by decide : 2 ∈ Icc 1 2))
      simp [garvanX, h₁, h₂])]
    apply sum_congr rfl
    intro j hj
    rw [← basis_mul_X j (mem_Icc.mp hj).1]
    have hentry : garvanM 1 j = garvanX 1 j := by
      obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
      interval_cases j <;> decide
    rw [hentry]
    ring
  | succ a ih =>
    have recurrence (i : ℕ) : garvanX (a + 1 + 1) i =
        ∑ j ∈ Icc 1 (7 ^ (a + 1)), garvanX (a + 1) j *
          (if (a + 1) % 2 = 1 then garvanM (4 * j) (j + i)
            else garvanM (4 * j + 1) (j + i)) := by rw [garvanX]
    rw [ordinaryOffset_step, pow_succ, ← extract_extract, ih (by omega)]
    simp_rw [recurrence]
    by_cases h : (a + 1) % 2 = 1
    · have h' : (a + 1 + 1) % 2 ≠ 1 := by omega
      simp only [h, h', ite_true, ite_false]
      simpa only [Nat.add_zero, mul_comm 7] using
        extract_vector (7 ^ (a + 1)) 6 0 (garvanX (a + 1)) _ _
          (fun i hi => x_support _ _ (by omega) hi)
          (fun i hi hN => by simpa using (matrix_transition M i _ hi hN).1)
    · have h' : (a + 1 + 1) % 2 = 1 := by omega
      simp only [h, h', ite_true, ite_false]
      simpa only [mul_comm 7] using
        extract_vector (7 ^ (a + 1)) 4 1 (garvanX (a + 1)) _ _
          (fun i hi => x_support _ _ (by omega) hi)
          (fun i hi hN => (matrix_transition M i _ hi hN).2)

private theorem odd_progressions (M : ∀ (i : ℕ), 1 ≤ i →
      U (ξ ^ i) = ∑ j ∈ Icc 1 (2 * i), (garvanM i j : K⟦X⟧) * z ^ j)
    (k b : ℕ) (hk : 1 ≤ k) :
    extract (7 ^ (2 * k + b - 1)) ((16 * 7 ^ (2 * k + b - 1) + 7 ^ (2 * k - 1) + 1) / 24)
      (PowerSeries.mk fun n => (twoColorMultiplePartitionCount (7 ^ (2 * k - 1)) n : K)) =
      ∑ j ∈ Icc 1 (7 ^ (2 * k + b - 1)), (garvanYOdd k (b + 1) j : K⟦X⟧) *
        (B j * f₁⁻¹ * f₇⁻¹) := by
  induction b with
  | zero =>
    let s := 2 * k - 1
    have hs : 1 ≤ s := by dsimp [s]; omega
    have ho : s % 2 = 1 := by dsimp [s]; omega
    have hN : 7 ^ s ≠ 0 := pow_ne_zero _ (by decide)
    have hR : (16 * 7 ^ s + 7 ^ s + 1) / 24 = ordinaryOffset s := by
      simp only [ordinaryOffset, ho, ite_true]
      omega
    have hr : ordinaryOffset s < 7 ^ s := by
      have hp : 1 < 7 ^ s := one_lt_pow₀ (by decide) (by omega)
      simp only [ordinaryOffset, ho, ite_true]
      omega
    simp only [Nat.add_zero]
    change extract (7 ^ s) _ (PowerSeries.mk _) = _
    rw [hR, twoColor_series _ hN, ← mul_one (7 ^ s), ← inv_euler_expand (7 ^ s) 1 hN one_ne_zero]
    simp only [mul_one]
    rw [extract_mul_expand' hr, ordinary_progressions M s hs, sum_mul]
    apply sum_congr rfl
    intro j _
    rw [garvanYOdd_one, ho, ite_eq_left rfl]
    ring
  | succ b ih =>
    have he : 2 * k + (b + 1) - 1 = (2 * k + b - 1) + 1 := by omega
    have hr : (16 * (7 ^ (2 * k + b - 1) * 7) + 7 ^ (2 * k - 1) + 1) / 24 =
        7 ^ (2 * k + b - 1) * 4 + (16 * 7 ^ (2 * k + b - 1) + 7 ^ (2 * k - 1) + 1) / 24 := by
      omega
    have recurrence (j : ℕ) : garvanYOdd k (b + 1 + 1) j =
        ∑ i ∈ Icc 1 (7 ^ (2 * k + b - 1)),
          garvanYOdd k (b + 1) i * garvanM (4 * i + 1) (i + j) := by rw [garvanYOdd]
    rw [he, pow_succ, hr, ← extract_extract, ih]
    simp_rw [recurrence]
    simpa only [mul_comm 7] using extract_vector _ 4 1 _ _ _
      (fun i hi => y_support k b i hk hi) (fun i hi hN => matrix_transition_both M i _ hi hN)

end Progressions

section Dissection

variable {R : Type*} [CommRing R]

private noncomputable def residue (r : ℕ) : R⟦X⟧ →+ R⟦X⟧ where
  toFun F := PowerSeries.mk fun n => if n % 7 = r % 7 then coeff n F else 0
  map_zero' := by ext n; simp
  map_add' F G := by ext n; by_cases h : n % 7 = r % 7 <;> simp [h]

private theorem coeff_residue (r n : ℕ) (F : R⟦X⟧) :
    coeff n (residue r F) = if n % 7 = r % 7 then coeff n F else 0 := by
  change coeff n (PowerSeries.mk fun j => if j % 7 = r % 7 then coeff j F else 0) = _
  exact coeff_mk _ _

private def SupportedIn (r : ℕ) (F : R⟦X⟧) : Prop :=
  ∀ n, n % 7 ≠ r % 7 → coeff n F = 0

private theorem supported_residue (r : ℕ) (F : R⟦X⟧) : SupportedIn r (residue r F) :=
  fun n hn => by simp [coeff_residue, hn]

private theorem SupportedIn.add {r : ℕ} {F G : R⟦X⟧}
    (hf : SupportedIn r F) (hg : SupportedIn r G) : SupportedIn r (F + G) :=
  fun n hn => by simp [hf n hn, hg n hn]

private theorem SupportedIn.neg {r : ℕ} {F : R⟦X⟧} (hf : SupportedIn r F) :
    SupportedIn r (-F) := fun n hn => by simp [hf n hn]

private theorem SupportedIn.mul {r s : ℕ} {F G : R⟦X⟧}
    (hf : SupportedIn r F) (hg : SupportedIn s G) : SupportedIn (r + s) (F * G) := by
  intro n hn
  rw [coeff_mul]
  exact sum_eq_zero fun ab hab => by
    by_cases h : ab.1 % 7 = r % 7
    · have hs := mem_antidiagonal.mp hab
      have h' : ab.2 % 7 ≠ s % 7 := by omega
      rw [hg _ h', mul_zero]
    · rw [hf _ h, zero_mul]

private theorem SupportedIn.cast_mul {r : ℕ} {F : R⟦X⟧} (hf : SupportedIn r F) (a : ℕ) :
    SupportedIn r ((a : R⟦X⟧) * F) := fun n hn => by
  rw [coeff_natCast_mul, hf n hn, mul_zero]

private theorem residue_of_supported {r s : ℕ} {F : R⟦X⟧} (hf : SupportedIn s F) :
    residue r F = if r % 7 = s % 7 then F else 0 := by
  ext n
  by_cases h : n % 7 = s % 7
  · by_cases hs : r % 7 = s % 7 <;> simp [coeff_residue, h, hs, eq_comm]
  · rw [coeff_residue, hf n h]
    split_ifs <;> simp [hf n h]

end Dissection

private theorem natCast_seven_iff (n r : ℕ) (hr : r < 7) :
    (n : ZMod 7) = (r : ZMod 7) ↔ n % 7 = r := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr]

private theorem pentagonal_mod_seven (j : ℤ) :
    ((pentagonal j) % 7 = 0 ∨ (pentagonal j) % 7 = 1 ∨ (pentagonal j) % 7 = 2 ∨
      (pentagonal j) % 7 = 5) ∧ ((pentagonal j) % 7 = 2 ↔ j % 7 = 6) := by
  have h := congrArg (Int.castRingHom (ZMod 7)) (two_mul_natCast_pentagonal j)
  change ((2 * (pentagonal j : ℤ) : ℤ) : ZMod 7) = ((j * (3 * j - 1) : ℤ) : ZMod 7) at h
  push_cast at h
  have table : ∀ n t : ZMod 7, 2 * n = t * (3 * t - 1) →
      (n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 5) ∧ (n = 2 ↔ t = 6) := by decide
  have hi : (j : ZMod 7) = ((6 : ℤ) : ZMod 7) ↔ j % 7 = 6 := by
    rw [ZMod.intCast_eq_intCast_iff']
    rfl
  rw [← natCast_seven_iff _ 0 (by decide), ← natCast_seven_iff _ 1 (by decide),
    ← natCast_seven_iff _ 2 (by decide), ← natCast_seven_iff _ 5 (by decide), ← hi]
  exact table (pentagonal j) j h

private theorem pentagonal_septuple (j : ℤ) : pentagonal (7 * j - 1) = 49 * pentagonal j + 2 := by
  have h₀ := two_mul_natCast_pentagonal (7 * j - 1)
  have h₁ := two_mul_natCast_pentagonal j
  exact_mod_cast (show (pentagonal (7 * j - 1) : ℤ) = 49 * (pentagonal j : ℤ) + 2 by
    linarith only [h₀, h₁])

private theorem pentagonal_septuple_sign (j : ℤ) :
    ((7 * j - 1).negOnePow : ℤ) = -(j.negOnePow : ℤ) := by
  have ho : Odd (2 * (3 * j) - 1) := ⟨3 * j - 1, by ring⟩
  have h : 7 * j - 1 = j + (2 * (3 * j) - 1) := by ring
  rw [h, Int.negOnePow_add, Int.negOnePow_odd _ ho]
  simp

private theorem pentagonal_component_two :
    residue 2 (pentagonalSeries ℤ) = -(X ^ 2 * expand 49 (by decide) (pentagonalSeries ℤ)) := by
  ext n
  simp only [coeff_residue, map_neg, coeff_X_pow_mul', coeff_expand]
  by_cases hn : n % 7 = 2
  · have h₂ : 2 ≤ n := by omega
    simp only [show 2 % 7 = 2 by decide, hn, ite_true, h₂]
    by_cases hp : n ∈ Set.range pentagonal
    · obtain ⟨j, rfl⟩ := hp
      have hj := (pentagonal_mod_seven j).2.mp hn
      obtain ⟨l, rfl⟩ : ∃ l : ℤ, j = 7 * l - 1 := ⟨(j + 1) / 7, by omega⟩
      rw [coeff_pentagonalSeries_pentagonal, pentagonal_septuple]
      have hd : 49 ∣ 49 * pentagonal l + 2 - 2 := ⟨pentagonal l, by omega⟩
      rw [ite_eq_left hd, show (49 * pentagonal l + 2 - 2) / 49 = pentagonal l by omega,
        coeff_pentagonalSeries_pentagonal, pentagonal_septuple_sign]
      push_cast
      rfl
    · rw [coeff_pentagonalSeries_eq_zero _ hp]
      split_ifs with hd
      · have hq : (n - 2) / 49 ∉ Set.range pentagonal := by
          rintro ⟨l, hl⟩
          apply hp
          exact ⟨7 * l - 1, by rw [pentagonal_septuple, hl]; omega⟩
        rw [coeff_pentagonalSeries_eq_zero _ hq, neg_zero]
      · simp
  · have hd : ¬ 49 ∣ n - 2 ∨ ¬ 2 ≤ n := by omega
    rcases hd with hd | hd <;> simp [hn, hd]

private theorem triangle_mod_seven (j : ℕ) :
    (((j + 1).choose 2) % 7 = 0 ∨ ((j + 1).choose 2) % 7 = 1 ∨
      ((j + 1).choose 2) % 7 = 3 ∨ ((j + 1).choose 2) % 7 = 6) ∧
      (((j + 1).choose 2) % 7 = 6 ↔ j % 7 = 3) := by
  have h := congrArg (Nat.castRingHom (ZMod 7)) (two_mul_choose_two_succ j)
  push_cast at h
  have table : ∀ n t : ZMod 7, 2 * n = t * (t + 1) →
      (n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 6) ∧ (n = 6 ↔ t = 3) := by decide
  rw [← natCast_seven_iff _ 0 (by decide), ← natCast_seven_iff _ 1 (by decide),
    ← natCast_seven_iff _ 3 (by decide), ← natCast_seven_iff _ 6 (by decide),
    ← natCast_seven_iff j 3 (by decide)]
  exact table ((j + 1).choose 2) j h

private theorem triangle_septuple (j : ℕ) :
    (7 * j + 3 + 1).choose 2 = 49 * (j + 1).choose 2 + 6 := by
  have h₀ := two_mul_choose_two_succ (7 * j + 3)
  have h₁ := two_mul_choose_two_succ j
  nlinarith only [h₀, h₁]

private theorem jacobi_component_six :
    residue 6 jacobiCubeSeries = -(7 * (X ^ 6 * expand 49 (by decide) jacobiCubeSeries)) := by
  ext n
  simp only [coeff_residue, map_neg, coeff_ofNat_mul, coeff_X_pow_mul', coeff_expand]
  by_cases hn : n % 7 = 6
  · have h₆ : 6 ≤ n := by omega
    simp only [show 6 % 7 = 6 by decide, hn, ite_true, h₆]
    by_cases hp : ∃ j : ℕ, (j + 1).choose 2 = n
    · obtain ⟨j, rfl⟩ := hp
      have hj := (triangle_mod_seven j).2.mp hn
      obtain ⟨l, rfl⟩ : ∃ l : ℕ, j = 7 * l + 3 := ⟨j / 7, by omega⟩
      rw [coeff_jacobiCubeSeries_triangle, triangle_septuple]
      have hd : 49 ∣ 49 * (l + 1).choose 2 + 6 - 6 := ⟨(l + 1).choose 2, by omega⟩
      rw [ite_eq_left hd, show (49 * (l + 1).choose 2 + 6 - 6) / 49 =
        (l + 1).choose 2 by omega, coeff_jacobiCubeSeries_triangle, pow_add, pow_mul]
      norm_num
      ring
    · rw [coeff_jacobiCubeSeries_eq_zero (not_exists.mp hp)]
      split_ifs with hd
      · have hq : ¬ ∃ j : ℕ, (j + 1).choose 2 = (n - 6) / 49 := by
          rintro ⟨l, hl⟩
          exact hp ⟨7 * l + 3, by rw [triangle_septuple, hl]; omega⟩
        rw [coeff_jacobiCubeSeries_eq_zero (not_exists.mp hq), mul_zero, neg_zero]
      · simp
  · have hd : ¬ 49 ∣ n - 6 ∨ ¬ 6 ≤ n := by omega
    rcases hd with hd | hd <;> simp [hn, hd]

section Septic

local notation "S" => ℂ⟦X⟧
local notation "f₁" => euler ℂ 1
local notation "f₇" => euler ℂ 7
local notation "f₄₉" => euler ℂ 49

private theorem coeff_euler_one (n : ℕ) :
    coeff n f₁ = (coeff (R := ℤ) n (pentagonalSeries ℤ) : ℂ) := by
  rw [euler_eq_map 1 one_ne_zero, qEulerProduct_one, coeff_map]
  rfl

private theorem residue_map {R K : Type*} [CommRing R] [CommRing K]
    (g : R →+* K) (r : ℕ) (F : R⟦X⟧) :
    residue r (PowerSeries.map g F) = PowerSeries.map g (residue r F) := by
  ext n
  simp only [coeff_residue, coeff_map]
  split_ifs <;> simp

private theorem special_component : residue 2 f₁ = -(X ^ 2 * f₄₉) := by
  rw [euler_eq_map 1 one_ne_zero, qEulerProduct_one, residue_map, pentagonal_component_two]
  rw [map_neg, map_mul, map_pow, map_X, map_expand, ← qEulerProduct_one,
    ← euler_eq_map 1 one_ne_zero, expand_euler 49 1 (by decide) one_ne_zero, mul_one]

private theorem euler_cube :
    f₁ ^ 3 = PowerSeries.map (Int.castRingHom ℂ) jacobiCubeSeries := by
  rw [euler_eq_map 1 one_ne_zero, qEulerProduct_one, ← map_pow, pentagonalSeries_pow_three]

private theorem special_cube_component : residue 6 (f₁ ^ 3) = -(7 * (X ^ 2 * f₄₉) ^ 3) := by
  rw [euler_cube, residue_map, jacobi_component_six, map_neg, map_mul, map_ofNat, map_mul,
    map_pow, map_X, map_expand, ← euler_cube, map_pow,
    expand_euler 49 1 (by decide) one_ne_zero, mul_one, mul_pow, ← pow_mul]

private theorem cube_component_zero (r : ℕ) (hr : r % 7 ∈ ({2, 4, 5} : Finset ℕ)) :
    residue r (f₁ ^ 3) = 0 := by
  rw [euler_cube, residue_map]
  suffices residue r jacobiCubeSeries = 0 by rw [this, map_zero]
  ext n
  rw [coeff_residue, map_zero]
  split_ifs with h <;> try rfl
  apply coeff_jacobiCubeSeries_eq_zero
  intro j hj
  have hmod := (triangle_mod_seven j).1
  rw [hj, h] at hmod
  simp only [mem_insert, mem_singleton] at hr
  omega

set_option maxHeartbeats 950000 in
-- Normalize the seven homogeneous components of the cube.
private theorem septic_components :
    let a := residue 0 f₁
    let b := residue 1 f₁
    let c := residue 5 f₁
    let d := (X : S) ^ 2 * f₄₉
    f₁ = a + b + c - d ∧ a * b * c = -d ^ 3 ∧
      a * b ^ 2 + d ^ 2 * c = d * a ^ 2 ∧
      b * c ^ 2 + d ^ 2 * a = d * b ^ 2 ∧
      c * a ^ 2 + d ^ 2 * b = d * c ^ 2 := by
  intro a b c d
  have ha : SupportedIn 0 a := supported_residue _ _
  have hb : SupportedIn 1 b := supported_residue _ _
  have hc : SupportedIn 5 c := supported_residue _ _
  have hd : SupportedIn 2 d := by
    simpa only [special_component, neg_neg] using (supported_residue 2 f₁).neg
  have hsum : f₁ = a + b + c - d := by
    have h : a + b + c + residue 2 f₁ = a + b + c - d := by rw [special_component, sub_eq_add_neg]
    rw [← h]
    ext n
    simp only [map_add, a, b, c, coeff_residue]
    by_cases h : coeff n f₁ = 0
    · simp [h]
    · have hp : n ∈ Set.range pentagonal := by
        by_contra h'
        exact h (by rw [coeff_euler_one, coeff_pentagonalSeries_eq_zero _ h', Int.cast_zero])
      obtain ⟨j, rfl⟩ := hp
      rcases (pentagonal_mod_seven j).1 with h₀ | h₁ | h₂ | h₅ <;>
        norm_num [*]
  let g₀ := a ^ 3 + 3 * (b ^ 2 * c) - 6 * (d * a * c)
  let g₁ := c ^ 3 + 3 * (a ^ 2 * b) - 6 * (d * b * c)
  let g₂ := 3 * (d ^ 2 * c) + 3 * (a * b ^ 2) - 3 * (d * a ^ 2)
  let g₃ := b ^ 3 + 3 * (a * c ^ 2) - 6 * (d * a * b)
  let g₄ := 3 * (b * c ^ 2) + 3 * (d ^ 2 * a) - 3 * (d * b ^ 2)
  let g₅ := 3 * (a ^ 2 * c) + 3 * (d ^ 2 * b) - 3 * (d * c ^ 2)
  let g₆ := -(d ^ 3) + 6 * (a * b * c)
  have hcub : f₁ ^ 3 = g₀ + g₁ + g₂ + g₃ + g₄ + g₅ + g₆ := by
    conv_lhs => rw [hsum]
    dsimp [g₀, g₁, g₂, g₃, g₄, g₅, g₆]
    ring
  have hg₀ : SupportedIn 0 g₀ := by
    simp only [g₀, pow_succ', pow_zero, mul_one, sub_eq_add_neg]
    exact ((ha.mul (ha.mul ha)).add
      (((hb.mul hb).mul hc).cast_mul 3)).add (((hd.mul ha).mul hc).cast_mul 6).neg
  have hg₁ : SupportedIn 1 g₁ := by
    simp only [g₁, pow_succ', pow_zero, mul_one, sub_eq_add_neg]
    exact ((hc.mul (hc.mul hc)).add
      (((ha.mul ha).mul hb).cast_mul 3)).add (((hd.mul hb).mul hc).cast_mul 6).neg
  have hg₂ : SupportedIn 2 g₂ := by
    simp only [g₂, pow_succ', pow_zero, mul_one, sub_eq_add_neg]
    exact ((((hd.mul hd).mul hc).cast_mul 3).add
      ((ha.mul (hb.mul hb)).cast_mul 3)).add ((hd.mul (ha.mul ha)).cast_mul 3).neg
  have hg₃ : SupportedIn 3 g₃ := by
    simp only [g₃, pow_succ', pow_zero, mul_one, sub_eq_add_neg]
    exact ((hb.mul (hb.mul hb)).add
      ((ha.mul (hc.mul hc)).cast_mul 3)).add (((hd.mul ha).mul hb).cast_mul 6).neg
  have hg₄ : SupportedIn 4 g₄ := by
    simp only [g₄, pow_succ', pow_zero, mul_one, sub_eq_add_neg]
    exact (((hb.mul (hc.mul hc)).cast_mul 3).add
      (((hd.mul hd).mul ha).cast_mul 3)).add ((hd.mul (hb.mul hb)).cast_mul 3).neg
  have hg₅ : SupportedIn 5 g₅ := by
    simp only [g₅, pow_succ', pow_zero, mul_one, sub_eq_add_neg]
    exact ((((ha.mul ha).mul hc).cast_mul 3).add
      (((hd.mul hd).mul hb).cast_mul 3)).add ((hd.mul (hc.mul hc)).cast_mul 3).neg
  have hg₆ : SupportedIn 6 g₆ := by
    simp only [g₆, pow_succ', pow_zero, mul_one]
    exact (hd.mul (hd.mul hd)).neg.add (((ha.mul hb).mul hc).cast_mul 6)
  have h₂ := cube_component_zero 2 (by decide)
  have h₄ := cube_component_zero 4 (by decide)
  have h₅ := cube_component_zero 5 (by decide)
  have h₆ := special_cube_component
  rw [hcub] at h₂ h₄ h₅ h₆
  simp only [map_add, residue_of_supported hg₀, residue_of_supported hg₁,
    residue_of_supported hg₂, residue_of_supported hg₃, residue_of_supported hg₄,
    residue_of_supported hg₅, residue_of_supported hg₆] at h₂ h₄ h₅ h₆
  norm_num at h₂ h₄ h₅ h₆
  have hcancel (n : ℕ) (hn : (n : ℂ) ≠ 0) (A B : S) (h : (n : S) * A = (n : S) * B) :
      A = B := mul_left_cancel₀ (fun he => hn (by
        simpa using congrArg (constantCoeff (R := ℂ)) he)) h
  refine ⟨hsum, ?_, ?_, ?_, ?_⟩
  · apply hcancel 6 (by norm_num)
    change (6 : S) * _ = (6 : S) * _
    dsimp [g₆] at h₆
    linear_combination h₆
  · apply hcancel 3 (by norm_num)
    change (3 : S) * _ = (3 : S) * _
    dsimp [g₂] at h₂
    linear_combination h₂
  · apply hcancel 3 (by norm_num)
    change (3 : S) * _ = (3 : S) * _
    dsimp [g₄] at h₄
    linear_combination h₄
  · apply hcancel 3 (by norm_num)
    change (3 : S) * _ = (3 : S) * _
    dsimp [g₅] at h₅
    linear_combination h₅

private noncomputable def seventhRoot : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 7)

local notation "ζ" => seventhRoot

private theorem seventhRoot_primitive : IsPrimitiveRoot ζ 7 :=
  Complex.isPrimitiveRoot_exp 7 (by decide)

private theorem seventhRoot_pow_mod (n : ℕ) : ζ ^ n = ζ ^ (n % 7) := by
  conv_lhs => rw [← Nat.mod_add_div n 7, pow_add, pow_mul, seventhRoot_primitive.pow_eq_one,
    one_pow, mul_one]

private theorem rescale_supported (j r : ℕ) (F : S) (h : SupportedIn r F) :
    rescale (ζ ^ j) F = C (ζ ^ (j * r)) * F := by
  ext n
  rw [coeff_rescale, coeff_C_mul]
  by_cases hn : n % 7 = r % 7
  · rw [← pow_mul]
    congr 1
    rw [seventhRoot_pow_mod (j * n), seventhRoot_pow_mod (j * r)]
    rw [Nat.mul_mod j n, Nat.mul_mod j r, hn]
  · simp [h n hn]

private theorem continuous_rescale (c : ℂ) : Continuous (rescale c : S → S) := by
  rw [continuous_iff_continuousAt]
  intro F
  rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  simpa only [coeff_rescale] using
    (tendsto_const_nhds.mul ((WithPiTopology.continuous_coeff ℂ n).tendsto F) :
      Filter.Tendsto (fun G : S => c ^ n * coeff n G) (nhds F) (nhds (c ^ n * coeff n F)))

private theorem complexEuler_hasProd (k : ℕ) (hk : k ≠ 0) :
    HasProd (fun m : ℕ => (1 : S) - X ^ (k * (m + 1))) (euler ℂ k) := by
  rw [euler_eq_map k hk]
  exact hasProd_mappedEuler k hk

private theorem prod_root_factors (m : ℕ) (hm : ¬ 7 ∣ m) (x : S) :
    ∏ j : Fin 7, (1 - C (ζ ^ (m * j.val)) * x) = 1 - x ^ 7 := by
  have hcop := (Nat.prime_seven.coprime_iff_not_dvd.mpr hm).symm
  have hroot := (seventhRoot_primitive.pow_of_coprime m hcop).map_of_injective
    (PowerSeries.C_injective (R := ℂ))
  have hprod := hroot.pow_sub_pow_eq_prod_sub_mul (1 : S) x (by decide)
  rw [one_pow] at hprod
  rw [hprod]
  refine prod_nbij (fun j : Fin 7 => (C (ζ ^ m) : S) ^ j.val)
    (fun j _ => ?_) (fun a _ b _ hab => ?_) (fun x hx => ?_) (fun a _ => ?_)
  · rw [Polynomial.mem_nthRootsFinset (by decide : 0 < 7) (1 : S), ← pow_mul, mul_comm, pow_mul,
      hroot.pow_eq_one, one_pow]
  · exact Fin.ext (hroot.pow_inj a.isLt b.isLt hab)
  · change x ∈ Polynomial.nthRootsFinset 7 (1 : S) at hx
    rw [Polynomial.mem_nthRootsFinset (by decide : 0 < 7) (1 : S)] at hx
    obtain ⟨j, hj, he⟩ := hroot.eq_pow_of_pow_eq_one hx
    exact ⟨⟨j, hj⟩, mem_univ _, he⟩
  · simp [← map_pow, pow_mul]

-- Multiplying the seven twists groups the Euler factors according to divisibility by seven.
private theorem prod_rescale_euler :
    (∏ j : Fin 7, rescale (ζ ^ j.val) f₁) * f₄₉ = f₇ ^ 8 := by
  let h₁ := complexEuler_hasProd 1 one_ne_zero
  let h₇ := complexEuler_hasProd 7 (by decide)
  let g (m : ℕ) (k : ℕ) : S := if 7 ∣ m + 1 then 1 - X ^ (k * (m + 1)) else 1
  have hg (k : ℕ) (hk : k ≠ 0) : HasProd (g · k) (euler ℂ (k * 7)) := by
    let f (n : ℕ) := 7 * (n + 1) - 1
    have hf : Function.Injective f := by
      intro a b hab
      dsimp [f] at hab
      omega
    have hr : ∀ m ∉ Set.range f, g m k = 1 := by
      intro m hm
      by_cases hd : 7 ∣ m + 1
      · exfalso
        exact hm ⟨(m + 1) / 7 - 1, by dsimp [f]; omega⟩
      · simp [g, hd]
    apply (hf.hasProd_iff hr).mp
    convert complexEuler_hasProd (k * 7) (mul_ne_zero hk (by decide)) using 1
    funext m
    have h : f m + 1 = 7 * (m + 1) := by dsimp [f]; omega
    simp [g, h, Nat.mul_assoc]
  have hp : HasProd (fun m : ℕ => ∏ j : Fin 7,
      rescale (ζ ^ j.val) (1 - X ^ (m + 1))) (∏ j : Fin 7, rescale (ζ ^ j.val) f₁) :=
    hasProd_prod fun j _ => by
      simpa only [one_mul, Function.comp_def] using
        (h₁.map (rescale (ζ ^ j.val)) (continuous_rescale (ζ ^ j.val)))
  have hm (m : ℕ) : (∏ j : Fin 7, rescale (ζ ^ j.val) (1 - X ^ (m + 1))) * g m 7 =
      (1 - X ^ (7 * (m + 1))) * (g m 1) ^ 7 := by
    have factor (j : Fin 7) : rescale (ζ ^ j.val) (1 - (X : S) ^ (m + 1)) =
        1 - C (ζ ^ (j.val * (m + 1))) * X ^ (m + 1) := by
      rw [map_sub, map_one, map_pow, rescale_X, mul_pow, ← map_pow, pow_mul]
    simp_rw [factor]
    by_cases hd : 7 ∣ m + 1
    · have hz (j : Fin 7) : ζ ^ (j.val * (m + 1)) = 1 := by
        rw [mul_comm, pow_mul, seventhRoot_pow_mod (m + 1), Nat.dvd_iff_mod_eq_zero.mp hd,
          pow_zero, one_pow]
      simp [hz, g, hd, mul_comm]
    · simp only [g, hd, ite_false, mul_one, one_pow, one_mul]
      have h := prod_root_factors (m + 1) hd (X ^ (m + 1))
      rw [← pow_mul, Nat.mul_comm (m + 1) 7] at h
      convert h using 2 with j
      rw [Nat.mul_comm (m + 1) j.val]
  have hL := (hp.mul (hg 7 (by decide))).congr_fun (fun n => (hm n).symm)
  have hR := h₇.mul ((hg 1 one_ne_zero).pow 7)
  simpa only [one_mul, pow_succ' f₇ 7] using hL.unique hR

private theorem hasProd_root_norm_aux (d : S) (hd : SupportedIn 2 d) :
    ∏ j : Fin 7, rescale (ζ ^ j.val) d = d ^ 7 := by
  simp_rw [rescale_supported _ _ _ hd]
  rw [Finset.prod_mul_distrib, ← map_prod, prod_pow_eq_pow_sum]
  have h : (∑ j : Fin 7, j.val * 2) = 42 := by decide
  simp only [h, seventhRoot_pow_mod 42, show 42 % 7 = 0 by decide, pow_zero, map_one,
    one_mul, prod_const, card_univ, Fintype.card_fin]

open Polynomial in
private noncomputable def septicPolynomial {F : Type*} [CommRing F] (A : F) : F[X] :=
  Polynomial.X ^ 7 +
    (Polynomial.C 7 * Polynomial.X ^ 6 + Polynomial.C 21 * Polynomial.X ^ 5 +
      Polynomial.C 49 * Polynomial.X ^ 4 + Polynomial.C (91 - 7 * A) * Polynomial.X ^ 3 +
      Polynomial.C (63 - 35 * A) * Polynomial.X ^ 2 + Polynomial.C (-49 - 49 * A) * Polynomial.X -
      Polynomial.C ((A + 8) ^ 2))

private theorem septicPolynomial_monic {F : Type*} [CommRing F] [Nontrivial F] (A : F) :
    Polynomial.IsMonicOfDegree (septicPolynomial A) 7 := by
  open Polynomial in
  unfold septicPolynomial
  refine (isMonicOfDegree_X_pow F 7).add_right ?_
  compute_degree!

-- The normalized components satisfy the Klein quartic relations. Eliminating the third
-- component gives a monic polynomial for their sum minus one.
set_option maxHeartbeats 2000000 in
-- Polynomial reduction expands the seventh power after eliminating the third component.
private theorem septicPolynomial_eval {F : Type*} [CommRing F] (u v w : F)
    (h₀ : u * v * w = -1) (h₁ : u * v ^ 2 + w = u ^ 2) :
    (septicPolynomial (u ^ 3 * v + v ^ 3 * w + w ^ 3 * u)).eval (u + v + w - 1) = 0 := by
  have hw : w = u ^ 2 - u * v ^ 2 := by linear_combination h₁
  have hq : u ^ 3 * v - u ^ 2 * v ^ 3 + 1 = 0 := by
    rw [hw] at h₀
    linear_combination h₀
  rw [hw]
  simp only [septicPolynomial, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  grind only

local notation "L" => FractionRing S
local notation "J" => algebraMap S L
private noncomputable def septicDenom : S := X ^ 2 * f₄₉
local notation "d" => septicDenom
private noncomputable def septicNumerator : S :=
  residue 0 f₁ ^ 3 * residue 1 f₁ + residue 1 f₁ ^ 3 * residue 5 f₁ +
    residue 5 f₁ ^ 3 * residue 0 f₁
local notation "T₀" => septicNumerator
local notation "A₀" => (J T₀ / (J d) ^ 4)
private noncomputable abbrev twist (j : Fin 7) : S →+* S := rescale (ζ ^ j.val)
local notation "ρ" => twist
private noncomputable def conjugateRatio (j : Fin 7) : L := J (ρ j f₁) / J (ρ j d)
local notation "t" => conjugateRatio

private theorem euler_ne (k : ℕ) (hk : k ≠ 0) : euler ℂ k ≠ 0 := fun h =>
  one_ne_zero (by simpa only [euler_const k hk, map_zero] using congrArg constantCoeff h)

private theorem support_d : SupportedIn 2 d := by
  unfold septicDenom
  simpa only [special_component, neg_neg] using (supported_residue 2 f₁).neg

private theorem denom_ne (j : Fin 7) : J (ρ j d) ≠ 0 := by
  apply (map_ne_zero_iff J (IsFractionRing.injective S L)).mpr
  rw [rescale_supported _ _ _ support_d]
  have hz := pow_ne_zero (j.val * 2) (seventhRoot_primitive.ne_zero (by decide))
  exact mul_ne_zero ((map_ne_zero_iff C PowerSeries.C_injective).mpr hz)
    (mul_ne_zero (pow_ne_zero _ X_ne_zero) (euler_ne 49 (by decide)))

private theorem twist_const (j : Fin 7) : constantCoeff (ρ j f₁) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_rescale, pow_zero, one_mul,
    coeff_zero_eq_constantCoeff, euler_const 1 one_ne_zero]

private theorem conjugateRatio_injective : Function.Injective t := by
  intro j k he
  have h := (div_eq_div_iff (denom_ne j) (denom_ne k)).mp he
  rw [← map_mul, ← map_mul] at h
  have h' := IsFractionRing.injective S L h
  rw [rescale_supported _ _ _ support_d, rescale_supported _ _ _ support_d] at h'
  simp only [← mul_assoc] at h'
  have hd : d ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) (euler_ne 49 (by decide))
  have h₁ := congrArg constantCoeff (mul_right_cancel₀ hd h')
  simp only [map_mul, twist_const, constantCoeff_C, one_mul] at h₁
  rw [Nat.mul_comm k.val, Nat.mul_comm j.val, pow_mul, pow_mul] at h₁
  exact Fin.ext ((seventhRoot_primitive.pow_of_coprime 2 (by decide)).pow_inj j.isLt k.isLt h₁.symm)

private theorem conjugateRatio_root (j : Fin 7) : (septicPolynomial A₀).eval (t j) = 0 := by
  let φ := (J).comp (ρ j)
  let a := residue 0 f₁
  let b := residue 1 f₁
  let c := residue 5 f₁
  have hD : φ d ≠ 0 := denom_ne j
  obtain ⟨hs, h₀, h₁, _, _⟩ := septic_components
  have hprod := congrArg φ h₀
  have hrel := congrArg φ h₁
  have hsum := congrArg φ hs
  change φ f₁ = φ (a + b + c - d) at hsum
  change φ (a * b * c) = φ (-d ^ 3) at hprod
  change φ (a * b ^ 2 + d ^ 2 * c) = φ (d * a ^ 2) at hrel
  simp only [map_mul, map_neg, map_pow, map_add, map_sub] at hsum hprod hrel
  have root := septicPolynomial_eval (φ a / φ d) (φ b / φ d) (φ c / φ d)
    (by field_simp; linear_combination hprod) (by field_simp; linear_combination hrel)
  have hT : SupportedIn 8 T₀ := by
    have ha := supported_residue 0 f₁
    have hb := supported_residue 1 f₁
    have hc := supported_residue 5 f₁
    simp only [septicNumerator, pow_succ', pow_zero, mul_one]
    exact ((((ha.mul (ha.mul ha)).mul hb).add ((hb.mul (hb.mul hb)).mul hc)).add
      ((hc.mul (hc.mul hc)).mul ha))
  have hD₄ : SupportedIn 8 (d ^ 4) := by
    simpa only [pow_succ', pow_zero, mul_one] using
      support_d.mul (support_d.mul (support_d.mul support_d))
  have hcross : φ T₀ * J (d ^ 4) = J T₀ * φ (d ^ 4) := by
    change J (ρ j T₀) * J (d ^ 4) = J T₀ * J (ρ j (d ^ 4))
    rw [rescale_supported _ _ _ hT, rescale_supported _ _ _ hD₄, map_mul, map_mul]
    ring
  have hd : J d ≠ 0 := (map_ne_zero_iff J (IsFractionRing.injective S L)).mpr
    (mul_ne_zero (pow_ne_zero _ X_ne_zero) (euler_ne 49 (by decide)))
  have hA : (φ a / φ d) ^ 3 * (φ b / φ d) + (φ b / φ d) ^ 3 * (φ c / φ d) +
      (φ c / φ d) ^ 3 * (φ a / φ d) = A₀ := by
    simp only [map_pow] at hcross
    change φ (a ^ 3 * b + b ^ 3 * c + c ^ 3 * a) * _ = _ at hcross
    simp only [map_add, map_mul, map_pow] at hcross
    change _ = J T₀ * φ d ^ 4 at hcross
    field_simp
    linear_combination hcross
  rw [hA] at root
  convert root using 2
  change φ f₁ / φ d = _
  rw [hsum]
  field_simp

open Polynomial in
private theorem conjugate_factorization :
    septicPolynomial A₀ = ∏ j : Fin 7, (Polynomial.X - Polynomial.C (t j)) := by
  classical
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ conjugateRatio_injective
  · intro j
    rw [eval_sub, conjugateRatio_root, eval_prod, prod_eq_zero (mem_univ j) (by simp), sub_zero]
  · apply IsMonicOfDegree.natDegree_sub_lt (n := 7) (by decide) (septicPolynomial_monic _)
    exact ⟨by simp, monic_prod_X_sub_C _ _⟩

private theorem norm_conjugate : (A₀ + 8) ^ 2 * J d ^ 7 * J f₄₉ = J f₇ ^ 8 := by
  have h := congrArg (Polynomial.eval 0) conjugate_factorization
  simp only [septicPolynomial, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_prod] at h
  have he : -(A₀ + 8) ^ 2 = -∏ j : Fin 7, t j := by
    simpa only [zero_pow (by decide : 7 ≠ 0), zero_pow (by decide : 6 ≠ 0),
      zero_pow (by decide : 5 ≠ 0), zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 3 ≠ 0),
      zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, zero_sub, zero_add, prod_neg,
      card_univ, Fintype.card_fin, show (-1 : L) ^ 7 = -1 by norm_num, neg_one_mul] using h
  have hn := neg_inj.mp he
  simp only [conjugateRatio, prod_div_distrib, ← map_prod, hasProd_root_norm_aux d support_d,
    map_pow] at hn
  have hprod := congrArg J prod_rescale_euler
  simp only [map_mul, map_pow] at hprod
  have hd : J d ≠ 0 := (map_ne_zero_iff J (IsFractionRing.injective S L)).mpr
    (mul_ne_zero (pow_ne_zero _ X_ne_zero) (euler_ne 49 (by decide)))
  rw [eq_div_iff (pow_ne_zero _ hd)] at hn
  rw [hn, hprod]

local notation "Z₇" => expand 7 (by decide : 7 ≠ 0) (garvanParameter (K := ℂ))

-- The norm determines a square. The coefficient of X selects its negative square root.
private theorem numerator_sign : T₀ + 8 * d ^ 4 = -(X * f₇ ^ 4) := by
  have hd : J d ≠ 0 := (map_ne_zero_iff J (IsFractionRing.injective S L)).mpr
    (mul_ne_zero (pow_ne_zero _ X_ne_zero) (euler_ne 49 (by decide)))
  have he : (T₀ + 8 * d ^ 4) ^ 2 = (X * f₇ ^ 4) ^ 2 := by
    apply IsFractionRing.injective S L
    simp only [map_pow, map_add, map_ofNat, map_mul]
    have hn := norm_conjugate
    have hD : J d = J X ^ 2 * J f₄₉ := by rw [septicDenom, map_mul, map_pow]
    calc
      _ = (A₀ + 8) ^ 2 * J d ^ 7 * J d := by
        field_simp
      _ = (A₀ + 8) ^ 2 * J d ^ 7 * J f₄₉ * (J X) ^ 2 := by
        nth_rw 3 [hD]
        ring
      _ = _ := by rw [hn]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
  · exfalso
    have h₀ : coeff 0 f₁ = 1 := by rw [coeff_zero_eq_constantCoeff, euler_const 1 one_ne_zero]
    have h₁ : coeff 1 f₁ = -1 := by
      rw [coeff_euler_one]
      rw [← show pentagonal 1 = 1 by norm_num [pentagonal_def]]
      rw [coeff_pentagonalSeries_pentagonal]
      norm_num
    have hbad := congrArg (coeff (R := ℂ) 1) h
    simp only [septicNumerator, septicDenom, map_add, coeff_ofNat_mul,
      pow_succ, pow_zero, one_mul, coeff_one_mul, map_mul, constantCoeff_X,
      coeff_X, euler_const 7 (by decide), zero_mul, mul_zero, add_zero,
      mul_one, ← coeff_zero_eq_constantCoeff, coeff_residue, h₀, h₁] at hbad
    norm_num at hbad
  · exact h

private theorem parameter_cancel : (A₀ + 8) * J Z₇ = -1 := by
  have hden : J d ≠ 0 := (map_ne_zero_iff J (IsFractionRing.injective S L)).mpr
    (mul_ne_zero (pow_ne_zero _ X_ne_zero) (euler_ne 49 (by decide)))
  have hnum := congrArg J numerator_sign
  change J (T₀ + 8 * d ^ 4) = J (-(X * f₇ ^ 4)) at hnum
  rw [map_add, map_mul, map_ofNat, map_pow, map_neg, map_mul, map_pow] at hnum
  have hz : J (X * f₇ ^ 4) * J Z₇ = J d ^ 4 := by
    rw [← map_mul, ← map_pow]
    congr 1
    unfold septicDenom
    simp only [garvanParameter, map_mul, map_pow, expand_X, expand_seventh]
    have h := inv_euler_expand (K := ℂ) 7 1 (by decide) one_ne_zero
    rw [mul_one] at h
    rw [h]
    calc
      _ = (X ^ 2 * f₄₉) ^ 4 * (f₇ * f₇⁻¹) ^ 4 := by ring
      _ = _ := by rw [euler_inv_cancel 7 (by decide), one_pow, mul_one]
  rw [map_mul, map_pow] at hz
  field_simp
  linear_combination (J Z₇) * hnum - hz

private noncomputable def characteristic {F : Type*} [CommRing F] (z : F) : Polynomial F :=
  let x := Polynomial.X
  let c := Polynomial.C
  1 - (c (49 * z + 343 * z ^ 2) * x + c (35 * z + 343 * z ^ 2) * x ^ 2 +
    c (7 * z + 147 * z ^ 2) * x ^ 3 + c (49 * z ^ 2) * x ^ 4 +
    c (21 * z ^ 2) * x ^ 5 + c (7 * z ^ 2) * x ^ 6 + c (z ^ 2) * x ^ 7)

private theorem characteristic_eq :
    characteristic (J Z₇) = ∏ j : Fin 7, (1 - Polynomial.C (t j)⁻¹ * Polynomial.X) := by
  classical
  have ht (j : Fin 7) : t j ≠ 0 := by
    have hn : ρ j f₁ ≠ 0 := fun h => one_ne_zero (by
      simpa only [twist_const, map_zero] using congrArg constantCoeff h)
    exact div_ne_zero ((map_ne_zero_iff J (IsFractionRing.injective S L)).mpr hn) (denom_ne j)
  have hf := conjugate_factorization
  have eq₀ : (A₀ + 8) ^ 2 = ∏ j : Fin 7, t j := by
    have h := congrArg (Polynomial.eval 0) hf
    norm_num [septicPolynomial, Polynomial.eval_prod, prod_neg] at h
    exact h
  have hn (j : Fin 7) : (1 : Polynomial L) - Polynomial.C (t j)⁻¹ * Polynomial.X =
      -Polynomial.C (t j)⁻¹ * (Polynomial.X - Polynomial.C (t j)) := by
    have hcancel : Polynomial.C ((t j)⁻¹) * Polynomial.C (t j) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ (ht j), map_one]
    linear_combination -hcancel
  simp_rw [hn]
  rw [prod_mul_distrib, ← hf, prod_neg, card_univ, Fintype.card_fin, ← map_prod,
    Finset.prod_inv_distrib, ← eq₀]
  have hp := parameter_cancel
  have inv : ((A₀ + 8) ^ 2)⁻¹ = (J Z₇) ^ 2 := by
    apply inv_eq_of_mul_eq_one_right
    rw [← mul_pow, hp]
    norm_num
  rw [inv]
  have hp' := congrArg (Polynomial.C (R := L)) hp
  simp only [map_mul, map_add, map_ofNat, map_neg, map_one] at hp'
  simp only [characteristic, septicPolynomial, map_add, map_sub, map_pow, map_mul, map_ofNat,
    map_neg]
  generalize Polynomial.C A₀ = a, Polynomial.C (J Z₇) = z at *
  grind only

-- Each triple records a row shift, a column shift and its multiplier in the matrix recurrence.
private def weights : Fin 10 → ℕ × ℕ × ℕ :=
  ![(1, 1, 49), (2, 1, 35), (3, 1, 7), (1, 2, 343), (2, 2, 343),
    (3, 2, 147), (4, 2, 49), (5, 2, 21), (6, 2, 7), (7, 2, 1)]

private def contribution (n j k l : ℕ) :=
  (if k ≤ n then if l ≤ j then 7 * garvanM (n - k + 1) (j - l) else 0 else 0) +
    (if k = n + 1 then if l = j then n + 1 else 0 else 0)

private theorem row_recurrence (n j : ℕ) :
    7 * garvanM (n + 1) j = ∑ u : Fin 10, (weights u).2.2 *
      contribution n j (weights u).1 (weights u).2.1 := by
  have hb (u : Fin 10) : 1 ≤ (weights u).1 ∧ (weights u).1 ≤ 7 ∧
      1 ≤ (weights u).2.1 ∧ (weights u).2.1 ≤ 2 ∧
      ((weights u).2.1 = 1 → (weights u).1 ≤ 3) := by
    revert u
    decide
  by_cases hn : n < 7
  · by_cases hj : j < 15
    · have small : ∀ r : Fin 7, ∀ c : Fin 15, 7 * garvanM (r.val + 1) c.val =
          ∑ u : Fin 10, (weights u).2.2 * contribution r c (weights u).1 (weights u).2.1 :=
        by decide
      exact small ⟨n, hn⟩ ⟨j, hj⟩
    · rw [matrix_zero _ _ (Or.inr (by omega)), mul_zero]
      symm
      apply sum_eq_zero
      intro u _
      obtain ⟨hk₁, hk₂, hl₁, hl₂, hkl⟩ := hb u
      have hz : garvanM (n - (weights u).1 + 1) (j - (weights u).2.1) = 0 :=
        matrix_zero _ _ (Or.inr (by omega))
      simp [contribution, hz, show (weights u).2.1 ≠ j by omega]
  by_cases hj : j < 3
  · rw [matrix_zero _ _ (Or.inl (by omega)), mul_zero]
    symm
    apply sum_eq_zero
    intro u _
    obtain ⟨hk₁, hk₂, hl₁, hl₂, hkl⟩ := hb u
    have hz : garvanM (n - (weights u).1 + 1) (j - (weights u).2.1) = 0 :=
      matrix_zero _ _ (Or.inl (by by_cases h : (weights u).2.1 = 1 <;> grind))
    simp [contribution, hz, show (weights u).1 ≠ n + 1 by omega]
  obtain ⟨a, rfl⟩ : ∃ a, n = a + 7 := ⟨n - 7, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, j = b + 3 := ⟨j - 3, by omega⟩
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, weights,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  simp (disch := omega) [contribution, garvanM_rec a b]
  ring

open Polynomial in
private noncomputable def matrixRow (F : Type*) [CommRing F] (i : ℕ) : F[X] :=
  trunc (2 * i + 1) (PowerSeries.mk fun j => (garvanM i j : F))

private theorem matrixRow_coeff {F : Type*} [CommRing F] (i j : ℕ) :
    (matrixRow F i).coeff j = (garvanM i j : F) := by
  rw [matrixRow, coeff_trunc, coeff_mk]
  split_ifs with h
  · rfl
  · rw [matrix_zero _ _ (Or.inr (by omega)), Nat.cast_zero]

private noncomputable def kernelSeries {F : Type*} [CommRing F] (z : F) : F⟦X⟧ :=
  ∑ u : Fin 10, (X ^ (weights u).1) * C ((weights u).2.2 * z ^ (weights u).2.1)

private noncomputable def matrixFamily (F : Type*) [CommRing F] : (Polynomial F)⟦X⟧ :=
  PowerSeries.mk fun n => 7 * matrixRow F (n + 1)

private theorem matrix_equation (F : Type*) [CommRing F] :
    let B := matrixFamily F
    let G := kernelSeries (Polynomial.X : Polynomial F)
    B * (1 - G) = derivative G := by
  dsimp only
  rw [mul_sub, mul_one, sub_eq_iff_eq_add]
  apply PowerSeries.ext
  intro n
  apply AddMonoidAlgebra.ext
  apply DFunLike.ext
  intro j
  simp only [kernelSeries, map_sum, mul_sum, map_add, Polynomial.coeff_add,
    Polynomial.finsetSum_coeff]
  rw [← sum_add_distrib]
  have term (k l a : ℕ) :
      (coeff n (derivative (X ^ k * C ((a : Polynomial F) * Polynomial.X ^ l)) +
          matrixFamily F * (X ^ k * C ((a : Polynomial F) * Polynomial.X ^ l)))).coeff j =
        ((a * contribution n j k l : ℕ) : F) := by
    rw [map_add, Polynomial.coeff_add, coeff_derivative]
    rw [mul_comm (X ^ k) (C _), coeff_C_mul_X_pow]
    rw [show matrixFamily F * (C ((a : Polynomial F) * Polynomial.X ^ l) * X ^ k) =
        X ^ k * (C ((a : Polynomial F) * Polynomial.X ^ l) * matrixFamily F) by ring]
    simp only [coeff_X_pow_mul', coeff_C_mul, matrixFamily, coeff_mk, contribution, Nat.cast_mul,
      Nat.cast_add]
    rw [show ((a : Polynomial F) * Polynomial.X ^ l) * (7 * matrixRow F (n - k + 1)) =
        (a : Polynomial F) * (7 * (Polynomial.X ^ l * matrixRow F (n - k + 1))) by ring]
    simp only [← Nat.cast_succ, Polynomial.coeff_mul_natCast, eq_comm (a := n + 1) (b := k)]
    split_ifs <;> simp_all [Polynomial.coeff_X_pow, Polynomial.coeff_X_pow_mul',
      matrixRow_coeff, Nat.cast_succ, eq_comm (a := j) (b := l)]
  simp only [matrixFamily, coeff_mk, Polynomial.coeff_ofNat_mul, matrixRow_coeff]
  convert congrArg (Nat.cast : ℕ → F) (row_recurrence n j) using 1
  · simp
  · push_cast
    apply sum_congr rfl
    intro u _
    simpa only [map_add, Polynomial.coeff_add, Nat.cast_mul, matrixFamily] using
      term (weights u).1 (weights u).2.1 (weights u).2.2

private theorem geom_derivative {F : Type*} [Field F] {ι : Type*} (r : ι → F) (s : Finset ι) :
    (∑ j ∈ s, PowerSeries.mk (fun n => r j ^ (n + 1))) *
        (∏ j ∈ s, (1 - C (r j) * X)) =
      -derivative (∏ j ∈ s, (1 - C (r j) * X)) := by
  classical
  have single (a : F) : PowerSeries.mk (fun n => a ^ (n + 1)) * (1 - C a * X) = C a := by
    rw [mul_sub, mul_one, ← mul_assoc]
    ext n
    cases n with
    | zero =>
      rw [map_sub, ← pow_one (X : F⟦X⟧), coeff_mul_X_pow']
      simp [coeff_mk]
    | succ n =>
      rw [map_sub, ← pow_one (X : F⟦X⟧), coeff_mul_X_pow, coeff_mul_C]
      simp [coeff_mk, pow_succ]
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [sum_insert hj, prod_insert hj, Derivation.leibniz]
    simp only [map_sub, Derivation.leibniz, derivative_C, derivative_X, derivative_one,
      smul_eq_mul, mul_one, zero_sub]
    linear_combination (∏ i ∈ s, (1 - C (r i) * X)) * single (r j) +
      (1 - C (r j) * X) * ih

private theorem kernel_characteristic {F : Type*} [Field F] (z : F) :
    (characteristic z : F⟦X⟧) = 1 - kernelSeries z := by
  change Polynomial.coeToPowerSeries.ringHom (characteristic z) = _
  simp only [characteristic, map_sub, map_mul, map_pow, map_one, map_add, map_ofNat]
  simp [kernelSeries, Fin.sum_univ_succ, weights]
  ring

-- The logarithmic derivative gives the power sums of the reciprocals of the seven roots.
private theorem matrix_trace (i : ℕ) :
    (∑ j : Fin 7, ((t j)⁻¹) ^ (i + 1)) =
      7 * (matrixRow L (i + 1)).eval (J Z₇) := by
  let z := J Z₇
  let f := Polynomial.evalRingHom z
  let G := kernelSeries z
  have hmap : PowerSeries.map f (kernelSeries (Polynomial.X : Polynomial L)) = G := by
    simp [G, kernelSeries, f, map_sum, map_mul, map_pow, map_C, map_X]
  have hh := congrArg (PowerSeries.map f) (matrix_equation L)
  have hdiff (P : (Polynomial L)⟦X⟧) :
      PowerSeries.map f (derivative P) = derivative (PowerSeries.map f P) := by
    ext n
    simp [coeff_map, coeff_derivative]
  rw [map_mul, map_sub, map_one, hdiff, hmap] at hh
  have hc : (1 : L⟦X⟧) - G = ∏ j : Fin 7, (1 - C (t j)⁻¹ * X) := by
    rw [← kernel_characteristic, characteristic_eq]
    change Polynomial.coeToPowerSeries.ringHom _ = _
    rw [map_prod]
    simp [Polynomial.coe_sub, Polynomial.coe_mul]
  have hg := geom_derivative (fun j : Fin 7 => (t j)⁻¹) univ
  rw [← hc, map_sub, derivative_one, zero_sub, neg_neg] at hg
  have hn : 1 - G ≠ 0 := by
    rw [hc]
    apply prod_ne_zero_iff.mpr
    intro j _
    exact fun he => (one_ne_zero : (1 : L) ≠ 0) (by simpa using congrArg constantCoeff he)
  have h := congrArg (coeff (R := L) i) (mul_right_cancel₀ hn (hg.trans hh.symm))
  simpa [matrixFamily, coeff_mk, coeff_map, f] using h

-- At degrees divisible by seven, all seven twists have the same coefficient.
private theorem complex_matrix (i : ℕ) (hi : 1 ≤ i) :
    extract 7 0 (etaRatio (K := ℂ) ^ i) =
      ∑ j ∈ Icc 1 (2 * i), (garvanM i j : S) * garvanParameter ^ j := by
  obtain ⟨s, rfl⟩ : ∃ s, i = s + 1 := ⟨i - 1, by omega⟩
  let P := etaRatio (K := ℂ) ^ (s + 1)
  let Q := ∑ j ∈ Icc 1 (2 * (s + 1)), (garvanM (s + 1) j : S) * garvanParameter ^ j
  have hratio (j : Fin 7) : (t j)⁻¹ = J (ρ j (etaRatio (K := ℂ))) := by
    rw [conjugateRatio, inv_div]
    have hf : J (ρ j f₁) ≠ 0 := (map_ne_zero_iff J (IsFractionRing.injective S L)).mpr
      (fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by
        simpa only [twist_const, map_zero] using congrArg constantCoeff h))
    apply (div_eq_iff hf).mpr
    rw [← map_mul, ← map_mul]
    have hcancel := euler_inv_cancel (K := ℂ) 1 one_ne_zero
    congr 2
    unfold etaRatio septicDenom
    linear_combination -(X ^ 2 * f₄₉) * hcancel
  have hrow : (matrixRow L (s + 1)).eval (J Z₇) = J (expand 7 (by decide) Q) := by
    rw [matrixRow, Polynomial.eval, eval₂_trunc_eq_sum_range]
    simp only [coeff_mk, Q, map_sum, map_mul, map_natCast, map_pow]
    symm
    apply sum_subset
    · intro j hj
      exact mem_range.mpr (by have := (mem_Icc.mp hj).2; omega)
    · intro j hj hj'
      have : j = 0 := by
        rw [mem_range] at hj
        rw [mem_Icc] at hj'
        omega
      subst j
      rw [matrix_zero _ _ (Or.inl (by omega)), Nat.cast_zero, zero_mul]
  have ht := matrix_trace s
  rw [hrow] at ht
  simp_rw [hratio, ← map_pow] at ht
  have hs : (∑ j : Fin 7, ρ j P) = 7 * expand 7 (by decide) Q := by
    apply IsFractionRing.injective S L
    simpa only [map_sum, map_mul, map_ofNat] using ht
  ext n
  have h := congrArg (coeff (R := ℂ) (7 * n)) hs
  have hz (j : Fin 7) : (ζ ^ j.val) ^ (7 * n) = 1 := by
    have hj : (ζ ^ j.val) ^ 7 = 1 := by
      rw [← pow_mul, Nat.mul_comm j.val 7, pow_mul, seventhRoot_primitive.pow_eq_one, one_pow]
    rw [pow_mul, hj, one_pow]
  simp only [map_sum, twist, coeff_rescale, hz, one_mul, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, coeff_ofNat_mul, coeff_expand_mul] at h
  rw [coeff_extract, Nat.add_zero]
  exact mul_left_cancel₀ (by norm_num : (7 : ℂ) ≠ 0) h

end Septic

private theorem rational_matrix (i : ℕ) (hi : 1 ≤ i) :
    extract 7 0 ((etaRatio (K := ℚ)) ^ i) =
      ∑ j ∈ Icc 1 (2 * i), (garvanM i j : ℚ⟦X⟧) * garvanParameter ^ j := by
  let g := Rat.castHom ℂ
  have eu (l : ℕ) (hl : l ≠ 0) :
      PowerSeries.map g (euler ℚ l) = euler ℂ l := by
    rw [euler_eq_map l hl, euler_eq_map l hl]
    ext n
    simp [coeff_map, g]
  have inv₁ : PowerSeries.map g (euler ℚ 1)⁻¹ = (euler ℂ 1)⁻¹ := by
    apply (eq_inv_iff_mul_eq_one (by simp [euler_const 1 one_ne_zero])).mpr
    rw [← eu 1 one_ne_zero, ← map_mul, PowerSeries.inv_mul_cancel _ (by
      simp [euler_const 1 one_ne_zero]), map_one]
  apply PowerSeries.map_injective g (Rat.cast_injective)
  have ex (F : ℚ⟦X⟧) : PowerSeries.map g (extract 7 0 F) = extract 7 0 (PowerSeries.map g F) := by
    ext n
    simp only [coeff_extract, coeff_map]
  simp only [ex, map_sum, map_mul, map_pow, etaRatio, garvanParameter, map_X, map_natCast,
    eu 49 (by decide), eu 7 (by decide), inv₁]
  exact complex_matrix i hi

/-- **Generating functions for $p_{1,7^{2k-1}}$ on progressions.** Let $p_{1,\ell}(n)$ be the
number of 2-color partitions of $n$ in which the parts of the second color are multiples of
$\ell$, let $f_k = \prod_{n \ge 1} (1 - q^{kn})$ in $\mathbb{Q}[[q]]$, and let $y^{(2k-1)}_\beta$
be the coefficient vectors for odd powers of $7$. For all $k \ge 1$ and $\beta \ge 0$, with
$N = 7^{2k+\beta-1}$,
$$\sum_{n \ge 0} p_{1,7^{2k-1}}\Bigl(N n + \frac{16 N + 7^{2k-1} + 1}{24}\Bigr) q^n
= \sum_{i=1}^{N} y^{(2k-1)}_{\beta+1,i}\, q^{i-1} \frac{f_7^{4i-1}}{f_1^{4i+1}}$$
as formal power series over $\mathbb{Q}$.

The numerator $16 N + 7^{2k-1} + 1$ is divisible by $24$. The sum over $i$ stops at $N$, above
the support of $y^{(2k-1)}_{\beta+1}$.

Source: D. S. Gireesh, C. Shivashankar, and B. Hemanthkumar, *On 2-Color Partitions in Which
the Parts of One Color Are Restricted to Multiples of 7^k*, INTEGERS 26 (2026), Article A94,
Theorem 2 (`integers-2026-A94-thm-2`). -/
public theorem twoColorMultiplePartitionCount_seven_pow_odd_generatingFunction
    (k β : ℕ) (hk : 1 ≤ k) :
    let f : ℕ → ℚ⟦X⟧ := fun k => ∏' n : ℕ, (1 - X ^ (k * (n + 1)))
    PowerSeries.mk (fun n => (twoColorMultiplePartitionCount (7 ^ (2 * k - 1))
        (7 ^ (2 * k + β - 1) * n + (16 * 7 ^ (2 * k + β - 1) + 7 ^ (2 * k - 1) + 1) / 24) : ℚ)) =
      ∑ i ∈ Finset.Icc 1 (7 ^ (2 * k + β - 1)), (garvanYOdd k (β + 1) i : ℚ⟦X⟧) *
        (X ^ (i - 1) * f 7 ^ (4 * i - 1) * (f 1 ^ (4 * i + 1))⁻¹)
    := by
  dsimp only
  let N := 7 ^ (2 * k + β - 1)
  let l := 7 ^ (2 * k - 1)
  let r := (16 * N + l + 1) / 24
  trans extract N r (PowerSeries.mk fun n => (twoColorMultiplePartitionCount l n : ℚ))
  · ext n
    rw [coeff_mk, coeff_extract, coeff_mk]
  rw [odd_progressions rational_matrix k β hk]
  apply sum_congr rfl
  intro i hi
  congr 1
  have h : 4 * i - 1 + 1 = 4 * i := by have := (mem_Icc.mp hi).1; omega
  unfold basis
  change X ^ (i - 1) * (euler ℚ 7 * (euler ℚ 1)⁻¹) ^ (4 * i) * (euler ℚ 1)⁻¹ *
      (euler ℚ 7)⁻¹ = X ^ (i - 1) * euler ℚ 7 ^ (4 * i - 1) * (euler ℚ 1 ^ (4 * i + 1))⁻¹
  rw [mul_pow, ← PowerSeries.inv_pow, pow_succ]
  nth_rw 1 [← h]
  simp only [pow_succ (euler ℚ 7) (4 * i - 1)]
  linear_combination (X ^ (i - 1) * euler ℚ 7 ^ (4 * i - 1) *
    ((euler ℚ 1)⁻¹ ^ (4 * i) * (euler ℚ 1)⁻¹)) *
    (euler_inv_cancel (K := ℚ) 7 (by decide))

end

end MetaMathlibExt
