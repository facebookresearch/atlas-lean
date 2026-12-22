/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import MathlibExt.GroupTheory.Perm.ConjClassesPartition
public import MathlibExt.NumberTheory.MultipleZeta.BradleyZhaoQuasiShuffle
public import MathlibExt.NumberTheory.MultipleZeta.CyclicSumFormula
public import MathlibExt.NumberTheory.MultipleZeta.OOZDuality
public import MathlibExt.NumberTheory.QMultipleZetaValuesCardConjClassesPermEqCardPartition
public import MathlibExt.NumberTheory.MultipleZeta.StanleyPartitions
public import MathlibExt.NumberTheory.MultipleZeta.TBZToSZ
public import MathlibExt.NumberTheory.MultipleZeta.OkounkovSpan
public import MathlibExt.NumberTheory.QMultipleZetaValuesCoeffOozQMZVSzBlockIndexEqSumChoose
public import MathlibExt.NumberTheory.QMultipleZetaValuesQMZVSpaceZeroEqSpanTbzQMZV
public import MathlibExt.NumberTheory.QMultipleZetaValuesOozQMZVEqSzStarQMZVSzDualIndex
public import MathlibExt.NumberTheory.QMultipleZetaValuesSzQMZVMulEqSumSzShuffle
public import MathlibExt.NumberTheory.QMultipleZetaValuesOozQMZVMulEqOfOozTEqStuffleComb
public import MathlibExt.NumberTheory.QMultipleZetaValuesTbzQMZVEqSumTbzQMZVSzToTBZSzDual
public import MathlibExt.NumberTheory.QMultipleZetaValuesQMZVSpaceZeroEqSpanSzQMZV
public import MathlibExt.NumberTheory.QMultipleZetaValuesQMZVSpaceEqSpanOozQMZV

import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Polynomial functions on partitions and q-multiple zeta values

`mem_qMZVSpace_zero_iff_exists_mvPolynomial` characterizes membership in the space of
general q-multiple zeta values by finite families of polynomials in Stanley coordinates.
-/

open PowerSeries Finset

namespace MetaMathlibExt

@[expose] public section

section Helpers

open MvPolynomial (aeval bind₁)

private abbrev Coordinate (r : ℕ) := Fin r ⊕ Fin r

private abbrev PartitionPolynomial (r : ℕ) := MvPolynomial (Coordinate r) ℚ

private abbrev StanleyTuple (r : ℕ) := (Fin r → ℕ) × (Fin r → ℕ)

private def coordinates {r : ℕ} (p : StanleyTuple r) : Coordinate r → ℚ :=
  Sum.elim (fun j => (p.1 j : ℚ)) fun j => (p.2 j : ℚ)

private def nextPart {α : Type*} [Zero α] {r : ℕ} (m : Fin r → α) (j : Fin r) : α :=
  if h : j.val + 1 < r then m ⟨j.val + 1, h⟩ else 0

private def gap {r : ℕ} (m : Fin r → ℕ) (j : Fin r) : ℕ :=
  m j - nextPart m j

private def gapCoordinates {r : ℕ} (p : StanleyTuple r) : Coordinate r → ℕ :=
  Sum.elim (gap p.1) p.2

private lemma nextPart_lt {r : ℕ} {m : Fin r → ℕ} (hm : StrictAnti m)
    (hm₀ : ∀ j, 0 < m j) (j : Fin r) : nextPart m j < m j := by
  unfold nextPart
  split
  · exact hm (Nat.lt_succ_self j.val)
  · exact hm₀ j

private lemma sum_gap {r : ℕ} {m : Fin r → ℕ} (hm : StrictAnti m) (j : Fin r) :
    ∑ i ∈ Ici j, gap m i = m j := by
  by_cases h : j.val + 1 < r
  · let k : Fin r := ⟨j.val + 1, h⟩
    have hjk : j < k := Nat.lt_succ_self _
    have heq : Ici j = insert j (Ici k) := by
      ext i
      simp only [mem_Ici, mem_insert, Fin.le_def, Fin.ext_iff]
      change j.val ≤ i.val ↔ i.val = j.val ∨ j.val + 1 ≤ i.val
      omega
    rw [heq, sum_insert (by simpa using hjk.not_ge), sum_gap hm k]
    simpa [gap, nextPart, h, k] using Nat.sub_add_cancel (hm hjk).le
  · have heq : Ici j = {j} := by
      ext i
      simp only [mem_Ici, mem_singleton, Fin.le_def, Fin.ext_iff]
      have := i.isLt
      omega
    simp [heq, gap, nextPart, h]
termination_by r - j.val
decreasing_by
  have := j.isLt
  omega

private noncomputable def toParts {r : ℕ} : Coordinate r → PartitionPolynomial r :=
  Sum.elim (fun j => ∑ i ∈ Ici j, MvPolynomial.X (Sum.inl i))
    (fun j => MvPolynomial.X (Sum.inr j))

private noncomputable def toGaps {r : ℕ} : Coordinate r → PartitionPolynomial r :=
  Sum.elim (fun j => MvPolynomial.X (Sum.inl j) -
    nextPart (fun i => MvPolynomial.X (Sum.inl i)) j)
    (fun j => MvPolynomial.X (Sum.inr j))

private lemma eval_toParts {r N : ℕ} {p : StanleyTuple r} (hp : p ∈ stanleyPartitions r N)
    (i : Coordinate r) :
    aeval (fun j => (gapCoordinates p j : ℚ)) (toParts i) = coordinates p i := by
  cases i with
  | inl i =>
    simp only [toParts, Sum.elim_inl, map_sum, MvPolynomial.aeval_X, gapCoordinates, coordinates,
      ← Nat.cast_sum, sum_gap (mem_stanleyPartitions.mp hp).1]
  | inr i => simp [toParts, gapCoordinates, coordinates]

private lemma eval_toGaps {r N : ℕ} {p : StanleyTuple r} (hp : p ∈ stanleyPartitions r N)
    (i : Coordinate r) :
    aeval (coordinates p) (toGaps i) = (gapCoordinates p i : ℚ) := by
  obtain ⟨hm, hm₀, _, _⟩ := mem_stanleyPartitions.mp hp
  cases i with
  | inl i =>
    have hle := (nextPart_lt hm hm₀ i).le
    simp only [toGaps, Sum.elim_inl, map_sub, MvPolynomial.aeval_X, gapCoordinates, gap]
    rw [Nat.cast_sub hle]
    unfold nextPart
    split <;> simp [coordinates]
  | inr i => simp [toGaps, gapCoordinates, coordinates]

private def partitionSum {r : ℕ} (v : StanleyTuple r → Coordinate r → ℚ) (N : ℕ)
    (P : PartitionPolynomial r) : ℚ :=
  ∑ p ∈ stanleyPartitions r N, aeval (v p) P

private noncomputable def partitionSeries {r : ℕ} (v : StanleyTuple r → Coordinate r → ℚ) :
    PartitionPolynomial r →ₗ[ℚ] ℚ⟦X⟧ where
  toFun P := PowerSeries.mk (fun N => partitionSum v N P)
  map_add' P Q := by
    ext N
    simp [partitionSum, Finset.sum_add_distrib]
  map_smul' a P := by
    ext N
    simp [partitionSum, mul_sum]

private lemma coeff_partitionSeries {r : ℕ} (v : StanleyTuple r → Coordinate r → ℚ)
    (N : ℕ) (P : PartitionPolynomial r) :
    coeff N (partitionSeries v P) = partitionSum v N P := by
  unfold partitionSeries
  exact coeff_mk N (fun n => partitionSum v n P)

private lemma stanleyLength_le {r N : ℕ} {p : StanleyTuple r} (hp : p ∈ stanleyPartitions r N) :
    r ≤ N := by
  obtain ⟨_, hm, hn, hw⟩ := mem_stanleyPartitions.mp hp
  calc
    r = ∑ _ : Fin r, 1 := by simp
    _ ≤ ∑ j, p.1 j * p.2 j := sum_le_sum fun j _ => Nat.mul_pos (hm j) (hn j)
    _ = N := hw

private lemma partitionSum_eq_zero {r N : ℕ} (h : N < r)
    (v : StanleyTuple r → Coordinate r → ℚ) (P : PartitionPolynomial r) :
    partitionSum v N P = 0 :=
  sum_eq_zero fun _ hp => (h.not_ge (stanleyLength_le hp)).elim

-- Products of shifted falling factorials span the whole polynomial ring.
private noncomputable def falling {σ : Type*} (i : σ) (a : ℕ) : MvPolynomial σ ℚ :=
  ∏ j ∈ range a, (MvPolynomial.X i - MvPolynomial.C ((j : ℚ) + 1))

private noncomputable def fallingProduct {σ : Type*} [Fintype σ] (e : σ → ℕ) : MvPolynomial σ ℚ :=
  ∏ i, falling i (e i)

private lemma fallingProduct_mul_X {σ : Type*} [Fintype σ] [DecidableEq σ] (e : σ → ℕ)
    (i : σ) :
    fallingProduct e * MvPolynomial.X i =
      fallingProduct (Function.update e i (e i + 1)) + ((e i : ℚ) + 1) • fallingProduct e := by
  have h (b : ℕ) : fallingProduct (Function.update e i b) =
      falling i b * ∏ j ∈ (univ : Finset σ).erase i, falling j (e j) := by
    unfold fallingProduct
    rw [← mul_prod_erase _ _ (mem_univ i)]
    congr 1
    · simp
    · exact prod_congr rfl fun j hj => by simp [(mem_erase.mp hj).1]
  have he : fallingProduct e =
      falling i (e i) * ∏ j ∈ (univ : Finset σ).erase i, falling j (e j) :=
    (mul_prod_erase _ _ (mem_univ i)).symm
  rw [h, he, MvPolynomial.smul_eq_C_mul]
  simp only [falling, prod_range_succ]
  ring

private lemma fallingProduct_spans {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℚ) :
    P ∈ Submodule.span ℚ (Set.range (fallingProduct (σ := σ))) := by
  classical
  let T := Submodule.span ℚ (Set.range (fallingProduct (σ := σ)))
  have hb (e : σ → ℕ) : fallingProduct e ∈ T := Submodule.subset_span ⟨e, rfl⟩
  have h₁ : (1 : MvPolynomial σ ℚ) ∈ T := by simpa [fallingProduct, falling] using hb 0
  have hX (i : σ) (Q : MvPolynomial σ ℚ) (hQ : Q ∈ T) : Q * MvPolynomial.X i ∈ T := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hQ
    · rintro _ ⟨e, rfl⟩
      rw [fallingProduct_mul_X]
      exact T.add_mem (hb _) (T.smul_mem _ (hb _))
    · simp
    · intro x y _ _ hx hy
      simpa only [add_mul] using T.add_mem hx hy
    · intro a x _ hx
      simpa only [smul_mul_assoc] using T.smul_mem a hx
  change P ∈ T
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.C_eq_smul_one]; exact T.smul_mem a h₁
  | add P Q hP hQ => exact T.add_mem hP hQ
  | mul_X P i hP => exact hX i P hP

private lemma eval_falling {σ : Type*} (v : σ → ℕ) (i : σ) (a : ℕ) (hi : 0 < v i) :
    aeval (fun j => (v j : ℚ)) (falling i a) =
      (a.factorial : ℚ) * ((v i - 1).choose a : ℚ) := by
  simp only [falling, map_prod, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply]
  rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
    ← descPochhammer_eval_eq_descFactorial, descPochhammer_eval_eq_prod_range]
  refine prod_congr rfl fun j _ => ?_
  rw [Nat.cast_sub hi, Nat.cast_one]
  ring

private def blockIndex {r : ℕ} (e : Coordinate r → ℕ) : List ℕ :=
  szBlockIndex (List.ofFn fun j : Fin r => (e (Sum.inr j) + 1, e (Sum.inl j) + 1))

private def blockWeight {r : ℕ} (e : Coordinate r → ℕ) (p : StanleyTuple r) : ℚ :=
  ∏ i, ((gapCoordinates p i - 1).choose (e i) : ℚ)

private lemma coeff_block {r : ℕ} (e : Coordinate r → ℕ) (N : ℕ) :
    coeff N (szQMZV (blockIndex e)) = ∑ p ∈ stanleyPartitions r N, blockWeight e p := by
  classical
  rw [blockIndex, coeff_szQMZV_szBlockIndex_eq_sum_choose _ _ _ (by omega) (by omega)]
  refine sum_congr ?_ fun p _ => ?_
  · ext p
    simp only [mem_stanleyPartitions, mem_filter, mem_product, Fintype.mem_piFinset, mem_range]
    refine ⟨fun h => h.2, fun h => ⟨⟨?_, ?_⟩, h⟩⟩
    · intro j
      have hw : p.1 j * p.2 j ≤ N :=
        h.2.2.2 ▸ single_le_sum (fun i _ => Nat.zero_le (p.1 i * p.2 i)) (mem_univ j)
      exact Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right _ (h.2.2.1 j)).trans hw)
    · intro j
      have hw : p.1 j * p.2 j ≤ N :=
        h.2.2.2 ▸ single_le_sum (fun i _ => Nat.zero_le (p.1 i * p.2 i)) (mem_univ j)
      exact Nat.lt_succ_of_le ((Nat.le_mul_of_pos_left _ (h.2.1 j)).trans hw)
  · simp only [blockWeight, Fintype.prod_sum_type, gapCoordinates, Sum.elim_inl, Sum.elim_inr,
      gap, nextPart, Nat.add_sub_cancel, Nat.cast_mul, prod_mul_distrib]
    exact mul_comm _ _

private def blockScale {r : ℕ} (e : Coordinate r → ℕ) : ℚ :=
  ∏ i, ((e i).factorial : ℚ)

private lemma blockScale_ne_zero {r : ℕ} (e : Coordinate r → ℕ) : blockScale e ≠ 0 := by
  exact prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (e i))

private lemma eval_fallingProduct {r N : ℕ} (e : Coordinate r → ℕ) {p : StanleyTuple r}
    (hp : p ∈ stanleyPartitions r N) :
    aeval (fun i => (gapCoordinates p i : ℚ)) (fallingProduct e) =
      blockScale e * blockWeight e p := by
  obtain ⟨hm, hm₀, hn, _⟩ := mem_stanleyPartitions.mp hp
  rw [fallingProduct, map_prod, blockScale, blockWeight, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  apply eval_falling
  cases i with
  | inl j => exact Nat.sub_pos_of_lt (nextPart_lt hm hm₀ j)
  | inr j => exact hn j

private lemma block_head (kd : List (ℕ × ℕ)) (hk : ∀ p ∈ kd, 1 ≤ p.1) :
    ∀ a ∈ (szBlockIndex kd).head?, 1 ≤ a := by
  cases kd with
  | nil => simp [szBlockIndex]
  | cons p ps => simpa [szBlockIndex] using hk p (by simp)

private lemma gapSeries_mem {r : ℕ} (P : PartitionPolynomial r) :
    partitionSeries (fun p i => (gapCoordinates p i : ℚ)) P ∈ qMZVSpace 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ (fallingProduct_spans P)
  · rintro _ ⟨e, rfl⟩
    have h : partitionSeries (fun p i => (gapCoordinates p i : ℚ)) (fallingProduct e) =
        blockScale e • szQMZV (blockIndex e) := by
      ext N
      rw [coeff_partitionSeries]
      rw [coeff_smul, coeff_block, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun p hp => eval_fallingProduct e hp
    rw [h]
    apply (qMZVSpace 0).smul_mem
    rw [qMZVSpace_zero_eq_span_szQMZV.1]
    refine Submodule.subset_span ⟨blockIndex e, block_head _ ?_, rfl⟩
    intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    omega
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact (qMZVSpace 0).add_mem hx hy
  · intro a x _ hx
    rw [map_smul]
    exact (qMZVSpace 0).smul_mem a hx

private lemma partitionSeries_mem {r : ℕ} (P : PartitionPolynomial r) :
    partitionSeries coordinates P ∈ qMZVSpace 0 := by
  have h : partitionSeries coordinates P =
      partitionSeries (fun p i => (gapCoordinates p i : ℚ)) (bind₁ toParts P) := by
    ext N
    simp only [coeff_partitionSeries]
    refine sum_congr rfl fun p hp => ?_
    rw [MvPolynomial.aeval_bind₁]
    simp_rw [eval_toParts hp]
  rw [h]
  exact gapSeries_mem _

private lemma block_partitionSum {r : ℕ} (e : Coordinate r → ℕ) (N : ℕ) :
    coeff N (szQMZV (blockIndex e)) =
      partitionSum coordinates N ((blockScale e)⁻¹ • bind₁ toGaps (fallingProduct e)) := by
  rw [coeff_block]
  refine sum_congr rfl fun p hp => ?_
  rw [map_smul, MvPolynomial.aeval_bind₁]
  simp_rw [eval_toGaps hp]
  rw [eval_fallingProduct e hp, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (blockScale_ne_zero e),
    one_mul]

private lemma split_blocks (w : List ℕ) :
    ∃ n kd, w = List.replicate n 0 ++ szBlockIndex kd ∧
      ∀ p ∈ kd, 1 ≤ p.1 ∧ 1 ≤ p.2 := by
  induction w with
  | nil => exact ⟨0, [], rfl, by simp⟩
  | cons a w ih =>
    obtain ⟨n, kd, rfl, hkd⟩ := ih
    cases a with
    | zero => exact ⟨n + 1, kd, by simp [List.replicate_succ], hkd⟩
    | succ a =>
      refine ⟨0, (a + 1, n + 1) :: kd, ?_, ?_⟩
      · simp [szBlockIndex]
      · simpa using hkd

private lemma blocks_of_admissible (w : List ℕ) (hw : ∀ a ∈ w.head?, 1 ≤ a) :
    ∃ (r : ℕ) (e : Coordinate r → ℕ), w = blockIndex e := by
  obtain ⟨n, kd, h, hkd⟩ := split_blocks w
  cases n with
  | zero =>
    let e : Coordinate kd.length → ℕ :=
      Sum.elim (fun j => (kd.get j).2 - 1) fun j => (kd.get j).1 - 1
    refine ⟨kd.length, e, ?_⟩
    have hpair (j : Fin kd.length) : (e (Sum.inr j) + 1, e (Sum.inl j) + 1) = kd.get j := by
      obtain ⟨h₁, h₂⟩ := hkd _ (List.get_mem _ _)
      exact Prod.ext (Nat.sub_add_cancel h₁) (Nat.sub_add_cancel h₂)
    simpa [blockIndex, hpair] using h
  | succ n =>
    have ha := hw 0 (by simp [h, List.replicate_succ])
    omega

private def HasPartitionPolynomials (S : ℚ⟦X⟧) : Prop :=
  ∃ (f₀ : ℚ) (f : (r : ℕ) → PartitionPolynomial r) (R : ℕ),
    (∀ r, R < r → f r = 0) ∧
    ∀ N, coeff N S = if N = 0 then f₀ else ∑ r ∈ Icc 1 N, partitionSum coordinates N (f r)

private lemma constant_hasPartitionPolynomials (c : ℚ) :
    HasPartitionPolynomials (PowerSeries.C c) :=
  ⟨c, fun _ => 0, 0, fun _ _ => rfl, fun N => by simp [partitionSum, coeff_C]⟩

private lemma sz_hasPartitionPolynomials (w : List ℕ) (hw : ∀ a ∈ w.head?, 1 ≤ a) :
    HasPartitionPolynomials (szQMZV w) := by
  obtain ⟨r, e, rfl⟩ := blocks_of_admissible w hw
  cases r with
  | zero =>
    simpa [blockIndex, szBlockIndex, szQMZV_nil] using constant_hasPartitionPolynomials 1
  | succ r =>
    let P := (blockScale e)⁻¹ • bind₁ toGaps (fallingProduct e)
    let f (s : ℕ) : PartitionPolynomial s := if h : r + 1 = s then h ▸ P else 0
    refine ⟨0, f, r + 1, fun s hs => dite_eq_right (by omega), fun N => ?_⟩
    rw [block_partitionSum]
    by_cases hN : N = 0
    · rw [ite_eq_left hN, partitionSum_eq_zero (by omega)]
    rw [ite_eq_right hN]
    by_cases h : r + 1 ≤ N
    · rw [sum_eq_single_of_mem (r + 1) (mem_Icc.mpr ⟨by omega, h⟩)]
      · simp [f, P]
      · intro s _ hs
        simp [f, Ne.symm hs, partitionSum]
    · rw [partitionSum_eq_zero (by omega)]
      symm
      apply sum_eq_zero
      intro s hs
      have hs' : r + 1 ≠ s := by have := (mem_Icc.mp hs).2; omega
      simp [f, hs', partitionSum]

private lemma hasPartitionPolynomials_add {S T : ℚ⟦X⟧}
    (hS : HasPartitionPolynomials S) (hT : HasPartitionPolynomials T) :
    HasPartitionPolynomials (S + T) := by
  obtain ⟨c, f, R, hf, hS⟩ := hS
  obtain ⟨d, g, U, hg, hT⟩ := hT
  refine ⟨c + d, fun r => f r + g r, max R U, ?_, fun N => ?_⟩
  · intro r hr
    simp only [hf r ((le_max_left _ _).trans_lt hr), hg r ((le_max_right _ _).trans_lt hr),
      add_zero]
  rw [map_add, hS N, hT N]
  split <;> simp [partitionSum, sum_add_distrib]

private lemma hasPartitionPolynomials_smul (a : ℚ) {S : ℚ⟦X⟧}
    (hS : HasPartitionPolynomials S) : HasPartitionPolynomials (a • S) := by
  obtain ⟨c, f, R, hf, hS⟩ := hS
  refine ⟨a • c, fun r => a • f r, R, fun r hr => by simp [hf r hr], fun N => ?_⟩
  rw [coeff_smul, hS N]
  split <;> simp [partitionSum, mul_sum]

private lemma bounded_partitionSum (f : (r : ℕ) → PartitionPolynomial r) {R : ℕ}
    (hf : ∀ r, R < r → f r = 0) (N : ℕ) :
    ∑ r ∈ Icc 1 R, partitionSum coordinates N (f r) =
      ∑ r ∈ Icc 1 N, partitionSum coordinates N (f r) := by
  rcases le_total R N with h | h
  · apply sum_subset (Icc_subset_Icc_right h)
    intro r hr hnot
    rw [hf r (by have := (mem_Icc.mp hr).1; simp only [mem_Icc, not_and] at hnot; omega)]
    simp [partitionSum]
  · symm
    apply sum_subset (Icc_subset_Icc_right h)
    intro r hr hnot
    exact partitionSum_eq_zero
      (by have := (mem_Icc.mp hr).1; simp only [mem_Icc, not_and] at hnot; omega) _ _

private lemma mem_of_hasPartitionPolynomials {S : ℚ⟦X⟧} (h : HasPartitionPolynomials S) :
    S ∈ qMZVSpace 0 := by
  obtain ⟨c, f, R, hf, hS⟩ := h
  have heq : S = PowerSeries.C c + ∑ r ∈ Icc 1 R, partitionSeries coordinates (f r) := by
    ext N
    simp only [hS, map_add, map_sum, coeff_C, coeff_partitionSeries]
    rw [bounded_partitionSum f hf N]
    split
    · subst N
      simp
    · simp
  rw [heq]
  apply (qMZVSpace 0).add_mem
  · rw [show PowerSeries.C c = c • (1 : ℚ⟦X⟧) by simp [Algebra.smul_def]]
    exact (qMZVSpace 0).smul_mem c (one_mem_qMZVSpace 0)
  · exact (qMZVSpace 0).sum_mem fun r _ => partitionSeries_mem (f r)

end Helpers

/-- **Polynomial functions on partitions characterize $\mathcal{Z}_q$.** Let
$\mathcal{Z}_q = \mathcal{Z}_{q,0}$ be the space of general qMZVs, and for natural numbers $r$
and $N$ let $\mathcal{P}_r(N)$ be the set of partitions of $N$ of length $r$ in Stanley
coordinates. A power series $S = \sum_{N \ge 0} a_N q^N \in \mathbb{Q}[[q]]$ lies in
$\mathcal{Z}_q$ if and only if there are $f_0 \in \mathbb{Q}$, polynomials
$f_r \in \mathbb{Q}[X_1, \dots, X_r, Y_1, \dots, Y_r]$ for $r \ge 1$ and a natural number $R$
with $f_r = 0$ for every $r > R$, such that $a_0 = f_0$ and, for every $N \ge 1$,

$$a_N = \sum_{r=1}^{N} \sum_{(\mathbf{m}, \mathbf{n}) \in \mathcal{P}_r(N)}
f_r(\mathbf{m}, \mathbf{n}),$$

where $f_r(\mathbf{m}, \mathbf{n})$ is the value of $f_r$ at $X_i = m_i$, $Y_i = n_i$.

The sum over $r$ stops at $N$, which loses nothing because $\mathcal{P}_r(N)$ is empty for
$r > N$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Theorem 19 (`integers-2024-A6-thm-19`). -/
public theorem mem_qMZVSpace_zero_iff_exists_mvPolynomial (S : ℚ⟦X⟧) :
    S ∈ qMZVSpace 0 ↔ ∃ (f₀ : ℚ) (f : (r : ℕ) → MvPolynomial (Fin r ⊕ Fin r) ℚ) (R : ℕ),
      (∀ r, R < r → f r = 0) ∧
      ∀ N, coeff N S = if N = 0 then f₀ else
        ∑ r ∈ Finset.Icc 1 N, ∑ p ∈ stanleyPartitions r N,
          MvPolynomial.eval (Sum.elim (fun j => (p.1 j : ℚ)) fun j => (p.2 j : ℚ)) (f r)
    := by
  change S ∈ qMZVSpace 0 ↔ HasPartitionPolynomials S
  constructor
  · intro h
    rw [qMZVSpace_zero_eq_span_szQMZV.1] at h
    refine Submodule.span_induction ?_ ?_ ?_ ?_ h
    · rintro _ ⟨w, hw, rfl⟩
      exact sz_hasPartitionPolynomials w hw
    · simpa using constant_hasPartitionPolynomials 0
    · intro x y _ _ hx hy
      exact hasPartitionPolynomials_add hx hy
    · intro a x _ hx
      exact hasPartitionPolynomials_smul a hx
  · exact mem_of_hasPartitionPolynomials

end

end MetaMathlibExt
