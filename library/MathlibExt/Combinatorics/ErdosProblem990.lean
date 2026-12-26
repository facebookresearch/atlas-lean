/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.SimpleRing.Principal

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Erdős Problem 990

Angular root counts, sparse coefficient invariants, and the refutation of the proposed
discrepancy estimate. For each `N ≥ 1` and sufficiently large `K`, centering an antiderivative
of `(X^K - 1)^N` at `1` and rescaling gives a complex polynomial with nonzero constant and
leading coefficients, positive degree, at most `N + 2` nonzero coefficients, `MParam ≤ 3`,
and a positive root of multiplicity at least `N + 1`. The estimate on
`[0, π / natDegree f]` contradicts the resulting root count.

The relationship of this Lean proof to the companion formalization cited below has not
been established.

The proof follows the source's argument with a different explicit polynomial, the centred and
rescaled antiderivative of $(x^K - 1)^N$, in place of the source's lacunary polynomial with
exponents $0, 1, K, \dots, K^N$.

Source: Alexeev, Putterman, Sawhney, Sellke, Valiant, Short proofs in combinatorics,
probability and number theory II, Theorem 5.1, https://arxiv.org/abs/2604.06609v1;
plby/lean-proofs Erdos990.lean (same bytes at 1268917 and 8822f7d),
https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/v4.29.1/ErdosProblems/Erdos990.lean;
Erdős Problems #990, https://www.erdosproblems.com/990. The source is a preprint; no published
version is listed.

Problem record from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record `EP-990`), CC BY
4.0.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.ErdosProblem990Wanted

open Polynomial

/-- The argument of `z` moved from `Complex.arg`'s range `(-π, π]` to `[0, 2π)` by adding `2π` to
negative values. -/
noncomputable def normalizedArg (z : ℂ) : ℝ :=
  if z.arg < 0 then z.arg + 2 * Real.pi else z.arg

/-- The sum of the absolute values of the coefficients of `f` in degrees `0, ..., natDegree f`. -/
noncomputable def sumAbsCoeffs (f : Polynomial ℂ) : ℝ :=
  ∑ i ∈ Finset.range (f.natDegree + 1), ‖f.coeff i‖

/-- The number of nonzero coefficients of `f` in degrees `0, ..., natDegree f`. -/
noncomputable def numNonZeroCoeffs (f : Polynomial ℂ) : ℕ :=
  ((Finset.range (f.natDegree + 1)).filter (fun i => f.coeff i ≠ 0)).card

/-- `sumAbsCoeffs f` divided by the square root of the product of the absolute values of the
constant and leading coefficients of `f`. -/
noncomputable def MParam (f : Polynomial ℂ) : ℝ :=
  sumAbsCoeffs f / Real.sqrt (‖f.coeff 0‖ * ‖f.leadingCoeff‖)

/-- The number of nonzero roots of `f`, counted with multiplicity, whose `normalizedArg` lies in the
closed interval `[a, b]`. -/
noncomputable def countArgsInInterval (f : Polynomial ℂ) (a b : ℝ) : ℕ :=
  (f.roots.filter (fun z => z ≠ 0 ∧ a ≤ normalizedArg z ∧ normalizedArg z ≤ b)).card

/-- There is a constant `C > 0` such that, for every complex polynomial `f` with nonzero constant
and leading coefficients and every `0 ≤ a ≤ b ≤ 2π`, the root count `countArgsInInterval f a b`
differs from `(b - a) / (2π) * natDegree f` by at most `C * √(n * log M)`, where `n =
numNonZeroCoeffs f` and `M = MParam f`. -/
def conjecture : Prop :=
  ∃ (C : ℝ), C > 0 ∧
    ∀ (f : Polynomial ℂ), (f.coeff 0 ≠ 0 ∧ f.leadingCoeff ≠ 0) →
      ∀ (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ 2 * Real.pi →
        let n : ℝ := (numNonZeroCoeffs f : ℝ)
        let M : ℝ := MParam f
        let d : ℝ := (f.natDegree : ℝ)
        let cnt : ℝ := (countArgsInInterval f a b : ℝ)
        let len : ℝ := b - a
        |cnt - len / (2 * Real.pi) * d| ≤ C * Real.sqrt (n * Real.log M)

private noncomputable def primitive (q : ℝ[X]) (K : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (q.natDegree + 1),
    monomial (K * j + 1) (q.coeff j / (K * j + 1 : ℕ))

private theorem derivative_primitive (q : ℝ[X]) (K : ℕ) :
    derivative (primitive q K) = q.comp (X ^ K) := by
  classical
  unfold primitive
  rw [derivative_sum]
  conv_rhs => rw [q.as_sum_range]
  simp only [sum_comp, monomial_comp, derivative_monomial, Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro j hj
  have hne : ((K * j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hne ⊢
  rw [div_mul_cancel₀ _ hne]
  rw [← C_mul_X_pow_eq_monomial, pow_mul]

private noncomputable def centeredPrimitive (q : ℝ[X]) (K : ℕ) : ℝ[X] :=
  primitive q K - C ((primitive q K).eval 1)

private theorem centeredPrimitive_root (q : ℝ[X]) (K : ℕ) :
    (centeredPrimitive q K).IsRoot 1 := by
  simp [IsRoot, centeredPrimitive]

private theorem centeredPrimitive_derivative (q : ℝ[X]) (K : ℕ) :
    derivative (centeredPrimitive q K) = q.comp (X ^ K) := by
  simp [centeredPrimitive, derivative_primitive]

private theorem centeredPrimitive_multiplicity (N K : ℕ) (hK : 1 ≤ K) :
    N + 1 ≤ (centeredPrimitive ((X - C 1) ^ N) K).rootMultiplicity 1 := by
  have hroot : (X ^ K - C (1 : ℝ)).IsRoot 1 := by simp [IsRoot]
  have hp : (X ^ K - C (1 : ℝ)) ^ N ≠ 0 := by
    apply pow_ne_zero
    intro h
    have hh := congrArg (fun p : ℝ[X] => p.natDegree) (sub_eq_zero.mp h)
    simp only [natDegree_X_pow, natDegree_C] at hh
    omega
  have hderiv : derivative (centeredPrimitive ((X - C 1) ^ N) K) =
      (X ^ K - C 1) ^ N := by
    simp [centeredPrimitive_derivative]
  have hdiv : (X - C (1 : ℝ)) ^ N ∣ (X ^ K - C 1) ^ N :=
    pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hroot) N
  have hmult : N ≤ (derivative (centeredPrimitive ((X - C 1) ^ N) K)).rootMultiplicity 1 := by
    rw [hderiv]
    exact (le_rootMultiplicity_iff hp).mpr hdiv
  have hf : centeredPrimitive ((X - C 1) ^ N) K ≠ 0 := by
    intro h
    apply hp
    exact hderiv.symm.trans (by rw [h, derivative_zero])
  have hpos := (rootMultiplicity_pos hf).mpr (centeredPrimitive_root _ _)
  rw [derivative_rootMultiplicity_of_root (centeredPrimitive_root _ _)] at hmult
  omega

private noncomputable def tilt (N : ℕ) (K : ℝ) : ℝ :=
  (2 * N * K) ^ (1 / ((N : ℝ) * K))

private theorem tilt_tendsto (N : ℕ) (hN : 1 ≤ N) :
    Filter.Tendsto (tilt N) Filter.atTop (nhds 1) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hbase : Filter.Tendsto (fun K : ℝ => 2 * N * K) Filter.atTop Filter.atTop :=
    (Filter.tendsto_const_mul_atTop_of_pos (by positivity)).mpr Filter.tendsto_id
  have h := (tendsto_rpow_div_mul_add 2 1 0 zero_ne_one).comp hbase
  apply h.congr'
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with K hK
  dsimp only [Function.comp_apply]
  unfold tilt
  congr 1
  simp only [one_mul, add_zero]
  field_simp

private theorem tilt_pow (N K j : ℕ) (hN : 1 ≤ N) (hK : 1 ≤ K) :
    tilt N K ^ (K * j + 1) = (2 * N * (K : ℝ)) ^ ((j : ℝ) / N) * tilt N K := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hk : (K : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hK)
  have hb : 0 ≤ 2 * (N : ℝ) * K := by positivity
  rw [pow_succ, tilt, ← Real.rpow_mul_natCast hb]
  congr 1
  push_cast
  field_simp

private theorem weighted_power_tendsto_zero (N j : ℕ) (hj : 0 < j) (hjN : j < N) :
    Filter.Tendsto (fun K : ℝ => (2 * N * K) ^ ((j : ℝ) / N) / (K * j + 1))
      Filter.atTop (nhds 0) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (lt_trans hj hjN)
  have hjpos : 0 < (j : ℝ) := by exact_mod_cast hj
  have hexp : 0 < 1 - (j : ℝ) / N := by
    rw [sub_pos, div_lt_one hn]
    exact_mod_cast hjN
  have hbase : Filter.Tendsto (fun K : ℝ => 2 * N * K) Filter.atTop Filter.atTop :=
    (Filter.tendsto_const_mul_atTop_of_pos (by positivity)).mpr Filter.tendsto_id
  have hpow := (tendsto_rpow_neg_atTop hexp).comp hbase
  have hinv : Filter.Tendsto (fun K : ℝ => 1 / K) Filter.atTop (nhds 0) :=
    by simpa only [one_div] using (tendsto_inv_atTop_zero :
      Filter.Tendsto (fun K : ℝ => K⁻¹) Filter.atTop (nhds 0))
  have hdenom : Filter.Tendsto (fun K : ℝ => 2 * N / ((j : ℝ) + 1 / K))
      Filter.atTop (nhds (2 * N / j)) := by
    have hd := (tendsto_const_nhds (x := 2 * (N : ℝ))).div
      ((tendsto_const_nhds (x := (j : ℝ))).add hinv) (by simpa using hjpos.ne')
    simp only [add_zero] at hd
    convert hd using 1
  have h := hpow.mul hdenom
  simp only [zero_mul] at h
  apply h.congr'
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with K hK
  have hb : 2 * (N : ℝ) * K ≠ 0 := by positivity
  dsimp only [Function.comp_apply]
  rw [neg_sub, Real.rpow_sub_one hb]
  field_simp

private theorem primitive_coeff (q : ℝ[X]) (K j : ℕ) (hK : 1 ≤ K)
    (hj : j ≤ q.natDegree) :
    (primitive q K).coeff (K * j + 1) = q.coeff j / (K * j + 1 : ℕ) := by
  classical
  unfold primitive
  rw [finsetSum_coeff]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i hi hij
    rw [coeff_monomial, Finsupp.single_apply]
    apply ite_eq_right
    intro heq
    apply hij
    nlinarith
  · intro hj'
    exact False.elim (hj' (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

private theorem primitive_natDegree (q : ℝ[X]) (K : ℕ) (hq : q ≠ 0) (hK : 1 ≤ K) :
    (primitive q K).natDegree = K * q.natDegree + 1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    unfold primitive
    rw [finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro j hj
    rw [coeff_monomial, Finsupp.single_apply, ite_eq_right]
    intro heq
    have hj' : j ≤ q.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    nlinarith
  · rw [primitive_coeff q K q.natDegree hK le_rfl]
    apply div_ne_zero (by simpa only [coeff_natDegree] using (leadingCoeff_ne_zero.mpr hq))
    positivity

private theorem primitive_eval_one_tendsto (q : ℝ[X]) :
    Filter.Tendsto (fun K : ℕ => (primitive q K).eval 1) Filter.atTop (nhds (q.coeff 0)) := by
  classical
  have hterm : ∀ j ∈ Finset.range (q.natDegree + 1),
      Filter.Tendsto (fun K : ℕ => q.coeff j / (K * j + 1 : ℕ)) Filter.atTop
        (nhds (if j = 0 then q.coeff 0 else 0)) := by
    intro j hj
    by_cases hj0 : j = 0
    · subst j
      simp only [mul_zero, zero_add, Nat.cast_one, div_one, ite_true]
      exact tendsto_const_nhds
    · rw [ite_eq_right hj0]
      have hmono : StrictMono (fun K : ℕ => K * j + 1) := by
        intro a b hab
        nlinarith [Nat.pos_of_ne_zero hj0]
      have hdiv := hmono.tendsto_atTop
      have hreal := (tendsto_natCast_atTop_atTop :
        Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop).comp hdiv
      exact (tendsto_const_nhds.div_atTop hreal)
  have h := tendsto_finsetSum (Finset.range (q.natDegree + 1)) hterm
  simpa [primitive, eval_finsetSum] using h

private noncomputable def scaledPrimitive (q : ℝ[X]) (K : ℕ) (t : ℝ) : ℂ[X] :=
  ((centeredPrimitive q K).comp (C t * X)).map Complex.ofRealHom

private theorem scaledPrimitive_multiplicity (N K : ℕ) (t : ℝ)
    (hK : 1 ≤ K) (ht : 0 < t) :
    N + 1 ≤ (scaledPrimitive ((X - C 1) ^ N) K t).rootMultiplicity ((1 / t : ℝ) : ℂ) := by
  unfold scaledPrimitive
  have hmap := eq_rootMultiplicity_map
    (p := (centeredPrimitive ((X - C 1) ^ N) K).comp (C t * X))
    (f := Complex.ofRealHom) Complex.ofReal_injective (1 / t)
  rw [Complex.ofRealHom_eq_coe] at hmap
  rw [← hmap]
  have h := rootMultiplicity_comp_C_mul_X_add_C
    (centeredPrimitive ((X - C 1) ^ N) K) t 0 (1 / t) (isUnit_iff_ne_zero.mpr ht.ne')
  simp only [C_0, add_zero, mul_one_div_cancel ht.ne'] at h
  rw [h]
  exact centeredPrimitive_multiplicity N K hK

private theorem scaledPrimitive_expansion (q : ℝ[X]) (K : ℕ) (t : ℝ) :
    scaledPrimitive q K t =
      (∑ j ∈ Finset.range (q.natDegree + 1),
        monomial (K * j + 1) ((q.coeff j / (K * j + 1 : ℕ) * t ^ (K * j + 1) : ℝ) : ℂ)) -
      C (((primitive q K).eval 1 : ℝ) : ℂ) := by
  classical
  simp only [scaledPrimitive, centeredPrimitive, sub_comp, C_comp, primitive, sum_comp,
    monomial_comp, Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_pow,
    map_X, mul_pow]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  simp [← C_mul_X_pow_eq_monomial, Complex.ofReal_mul, mul_assoc]

private theorem scaledPrimitive_natDegree (q : ℝ[X]) (K : ℕ) (t : ℝ)
    (hq : q ≠ 0) (hK : 1 ≤ K) (ht : 0 < t) :
    (scaledPrimitive q K t).natDegree = K * q.natDegree + 1 := by
  unfold scaledPrimitive
  rw [natDegree_map_eq_of_injective Complex.ofReal_injective, natDegree_comp]
  have hlinear : (C t * X : ℝ[X]).natDegree = 1 := by
    rw [natDegree_C_mul_X t ht.ne']
  rw [hlinear, mul_one]
  unfold centeredPrimitive
  rw [natDegree_sub_C, primitive_natDegree q K hq hK]

private theorem scaledPrimitive_coeff_zero (q : ℝ[X]) (K : ℕ) (t : ℝ) :
    (scaledPrimitive q K t).coeff 0 = -((primitive q K).eval 1 : ℝ) := by
  classical
  rw [scaledPrimitive_expansion]
  simp

private theorem scaledPrimitive_leadingCoeff (q : ℝ[X]) (K : ℕ) (t : ℝ)
    (hq : q ≠ 0) (hK : 1 ≤ K) (ht : 0 < t) :
    (scaledPrimitive q K t).leadingCoeff =
      ((q.leadingCoeff / (K * q.natDegree + 1 : ℕ) * t ^ (K * q.natDegree + 1) : ℝ) : ℂ) := by
  classical
  rw [← coeff_natDegree, scaledPrimitive_natDegree q K t hq hK ht,
    scaledPrimitive_expansion, coeff_sub, finsetSum_coeff]
  have hC : (C (((primitive q K).eval 1 : ℝ) : ℂ)).coeff (K * q.natDegree + 1) = 0 := by
    simp
  rw [hC, sub_zero, Finset.sum_eq_single q.natDegree]
  · simp [coeff_natDegree]
  · intro j hj hjne
    rw [coeff_monomial, Finsupp.single_apply, ite_eq_right]
    intro heq
    apply hjne
    nlinarith
  · simp

private theorem sparse_sumAbsCoeffs_le (s : Finset ℕ) (e : ℕ → ℕ) (a : ℕ → ℂ) (c : ℂ) :
    sumAbsCoeffs
      ((∑ j ∈ s, monomial (e j) (a j)) - C c) ≤ (∑ j ∈ s, ‖a j‖) + ‖c‖ := by
  classical
  let f := (∑ j ∈ s, monomial (e j) (a j)) - C c
  let r := Finset.range (f.natDegree + 1)
  have hsingle : ∀ n b, (∑ i ∈ r, ‖(monomial n b : ℂ[X]).coeff i‖) ≤ ‖b‖ := by
    intro n b
    simp only [coeff_monomial, Finsupp.single_apply, apply_ite norm, norm_zero]
    simp only [Finset.sum_ite_eq']
    split_ifs <;> simp
  change (∑ i ∈ r, ‖f.coeff i‖) ≤ _
  calc
    (∑ i ∈ r, ‖f.coeff i‖) ≤
        ∑ i ∈ r, ((∑ j ∈ s, ‖(monomial (e j) (a j)).coeff i‖) + ‖(C c).coeff i‖) := by
      apply Finset.sum_le_sum
      intro i hi
      change ‖((∑ j ∈ s, monomial (e j) (a j)).coeff i) - (C c).coeff i‖ ≤ _
      rw [finsetSum_coeff]
      exact (norm_sub_le _ _).trans (add_le_add (norm_sum_le _ _) (le_refl _))
    _ = (∑ j ∈ s, ∑ i ∈ r, ‖(monomial (e j) (a j)).coeff i‖) +
        ∑ i ∈ r, ‖(C c).coeff i‖ := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
    _ ≤ (∑ j ∈ s, ‖a j‖) + ‖c‖ := by
      apply add_le_add (Finset.sum_le_sum (fun j hj => hsingle (e j) (a j)))
      simpa only [monomial_zero_left] using hsingle 0 c

private theorem sparse_numNonZeroCoeffs_le (s : Finset ℕ) (e : ℕ → ℕ) (a : ℕ → ℂ) (c : ℂ) :
    numNonZeroCoeffs
      ((∑ j ∈ s, monomial (e j) (a j)) - C c) ≤ s.card + 1 := by
  classical
  let f := (∑ j ∈ s, monomial (e j) (a j)) - C c
  have hs : ((Finset.range (f.natDegree + 1)).filter (fun i => f.coeff i ≠ 0)) ⊆
      insert 0 (s.image e) := by
    intro i hi
    by_contra h
    have hi0 : i ≠ 0 := by
      intro h0
      apply h
      simp [h0]
    have hsum : (∑ j ∈ s, monomial (e j) (a j)).coeff i = 0 := by
      rw [finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro j hj
      rw [coeff_monomial, Finsupp.single_apply, ite_eq_right]
      intro heq
      apply h
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, hj, heq.symm⟩)
    apply (Finset.mem_filter.mp hi).2
    change ((∑ j ∈ s, monomial (e j) (a j)) - C c).coeff i = 0
    rw [coeff_sub, hsum]
    simp [coeff_C, hi0]
  exact (Finset.card_le_card hs).trans
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1))

private noncomputable def weight (N j K : ℕ) : ℝ :=
  ‖((X - C (1 : ℝ)) ^ N).coeff j‖ * tilt N K ^ (K * j + 1) / (K * j + 1 : ℕ)

private theorem weight_tendsto (N j : ℕ) (hN : 1 ≤ N) (hj : j ≤ N) :
    Filter.Tendsto (weight N j) Filter.atTop
      (nhds (if j = 0 then 1 else if j = N then 2 else 0)) := by
  have hcast : Filter.Tendsto (fun K : ℕ => (K : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have ht := (tilt_tendsto N hN).comp hcast
  have hq0 : ‖((X - C (1 : ℝ)) ^ N).coeff 0‖ = 1 := by
    rw [coeff_zero_eq_eval_zero]
    simp
  have hqN : ‖((X - C (1 : ℝ)) ^ N).coeff N‖ = 1 := by
    have hd : ((X - C (1 : ℝ)) ^ N).natDegree = N := by
      simp only [natDegree_pow, natDegree_X_sub_C, mul_one]
    calc
      ‖((X - C (1 : ℝ)) ^ N).coeff N‖ =
          ‖((X - C (1 : ℝ)) ^ N).coeff ((X - C (1 : ℝ)) ^ N).natDegree‖ := by rw [hd]
      _ = ‖((X - C (1 : ℝ)) ^ N).leadingCoeff‖ := by rw [coeff_natDegree]
      _ = 1 := by
        rw [((monic_X_sub_C (1 : ℝ)).pow N).leadingCoeff]
        norm_num
  by_cases hj0 : j = 0
  · subst j
    have hw0 : weight N 0 = (fun K : ℕ => tilt N K) := by
      ext K
      simp only [weight, mul_zero, zero_add, Nat.cast_one, div_one, pow_one, hq0, one_mul]
    rw [hw0]
    simpa only [Function.comp_def, ite_true] using ht
  · rw [ite_eq_right hj0]
    by_cases hjN : j = N
    · subst j
      rw [ite_eq_left rfl]
      have hn : 0 < (N : ℝ) := by exact_mod_cast hN
      have hi : Filter.Tendsto (fun K : ℕ => (K : ℝ)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp hcast
      have hden : Filter.Tendsto (fun K : ℕ => 2 * N / ((N : ℝ) + (K : ℝ)⁻¹))
          Filter.atTop (nhds 2) := by
        have hd := (tendsto_const_nhds (x := 2 * (N : ℝ))).div
          ((tendsto_const_nhds (x := (N : ℝ))).add hi) (by simpa using hn.ne')
        simp only [add_zero, mul_div_cancel_right₀ _ hn.ne'] at hd
        convert hd using 1
      have h := hden.mul ht
      simp only [mul_one] at h
      apply h.congr'
      filter_upwards [Filter.eventually_ge_atTop 1] with K hK
      dsimp only [Function.comp_apply]
      rw [weight, hqN, one_mul, tilt_pow N K N hN hK]
      simp only [div_self hn.ne', Real.rpow_one]
      push_cast
      field_simp
    · rw [ite_eq_right hjN]
      have hpower := (weighted_power_tendsto_zero N j (Nat.pos_of_ne_zero hj0)
        (lt_of_le_of_ne hj hjN)).comp hcast
      have h := (tendsto_const_nhds (x := ‖((X - C (1 : ℝ)) ^ N).coeff j‖)).mul
        (hpower.mul ht)
      simp only [zero_mul, mul_zero] at h
      apply h.congr'
      filter_upwards [Filter.eventually_ge_atTop 1] with K hK
      dsimp only [Function.comp_apply]
      rw [weight, tilt_pow N K j hN hK]
      push_cast
      ring

private noncomputable def height (N K : ℕ) : ℝ :=
  (‖(primitive ((X - C (1 : ℝ)) ^ N) K).eval 1‖ +
    ∑ j ∈ Finset.range (N + 1), weight N j K) /
    Real.sqrt (‖(primitive ((X - C (1 : ℝ)) ^ N) K).eval 1‖ * weight N N K)

private theorem constant_norm_tendsto (N : ℕ) :
    Filter.Tendsto (fun K : ℕ => ‖(primitive ((X - C (1 : ℝ)) ^ N) K).eval 1‖)
      Filter.atTop (nhds 1) := by
  have hq0 : ‖((X - C (1 : ℝ)) ^ N).coeff 0‖ = 1 := by
    rw [coeff_zero_eq_eval_zero]
    simp
  have h := (primitive_eval_one_tendsto ((X - C (1 : ℝ)) ^ N)).norm
  rw [hq0] at h
  exact h

private theorem height_tendsto (N : ℕ) (hN : 1 ≤ N) :
    Filter.Tendsto (height N) Filter.atTop (nhds (4 / Real.sqrt 2)) := by
  classical
  have hs := tendsto_finsetSum (Finset.range (N + 1))
    (fun j hj => weight_tendsto N j hN (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  have hsum : (∑ j ∈ Finset.range (N + 1), (if j = 0 then (1 : ℝ) else
      if j = N then 2 else 0)) = 3 := by
    have hn : N ≠ 0 := Nat.ne_of_gt hN
    have heq : ∀ j : ℕ, (if j = 0 then (1 : ℝ) else if j = N then 2 else 0) =
        (if j = 0 then 1 else 0) + (if j = N then 2 else 0) := by
      intro j
      by_cases hj0 : j = 0 <;> by_cases hjN : j = N <;> simp_all
    simp_rw [heq]
    norm_num [Finset.sum_add_distrib]
  rw [hsum] at hs
  have hden := ((constant_norm_tendsto N).mul (weight_tendsto N N hN le_rfl)).sqrt
  simp only [ite_eq_right (Nat.ne_of_gt hN), ite_true, one_mul] at hden
  have h := ((constant_norm_tendsto N).add hs).div hden (by positivity)
  unfold height
  simpa only [Pi.div_def, show (1 : ℝ) + 3 = 4 by norm_num] using h

private theorem scaledPrimitive_MParam_le_height (N K : ℕ) (hN : 1 ≤ N) (hK : 1 ≤ K) :
    MParam
      (scaledPrimitive ((X - C 1) ^ N) K (tilt N K)) ≤ height N K := by
  classical
  let q : ℝ[X] := (X - C 1) ^ N
  have hq : q ≠ 0 := ((monic_X_sub_C (1 : ℝ)).pow N).ne_zero
  have hqd : q.natDegree = N := by
    simp only [q, natDegree_pow, natDegree_X_sub_C, mul_one]
  have ht : 0 < tilt N K := Real.rpow_pos_of_pos (by positivity) _
  have hw : ∀ j : ℕ,
      ‖((q.coeff j / (K * j + 1 : ℕ) * tilt N K ^ (K * j + 1) : ℝ) : ℂ)‖ = weight N j K := by
    intro j
    unfold weight
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_div,
      abs_of_nonneg (pow_nonneg ht.le _),
      abs_of_nonneg (show (0 : ℝ) ≤ ((K * j + 1 : ℕ) : ℝ) by positivity)]
    dsimp only [q]
    ring
  have hs := sparse_sumAbsCoeffs_le (Finset.range (q.natDegree + 1))
    (fun j => K * j + 1)
    (fun j => ((q.coeff j / (K * j + 1 : ℕ) * tilt N K ^ (K * j + 1) : ℝ) : ℂ))
    (((primitive q K).eval 1 : ℝ) : ℂ)
  rw [← scaledPrimitive_expansion] at hs
  simp only [hw, hqd, Complex.norm_real, Real.norm_eq_abs] at hs
  have hzero : ‖(scaledPrimitive q K (tilt N K)).coeff 0‖ = ‖(primitive q K).eval 1‖ := by
    rw [scaledPrimitive_coeff_zero]
    simp
  have hlead : ‖(scaledPrimitive q K (tilt N K)).leadingCoeff‖ = weight N N K := by
    rw [scaledPrimitive_leadingCoeff q K _ hq hK ht, hqd]
    have hl : q.leadingCoeff = q.coeff N := by rw [← hqd, coeff_natDegree]
    rw [hl, hw]
  unfold MParam height
  rw [hzero, hlead]
  exact div_le_div_of_nonneg_right (by simpa only [Real.norm_eq_abs, add_comm] using hs)
    (Real.sqrt_nonneg _)

private theorem sparse_positive_root_family (N : ℕ) (hN : 1 ≤ N) :
    ∃ f : ℂ[X], ∃ r : ℝ,
      f.coeff 0 ≠ 0 ∧ f.leadingCoeff ≠ 0 ∧ 1 ≤ f.natDegree ∧
      numNonZeroCoeffs f ≤ N + 2 ∧
      MParam f ≤ 3 ∧ 0 < r ∧
      N + 1 ≤ f.rootMultiplicity (r : ℂ) := by
  have hlim : (4 : ℝ) / Real.sqrt 2 < 3 := by
    apply (div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hh := (height_tendsto N hN).eventually (Iio_mem_nhds hlim)
  have hc := (constant_norm_tendsto N).eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨K, hheight, hconstant, hK⟩ := (hh.and (hc.and (Filter.eventually_ge_atTop 1))).exists
  have ht : 0 < tilt N K := Real.rpow_pos_of_pos (by positivity) _
  let q : ℝ[X] := (X - C 1) ^ N
  let f := scaledPrimitive q K (tilt N K)
  have hq : q ≠ 0 := ((monic_X_sub_C (1 : ℝ)).pow N).ne_zero
  have hqd : q.natDegree = N := by
    simp only [q, natDegree_pow, natDegree_X_sub_C, mul_one]
  refine ⟨f, 1 / tilt N K, ?_, ?_, ?_, ?_, ?_, one_div_pos.mpr ht,
    scaledPrimitive_multiplicity N K _ hK ht⟩
  · change (scaledPrimitive q K (tilt N K)).coeff 0 ≠ 0
    rw [scaledPrimitive_coeff_zero]
    exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mp hconstant))
  · change (scaledPrimitive q K (tilt N K)).leadingCoeff ≠ 0
    rw [scaledPrimitive_leadingCoeff q K _ hq hK ht]
    apply Complex.ofReal_ne_zero.mpr
    apply mul_ne_zero
    · exact div_ne_zero (leadingCoeff_ne_zero.mpr hq) (by positivity)
    · exact pow_ne_zero _ ht.ne'
  · change 1 ≤ (scaledPrimitive q K (tilt N K)).natDegree
    rw [scaledPrimitive_natDegree q K _ hq hK ht]
    omega
  · change numNonZeroCoeffs
      (scaledPrimitive q K (tilt N K)) ≤ N + 2
    rw [scaledPrimitive_expansion]
    have hs := sparse_numNonZeroCoeffs_le (Finset.range (q.natDegree + 1))
      (fun j => K * j + 1)
      (fun j => ((q.coeff j / (K * j + 1 : ℕ) * tilt N K ^ (K * j + 1) : ℝ) : ℂ))
      (((primitive q K).eval 1 : ℝ) : ℂ)
    simpa only [Finset.card_range, hqd, Nat.add_assoc] using hs
  · exact (scaledPrimitive_MParam_le_height N K hN hK).trans (le_of_lt hheight)

private theorem positive_root_count_le (f : ℂ[X]) (r b : ℝ) (hr : 0 < r)
    (hb : 0 ≤ b) : f.rootMultiplicity (r : ℂ) ≤ countArgsInInterval f 0 b := by
  classical
  have harg : normalizedArg (r : ℂ) = 0 := by
    simp [normalizedArg, Complex.arg_ofReal_of_nonneg hr.le]
  have hmem : (r : ℂ) ≠ 0 ∧ 0 ≤ normalizedArg (r : ℂ) ∧
      normalizedArg (r : ℂ) ≤ b := by
    exact ⟨Complex.ofReal_ne_zero.mpr hr.ne', by simp [harg], by simpa [harg] using hb⟩
  unfold countArgsInInterval
  rw [← Polynomial.count_roots f,
    ← Multiset.count_filter_of_pos
      (p := fun z : ℂ => z ≠ 0 ∧ 0 ≤ normalizedArg z ∧ normalizedArg z ≤ b) hmem]
  exact Multiset.count_le_card _ _

private theorem MParam_pos (f : ℂ[X]) (h0 : f.coeff 0 ≠ 0)
    (hlead : f.leadingCoeff ≠ 0) : 0 < MParam f := by
  unfold MParam
  refine div_pos ?_ (Real.sqrt_pos.mpr (mul_pos (norm_pos_iff.mpr h0)
    (norm_pos_iff.mpr hlead)))
  apply lt_of_lt_of_le (norm_pos_iff.mpr h0)
  exact Finset.single_le_sum (fun i _ => norm_nonneg (f.coeff i)) (by simp)

private theorem refuted_of_sparse_positive_roots
    (hfamily : ∀ N : ℕ, 1 ≤ N → ∃ f : ℂ[X], ∃ r : ℝ,
      f.coeff 0 ≠ 0 ∧ f.leadingCoeff ≠ 0 ∧ 1 ≤ f.natDegree ∧
      numNonZeroCoeffs f ≤ N + 2 ∧ MParam f ≤ 3 ∧ 0 < r ∧
      N + 1 ≤ f.rootMultiplicity (r : ℂ)) : ¬ conjecture := by
  rintro ⟨C, hC, hbound⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (C ^ 2 * Real.log 3 + 1))
  have hlog : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hC2 : 0 ≤ C ^ 2 * Real.log 3 := mul_nonneg (sq_nonneg C) hlog
  have hNpos : 0 < (N : ℝ) := by linarith
  have hNlarge : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ N by linarith)
  obtain ⟨f, r, h0, hlead, hd, hn, hM, hr, hmult⟩ := hfamily N hNlarge
  have hdreal : (1 : ℝ) ≤ f.natDegree := by exact_mod_cast hd
  have hdpos : 0 < (f.natDegree : ℝ) := lt_of_lt_of_le zero_lt_one hdreal
  have hbpos : 0 < Real.pi / f.natDegree := div_pos Real.pi_pos hdpos
  have hb : Real.pi / f.natDegree ≤ 2 * Real.pi := by
    apply (div_le_iff₀ hdpos).mpr
    nlinarith [Real.pi_pos]
  have hprediction : (Real.pi / (f.natDegree : ℝ)) / (2 * Real.pi) * f.natDegree =
      (1 / 2 : ℝ) := by
    field_simp
  have hcnt : (N : ℝ) + 1 ≤ countArgsInInterval f 0 (Real.pi / f.natDegree) := by
    exact_mod_cast hmult.trans (positive_root_count_le f r _ hr hbpos.le)
  have hlogM : Real.log (MParam f) ≤ Real.log 3 :=
    Real.log_le_log (MParam_pos f h0 hlead) hM
  have hnreal : (numNonZeroCoeffs f : ℝ) ≤ (N : ℝ) + 2 := by exact_mod_cast hn
  have hrad : (numNonZeroCoeffs f : ℝ) * Real.log (MParam f) ≤
      ((N : ℝ) + 2) * Real.log 3 := by
    exact (mul_le_mul_of_nonneg_left hlogM (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hnreal hlog)
  have hbound' := hbound f ⟨h0, hlead⟩ 0 (Real.pi / f.natDegree)
    le_rfl hbpos.le hb
  dsimp only at hbound'
  rw [sub_zero, hprediction] at hbound'
  have hupper : |(countArgsInInterval f 0 (Real.pi / f.natDegree) : ℝ) - 1 / 2| ≤
      C * Real.sqrt (((N : ℝ) + 2) * Real.log 3) :=
    hbound'.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad) hC.le)
  have hsquare : (C * Real.sqrt (((N : ℝ) + 2) * Real.log 3)) ^ 2 =
      C ^ 2 * (((N : ℝ) + 2) * Real.log 3) := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (by linarith) hlog)]
  have hproduct : C ^ 2 * (((N : ℝ) + 2) * Real.log 3) < (N : ℝ) ^ 2 := by
    nlinarith [mul_pos (show 0 < (N : ℝ) + 2 by linarith)
      (show 0 < (N : ℝ) - 2 * (C ^ 2 * Real.log 3 + 1) by linarith)]
  have hsmall : C * Real.sqrt (((N : ℝ) + 2) * Real.log 3) < N := by
    nlinarith [Real.sqrt_nonneg (((N : ℝ) + 2) * Real.log 3)]
  have hlower := le_abs_self
    ((countArgsInInterval f 0 (Real.pi / f.natDegree) : ℝ) - 1 / 2)
  linarith

/--
**Negation of Erdős Problem 990 (closed-interval form).** There is no constant $C > 0$ with the
following property: for every complex polynomial $f = a_0 + a_1 x + \dots + a_d x^d$ of degree $d$
with $a_0 \ne 0$ and $a_d \ne 0$, and all real $\alpha, \beta$ with
$0 \le \alpha \le \beta \le 2\pi$, the number of nonzero roots of $f$, counted with multiplicity,
whose argument in $[0, 2\pi)$ lies in $[\alpha, \beta]$ differs from
$(\beta - \alpha)/(2\pi)\cdot\deg f$ by at most $C\sqrt{n \log M}$, where $n$ is the number of
nonzero coefficients of $f$ and $M = (|a_0| + \dots + |a_d|)/(|a_0||a_d|)^{1/2}$.

The source states Theorem 5.1 for half-open intervals $[\alpha, \beta)$. The library's proof follows
the argument of the source's Theorem 5.1 with a different explicit polynomial.

Source: Alexeev, Putterman, Sawhney, Sellke, Valiant, Short proofs in combinatorics, probability and
number theory II, Theorem 5.1, https://arxiv.org/abs/2604.06609v1; Erdős Problems #990,
https://www.erdosproblems.com/990. The source is a preprint; no published version is listed.
-/
public theorem conjecture_refuted : ¬ conjecture := by
  exact refuted_of_sparse_positive_roots sparse_positive_root_family

end MathlibExt.Combinatorics.ErdosProblem990Wanted
