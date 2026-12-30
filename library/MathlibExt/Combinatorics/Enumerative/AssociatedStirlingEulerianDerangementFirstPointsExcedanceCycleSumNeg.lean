/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Multinomial
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianFirstPointsExcedanceCycleSumNegSucc
import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianRAssociatedPermEGFFirstPointsQIterateDerivative
import MathlibExt.Combinatorics.Enumerative.FixedPointExclusion
import Mathlib.RingTheory.PowerSeries.Log

/-!
# Signed excedance sums for derangements with separated points

At cycle weight $-s$, the marked-cycle series factors into $s$ copies of the one-mark
series at weight $-1$, with a scalar factor $s^s$. Fixed-point exclusion evaluates the
one-mark coefficients; the exponential product rule then supplies the multinomial weights.
-/

namespace MetaMathlibExt

open Finset

section

open PowerSeries

private abbrev markedDerangements (s n : ℕ) (σ : Equiv.Perm (Fin n)) :=
  IsRAssociatedCyclePerm 1 n σ ∧ FirstPointsInDistinctCycles s n σ

private noncomputable def markedSeries {R : Type*} [instR : CommRing R] [instQ : Algebra ℚ R]
    (x : R) (s : ℕ) : PowerSeries R :=
  (derivative (R := R))^[s] (permExcedanceCycleEGF (markedDerangements s) x (-(s : R)))

-- Substituting into the rescaled exponential gives exp(sF) = exp(F)^s.
private theorem exp_multiple {R : Type*} [instR : CommRing R] [instQ : Algebra ℚ R]
    (F : PowerSeries R) (hF : constantCoeff F = 0) (s : ℕ) :
    subst (C (s : R) * F) (exp R) = (subst F (exp R)) ^ s := by
  have hs := HasSubst.of_constantCoeff_zero' hF
  have hm : HasSubst (C (s : R) * (X : PowerSeries R)) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  have h := congrArg (subst F) (exp_pow_eq_rescale_exp (A := R) s)
  rw [rescale_eq_subst, smul_eq_C_mul, subst_comp_subst_apply hm hs] at h
  simpa only [subst_pow hs, subst_mul hs, subst_C, subst_X hs, ← C_apply] using h.symm

private theorem exp_log_of_one {R : Type*} [instR : CommRing R] [instQ : Algebra ℚ R]
    (D : PowerSeries R) (hD : constantCoeff D = 1) : subst (logOf D) (exp R) = D := by
  have hs : HasSubst (D - 1) := HasSubst.of_constantCoeff_zero' (by simp [hD])
  rw [logOf_eq, ← subst_comp_subst_apply HasSubst.log hs, subst_exp_log,
    ← coe_substAlgHom hs, map_add, map_one, substAlgHom_X hs]
  ring

-- In the marked-cycle formula the Eulerian tail is independent of the number of marks.
private theorem markedSeries_power {R : Type*} [instR : CommRing R] [instQ : Algebra ℚ R]
    (x : R) (s : ℕ) : markedSeries x s = (C (s : R) * markedSeries x 1) ^ s := by
  let D := permExcedanceCycleEGF (IsRAssociatedCyclePerm 1) x 1
  have hD : constantCoeff D = 1 := by
    have hp : IsRAssociatedCyclePerm 1 0 (1 : Equiv.Perm (Fin 0)) := by
      simp [IsRAssociatedCyclePerm]
    dsimp only [D]
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_permExcedanceCycleEGF]
    simp [Finset.filter_singleton, hp, excedanceCount]
  let L := logOf D
  have hL := constantCoeff_logOf hD
  have formula (k : ℕ) := rAssociatedPermEGF_firstPoints_q_iterate_derivative x (-(k : R))
    1 k le_rfl L hL (exp_log_of_one D hD)
  have scaled : subst (C (-(s : R)) * L) (exp R) = (subst (-L) (exp R)) ^ s := by
    simpa only [map_neg, neg_mul, mul_neg] using exp_multiple (-L) (by simp [L, hL]) s
  unfold markedSeries
  rw [formula s, formula 1, scaled]
  simp only [Nat.cast_one, pow_one, neg_one_mul, map_neg, map_one, mul_pow, map_mul, map_pow]
  ring

private noncomputable def signedSum {R : Type*} [instR : Ring R] (x : R) (n s : ℕ) : R :=
  ∑ σ ∈ univ.filter (markedDerangements s (n + s)),
    x ^ excedanceCount (n + s) σ * (-(s : R)) ^ cycleQuotientCount σ

-- Exponential coefficients absorb the factorials of all the differentiated labels.
private noncomputable def egCoeff {R : Type*} [instR : CommSemiring R] (n : ℕ)
    (F : PowerSeries R) : R := (n.factorial : R) * coeff n F

private theorem egCoeff_marked {R : Type*} [instR : CommRing R] [instQ : Algebra ℚ R]
    (x : R) (n s : ℕ) : egCoeff n (markedSeries x s) = signedSum x n s := by
  rw [egCoeff, markedSeries, coeff_iterate_derivative, coeff_permExcedanceCycleEGF,
    ← mul_assoc, ← Nat.cast_mul, Nat.factorial_mul_ascFactorial, ← nsmul_eq_mul,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by positivity)]
  rfl

private theorem egCoeff_C_mul {R : Type*} [instR : CommSemiring R] (n : ℕ)
    (a : R) (F : PowerSeries R) : egCoeff n (C a * F) = a * egCoeff n F := by
  rw [egCoeff, coeff_C_mul, mul_left_comm, egCoeff]

-- In the product rule for exponential coefficients, the quotient of factorials
-- is exactly the multinomial coefficient, including for the empty product.
private theorem egCoeff_power {R : Type*} [instR : CommSemiring R] (F : PowerSeries R)
    (n s : ℕ) : egCoeff n (F ^ s) = ∑ i ∈ Finset.Nat.antidiagonalTuple s n,
      (Nat.multinomial univ i : R) * ∏ j, egCoeff (i j) F := by
  have ht : (finsuppAntidiag (univ : Finset (Fin s)) n).map
      Finsupp.equivFunOnFinite.toEmbedding = Finset.Nat.antidiagonalTuple s n := by
    ext i
    simp [mem_map_equiv, Finset.Nat.mem_antidiagonalTuple]
  have hc : coeff n (F ^ s) = ∑ i ∈ Finset.Nat.antidiagonalTuple s n, ∏ j, coeff (i j) F := by
    rw [← ht, sum_map, ← show (∏ _ : Fin s, F) = F ^ s by simp, coeff_prod]
    rfl
  rw [egCoeff, hc, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have hf := Nat.multinomial_spec univ i
  rw [Finset.Nat.mem_antidiagonalTuple.mp hi] at hf
  simp only [egCoeff, prod_mul_distrib, ← Nat.cast_prod, ← mul_assoc, ← Nat.cast_mul,
    Nat.mul_comm (Nat.multinomial univ i), hf]

-- Work over a rational algebra for the EGF factorization, then descend the
-- resulting division-free convolution to integral polynomials.
private theorem convolution {R : Type*} [instR : CommRing R] [instQ : Algebra ℚ R]
    (x : R) (n s : ℕ) : signedSum x n s = (s : R) ^ s *
      ∑ i ∈ Finset.Nat.antidiagonalTuple s n, (Nat.multinomial univ i : R) *
        ∏ j, signedSum x (i j) 1 := by
  rw [← egCoeff_marked, markedSeries_power, mul_pow, ← map_pow, egCoeff_C_mul, egCoeff_power]
  simp only [egCoeff_marked]

end

open Polynomial

private theorem integral_convolution (n s : ℕ) : signedSum (X : ℤ[X]) n s = (s : ℤ[X]) ^ s *
    ∑ i ∈ Finset.Nat.antidiagonalTuple s n, (Nat.multinomial univ i : ℤ[X]) *
      ∏ j, signedSum X (i j) 1 := by
  let f := Polynomial.mapRingHom (Int.castRingHom ℚ)
  have hinj : Function.Injective f := Polynomial.map_injective _ Int.cast_injective
  apply hinj
  have hX : f X = (X : ℚ[X]) := Polynomial.map_X _
  simpa only [signedSum, map_sum, map_prod, map_mul, map_neg, map_pow, map_natCast, hX] using
    (convolution (X : ℚ[X]) n s)

-- With just one marked label separation is automatic. The zero-mark fixed-point
-- exclusion formula, applied on n+1 labels, therefore evaluates the single factor.
private theorem one_mark (n : ℕ) : (X - 1 : ℤ[X]) * signedSum X n 1 = -X * (X ^ n - 1) := by
  have sep (k m : ℕ) (hk : k ≤ 1) (σ : Equiv.Perm (Fin m)) : FirstPointsInDistinctCycles k m σ :=
    fun i j hi hj _ ↦ Fin.ext (by omega)
  have same : univ.filter (markedDerangements 1 (n + 1)) = univ.filter
      (fun σ : Equiv.Perm (Fin (n + 1)) ↦ (∀ i : Fin (n + 1), σ i = i → (i : ℕ) < 0) ∧
        FirstPointsInDistinctCycles 0 (n + 1) σ) := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, markedDerangements, IsRAssociatedCyclePerm,
      sep 1 _ le_rfl, sep 0 _ (by decide), and_true, Nat.not_lt_zero, lt_self_iff_false,
      Multiset.mem_toFinset]
    exact and_iff_left (fun m hm ↦ Equiv.Perm.one_lt_of_mem_cycleType hm)
  have h := fixedPointsPerm_excedance_cycle_sum_neg_succ (n + 1) 0 (Nat.zero_le _)
  rw [signedSum, same]
  rw [show -(X : ℤ[X]) * (X ^ n - 1) = X - X ^ (n + 1) by rw [pow_succ]; ring]
  simpa using h

/-- **Derangements with the first $s$ points in distinct cycles, cycle weight $-s$.** Let
$n, s \ge 0$. For a permutation $\sigma$ let $e(\sigma)$ be its number of excedances (indices
$i$ with $\sigma(i) > i$) and $c(\sigma)$ its number of cycles, fixed points included. Summing
over the derangements $\sigma$ of $n + s$ objects (permutations without fixed points) in which
the first $s$ points lie in pairwise distinct cycles, the identity
$(x - 1)^s \sum_{\sigma} x^{e(\sigma)} (-s)^{c(\sigma)} = (-1)^s (s x)^s
\sum_{i} \binom{n}{i_1, \dots, i_s} \prod_{j=1}^{s} (x^{i_j} - 1)$
holds in $\mathbb{Z}[x]$, where $i = (i_1, \dots, i_s)$ runs over the $s$-tuples of positive
integers with $i_1 + \dots + i_s = n$ and $\binom{n}{i_1, \dots, i_s}$ is the multinomial
coefficient. This is the paper's formula
$\sum_{\sigma} x^{e(\sigma)} (-s)^{c(\sigma)} = (-1)^s (s x/(x-1))^s \sum_{i}
\binom{n}{i_1, \dots, i_s} \prod_{j} (x^{i_j} - 1)$ with the denominator cleared.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 52 (`jis-2025-25.5.7-cor-52`). -/
public theorem derangement_firstPoints_excedance_cycle_sum_neg (n s : ℕ) :
    (X - 1 : ℤ[X]) ^ s *
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + s)) =>
            IsRAssociatedCyclePerm 1 (n + s) σ ∧ FirstPointsInDistinctCycles s (n + s) σ),
          X ^ excedanceCount (n + s) σ * (-(s : ℤ[X])) ^ cycleQuotientCount σ =
      (-1) ^ s * ((s : ℤ[X]) * X) ^ s *
        ∑ i ∈ (Finset.Nat.antidiagonalTuple s n).filter (fun i => ∀ j, 1 ≤ i j),
          (Nat.multinomial Finset.univ i : ℤ[X]) * ∏ j, (X ^ i j - 1) := by
  change (X - 1 : ℤ[X]) ^ s * signedSum X n s = _
  rw [integral_convolution, mul_left_comm, mul_sum]
  have factor (i : Fin s → ℕ) : (X - 1 : ℤ[X]) ^ s * ∏ j, signedSum X (i j) 1 =
      (-X) ^ s * ∏ j, (X ^ i j - 1) := by
    simpa only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] using
      (prod_congr rfl fun j (_ : j ∈ (univ : Finset (Fin s))) ↦ one_mark (i j))
  have scalar : (-1 : ℤ[X]) ^ s * ((s : ℤ[X]) * X) ^ s = (s : ℤ[X]) ^ s * (-X) ^ s := by
    rw [← mul_pow, ← mul_pow]
    ring
  rw [scalar, mul_assoc]
  congr 1
  rw [sum_filter, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_left_comm, factor, mul_left_comm]
  by_cases hi : ∀ j, 1 ≤ i j
  · rw [ite_eq_left hi]
  · obtain ⟨j, hj⟩ := not_forall.mp hi
    have hz : i j = 0 := by omega
    rw [ite_eq_right hi, prod_eq_zero (mem_univ j) (by simp [hz]), mul_zero, mul_zero]

end MetaMathlibExt
