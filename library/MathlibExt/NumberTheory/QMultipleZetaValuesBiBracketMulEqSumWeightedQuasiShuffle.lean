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

public import MathlibExt.NumberTheory.QMultipleZetaValuesQMZVSpaceCircOneEqSpanBracketOkounkovBz
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Bi-brackets form a quasi-shuffle algebra

* `MetaMathlibExt.biBracket_mul_eq_sum_weightedQuasiShuffle`
-/

open PowerSeries

namespace MetaMathlibExt

@[expose] public section

/-- **Weighted quasi-shuffle product.** Let $A$ be an alphabet and let $d$ assign to any two
letters $a, b \in A$ a finite formal $\mathbb{Q}$-linear combination
$d(a, b) = \sum_c d(a, b)_c \, c$ of letters. The weighted quasi-shuffle product $u \ast v$ of
two words over $A$ is the finite formal $\mathbb{Q}$-linear combination of words defined by
recursion on total length: $\mathbf{1} \ast w = w \ast \mathbf{1} = w$ for the empty word
$\mathbf{1}$, and for letters $a, b$ and words $u, v$,
$a u \ast b v = a (u \ast b v) + b (a u \ast v) + \sum_c d(a, b)_c \, c (u \ast v)$, where
prefixing a letter is extended linearly to combinations of words.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
quasi-shuffle products of Section 2 (with `ℚ`-valued letter product, as for bi-brackets). -/
public noncomputable def weightedQuasiShuffle {α : Type*} (d : α → α → (α →₀ ℚ)) :
    List α → List α → (List α →₀ ℚ)
  | [], v => Finsupp.single v 1
  | a :: u, v =>
      v.rec (Finsupp.single (a :: u) 1) fun b v rest =>
        (weightedQuasiShuffle d u (b :: v)).mapDomain (a :: ·) +
          rest.mapDomain (b :: ·) +
          (d a b).sum fun c x => x • (weightedQuasiShuffle d u v).mapDomain (c :: ·)

/-- **Bachmann's coefficients.** For natural numbers $a$, $b$ and $j$,
$$\lambda_{a,b}^j = (-1)^{b-1} \binom{a + b - j - 1}{a - j} \frac{B_{a+b-j}}{(a + b - j)!},$$
where $B_n$ is the $n$-th Bernoulli number with $B_1 = -1/2$ and every subtraction of natural
numbers is truncated at $0$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Definition of the bi-bracket product `⊠` (after Bachmann). -/
public noncomputable def biBracketLambda (a b j : ℕ) : ℚ :=
  (-1) ^ (b - 1) * ((a + b - j - 1).choose (a - j) : ℚ) * bernoulli (a + b - j) /
    (a + b - j).factorial

/-- **Bachmann's product of bi-bracket letters.** Write $z_{k,d}$ for the letter indexed by a pair
$(k, d)$ of natural numbers, and let $\lambda_{a,b}^j$ be Bachmann's coefficients. The product of
the letters $z_{k_1,d_1}$ and $z_{k_2,d_2}$ is the formal $\mathbb{Q}$-linear combination of letters
$$z_{k_1,d_1} \boxtimes z_{k_2,d_2} = \binom{d_1 + d_2}{d_1} \Big( \sum_{j=1}^{k_1}
\lambda_{k_1,k_2}^j z_{j,d_1+d_2} + \sum_{j=1}^{k_2} \lambda_{k_2,k_1}^j z_{j,d_1+d_2} +
z_{k_1+k_2,d_1+d_2} \Big).$$

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Definition of the bi-bracket product `⊠` (after Bachmann). -/
public noncomputable def biBracketDiamond (x y : ℕ × ℕ) : (ℕ × ℕ) →₀ ℚ :=
  ((x.2 + y.2).choose x.2 : ℚ) •
    ((∑ j ∈ Finset.Icc 1 x.1, biBracketLambda x.1 y.1 j • Finsupp.single (j, x.2 + y.2) 1) +
      (∑ j ∈ Finset.Icc 1 y.1, biBracketLambda y.1 x.1 j • Finsupp.single (j, x.2 + y.2) 1) +
      Finsupp.single (x.1 + y.1, x.2 + y.2) 1)

section Helpers

open Finset

/-- The normalized power occurring in an Eulerian coefficient. -/
private def dividedPower (n r : ℕ) : ℚ := (n : ℚ) ^ r / r.factorial

private lemma mul_dividedPower (n r : ℕ) :
    (n : ℚ) * dividedPower n r = ((r : ℚ) + 1) * dividedPower n (r + 1) := by
  unfold dividedPower
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp

/-- The sign is attached to the opposite letter in each Bernoulli correction. -/
private def signedChoose (a t : ℕ) : ℚ := (-1) ^ a * (t.choose a : ℚ)

private lemma signedChoose_succ (a t : ℕ) :
    ((a : ℚ) + 1) * signedChoose (a + 1) t =
      ((a : ℚ) - t) * signedChoose a t := by
  by_cases h : a ≤ t
  · have hc := congrArg (fun x : ℕ => (x : ℚ)) (Nat.choose_succ_right_eq t a)
    push_cast [Nat.cast_sub h] at hc
    unfold signedChoose
    rw [pow_succ]
    linear_combination -((-1 : ℚ) ^ a) * hc
  · simp [signedChoose, Nat.choose_eq_zero_of_lt (by omega : t < a),
      Nat.choose_eq_zero_of_lt (by omega : t < a + 1)]

/-- Adding the two signed binomial kernels gives the recurrence for the Bernoulli terms. -/
private lemma signedChoose_recurrence (a b t : ℕ) :
    ((a : ℚ) + 1) * (signedChoose b t + signedChoose (a + 1) t) +
      ((b : ℚ) + 1) * (signedChoose (b + 1) t + signedChoose a t) =
      ((a : ℚ) + b + 1 - t) * (signedChoose b t + signedChoose a t) := by
  rw [mul_add, mul_add, signedChoose_succ, signedChoose_succ]
  ring

/-- The Bernoulli expression for the convolution of two normalized powers. -/
private noncomputable def bernoulliConvolution (a b n : ℕ) : ℚ :=
  dividedPower n (a + b + 1) +
    ∑ t ∈ range (a + b + 1),
      (signedChoose b t + signedChoose a t) * (bernoulli (t + 1) / (t + 1).factorial) *
        dividedPower n (a + b - t)

private lemma bernoulliConvolution_recurrence (a b n : ℕ) :
    (n : ℚ) * bernoulliConvolution a b n =
      ((a : ℚ) + 1) * bernoulliConvolution (a + 1) b n +
        ((b : ℚ) + 1) * bernoulliConvolution a (b + 1) n := by
  have hab : a + 1 + b = a + b + 1 := by omega
  unfold bernoulliConvolution
  simp only [hab, ← Nat.add_assoc a b 1]
  rw [sum_range_succ (n := a + b + 1), sum_range_succ (n := a + b + 1)]
  simp only [mul_add, mul_sum, Nat.sub_self]
  have hmain : (n : ℚ) * dividedPower n (a + b + 1) =
      ((a : ℚ) + 1) * dividedPower n (a + b + 1 + 1) +
        ((b : ℚ) + 1) * dividedPower n (a + b + 1 + 1) := by
    rw [mul_dividedPower]
    push_cast
    ring
  have hsum :
      (∑ t ∈ range (a + b + 1), (n : ℚ) *
        ((signedChoose b t + signedChoose a t) * (bernoulli (t + 1) / (t + 1).factorial) *
          dividedPower n (a + b - t))) =
      (∑ t ∈ range (a + b + 1), ((a : ℚ) + 1) *
        ((signedChoose b t + signedChoose (a + 1) t) *
          (bernoulli (t + 1) / (t + 1).factorial) * dividedPower n (a + b + 1 - t))) +
      (∑ t ∈ range (a + b + 1), ((b : ℚ) + 1) *
        ((signedChoose (b + 1) t + signedChoose a t) *
          (bernoulli (t + 1) / (t + 1).factorial) * dividedPower n (a + b + 1 - t))) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro t ht
    have ht' : t ≤ a + b := by simpa using ht
    have hcast : ((a + b - t : ℕ) : ℚ) = (a : ℚ) + b - t := by
      rw [Nat.cast_sub ht', Nat.cast_add]
    have hpower := mul_dividedPower n (a + b - t)
    rw [hcast, show a + b - t + 1 = a + b + 1 - t by omega] at hpower
    linear_combination
      ((signedChoose b t + signedChoose a t) * (bernoulli (t + 1) / (t + 1).factorial)) *
        hpower -
      ((bernoulli (t + 1) / (t + 1).factorial) * dividedPower n (a + b + 1 - t)) *
        signedChoose_recurrence a b t
  have hlast := signedChoose_recurrence a b (a + b + 1)
  push_cast at hlast
  linear_combination hmain + hsum -
    ((bernoulli (a + b + 1 + 1) / (a + b + 1 + 1).factorial) * dividedPower n 0) * hlast

private lemma sum_dividedPower_range (a n : ℕ) :
    (∑ i ∈ range n, dividedPower i a) =
      ∑ r ∈ range (a + 1),
        (bernoulli r / r.factorial) * dividedPower n (a + 1 - r) := by
  simp only [dividedPower, ← sum_div, sum_range_pow]
  simp only [sum_div]
  apply sum_congr rfl
  intro r hr
  have hr' : r ≤ a + 1 := (mem_range.mp hr).le
  have hc := congrArg (fun x : ℕ => (x : ℚ))
    (Nat.choose_mul_factorial_mul_factorial hr')
  push_cast at hc
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hc
  field_simp
  linear_combination (bernoulli r * (n : ℚ) ^ (a + 1 - r)) * hc

private lemma bernoulliConvolution_zero (a n : ℕ) (hn : 0 < n) :
    (∑ i ∈ Ioo 0 n, dividedPower i a * dividedPower (n - i) 0) =
      bernoulliConvolution a 0 n := by
  simp only [dividedPower, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
  change (∑ i ∈ Ioo 0 n, dividedPower i a) = _
  cases a with
  | zero =>
    simp [bernoulliConvolution, signedChoose, dividedPower, bernoulli_one,
      Nat.card_Ioo, Nat.cast_sub (by omega : 1 ≤ n)]
    ring
  | succ a =>
    rw [← Ico_add_one_left_eq_Ioo, zero_add]
    have hsum : (∑ i ∈ Ico 1 n, dividedPower i (a + 1)) =
        ∑ i ∈ range n, dividedPower i (a + 1) := by
      apply sum_subset (fun i hi => mem_range.mpr (mem_Ico.mp hi).2)
      intro i hi hi'
      have h : i = 0 := by
        simp only [mem_Ico, mem_range] at hi hi'
        omega
      simp [h, dividedPower]
    rw [hsum, sum_dividedPower_range, sum_range_succ']
    simp only [bernoulliConvolution, Nat.add_zero, bernoulli_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, one_mul, Nat.sub_zero]
    conv_rhs => rw [sum_range_succ]
    have hlast : (signedChoose 0 (a + 1) + signedChoose (a + 1) (a + 1)) *
        (bernoulli (a + 1 + 1) / (a + 1 + 1).factorial) *
          dividedPower n (a + 1 - (a + 1)) = 0 := by
      rcases Nat.even_or_odd (a + 1) with he | ho
      · rw [bernoulli_eq_zero_of_odd he.add_one (by omega)]
        simp
      · simp [signedChoose, ho.neg_one_pow]
    rw [hlast, add_zero, add_comm (a := dividedPower n (a + 1 + 1))]
    congr 1
    apply sum_congr rfl
    intro t ht
    have htt : t < a + 1 := mem_range.mp ht
    rw [show a + 1 + 1 - (t + 1) = a + 1 - t by omega]
    simp [signedChoose, Nat.choose_eq_zero_of_lt htt]

private lemma dividedPower_convolution_recurrence (a b n : ℕ) :
    (n : ℚ) * (∑ i ∈ Ioo 0 n, dividedPower i a * dividedPower (n - i) b) =
      ((a : ℚ) + 1) * (∑ i ∈ Ioo 0 n, dividedPower i (a + 1) * dividedPower (n - i) b) +
        ((b : ℚ) + 1) * (∑ i ∈ Ioo 0 n, dividedPower i a * dividedPower (n - i) (b + 1)) := by
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have h := mem_Ioo.mp hi
  have hcast : ((n - i : ℕ) : ℚ) = (n : ℚ) - i := Nat.cast_sub h.2.le
  linear_combination
    (dividedPower (n - i) b) * mul_dividedPower i a +
    (dividedPower i a) * mul_dividedPower (n - i) b -
    (dividedPower i a * dividedPower (n - i) b) * hcast

private lemma dividedPower_convolution (a b n : ℕ) (hn : 0 < n) :
    (∑ i ∈ Ioo 0 n, dividedPower i a * dividedPower (n - i) b) =
      bernoulliConvolution a b n := by
  induction b generalizing a with
  | zero => exact bernoulliConvolution_zero a n hn
  | succ b ih =>
    have h := dividedPower_convolution_recurrence a b n
    rw [ih a, ih (a + 1), bernoulliConvolution_recurrence] at h
    exact (mul_left_cancel₀ (by positivity : (b : ℚ) + 1 ≠ 0)
      (add_left_cancel h)).symm

-- Reverse the correction index so it records the first component of the resulting letter.
private lemma lambda_sum (a b n : ℕ) :
    (∑ t ∈ range (a + b + 1),
      signedChoose b t * (bernoulli (t + 1) / (t + 1).factorial) *
        dividedPower n (a + b - t)) =
      ∑ j ∈ Icc 1 (a + 1), biBracketLambda (a + 1) (b + 1) j * dividedPower n (j - 1) := by
  calc
    _ = ∑ t ∈ Ico b (a + b + 1),
        signedChoose b t * (bernoulli (t + 1) / (t + 1).factorial) *
          dividedPower n (a + b - t) := by
      symm
      refine sum_subset (fun t ht => mem_range.mpr (mem_Ico.mp ht).2) ?_
      intro t ht ht'
      have hlt : t < b := by
        simp only [mem_range, mem_Ico] at ht ht'
        omega
      simp [signedChoose, Nat.choose_eq_zero_of_lt hlt]
    _ = _ := by
      refine sum_bij (fun t _ => a + b + 1 - t) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [mem_Ico, mem_Icc] at ht ⊢
        omega
      · intro t ht u hu h
        simp only [mem_Ico] at ht hu
        omega
      · intro j hj
        simp only [mem_Icc] at hj
        refine ⟨a + b + 1 - j, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro t ht
        have ht' := mem_Ico.mp ht
        let j := a + b + 1 - t
        change _ = biBracketLambda (a + 1) (b + 1) j * dividedPower n (j - 1)
        have h₁ : a + 1 + (b + 1) - j = t + 1 := by dsimp [j]; omega
        have h₂ : a + 1 - j = t - b := by dsimp [j]; omega
        have h₃ : j - 1 = a + b - t := by dsimp [j]; omega
        rw [biBracketLambda, h₁, h₂, h₃, Nat.add_sub_cancel, Nat.add_sub_cancel,
          Nat.choose_symm ht'.1, signedChoose]
        ring

private lemma bernoulliConvolution_eq (a b n : ℕ) :
    bernoulliConvolution a b n =
      dividedPower n (a + b + 1) +
        (∑ j ∈ Icc 1 (a + 1), biBracketLambda (a + 1) (b + 1) j * dividedPower n (j - 1)) +
        ∑ j ∈ Icc 1 (b + 1), biBracketLambda (b + 1) (a + 1) j * dividedPower n (j - 1) := by
  unfold bernoulliConvolution
  simp only [add_mul, sum_add_distrib]
  rw [lambda_sum, add_comm a b, lambda_sum, add_comm b a, ← add_assoc]

private lemma eulerian_one_coeff (k n : ℕ) :
    coeff n (eulerianQSeries k 1) = if 0 < n then dividedPower n (k - 1) else 0 := by
  simp [eulerianQSeries, dividedPower]

private lemma eulerian_product_one (a b : ℕ) :
    eulerianQSeries (a + 1) 1 * eulerianQSeries (b + 1) 1 =
      eulerianQSeries (a + 1 + (b + 1)) 1 +
        (∑ j ∈ Icc 1 (a + 1), biBracketLambda (a + 1) (b + 1) j • eulerianQSeries j 1) +
        ∑ j ∈ Icc 1 (b + 1), biBracketLambda (b + 1) (a + 1) j • eulerianQSeries j 1 := by
  ext n : 1
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (eulerianQSeries (a + 1) 1) * coeff j (eulerianQSeries (b + 1) 1))]
  simp only [map_add, map_sum, coeff_smul, eulerian_one_coeff, Nat.add_sub_cancel, smul_eq_mul]
  cases n with
  | zero => simp
  | succ n =>
    have hsum :
        (∑ i ∈ range (n + 1 + 1),
          (if 0 < i then dividedPower i a else 0) *
            (if 0 < n + 1 - i then dividedPower (n + 1 - i) b else 0)) =
        ∑ i ∈ Ioo 0 (n + 1), dividedPower i a * dividedPower (n + 1 - i) b := by
      calc
        _ = ∑ i ∈ Ioo 0 (n + 1), _ := by
          symm
          refine sum_subset (fun i hi => mem_range.mpr (by have := (mem_Ioo.mp hi).2; omega)) ?_
          intro i hi hi'
          simp only [mem_Ioo, mem_range] at hi hi'
          by_cases h : i = 0
          · simp [h]
          · rw [ite_eq_right (by omega : ¬ 0 < n + 1 - i), mul_zero]
        _ = _ := sum_congr rfl fun i hi => by
          have h := mem_Ioo.mp hi
          simp [h.1, show 0 < n + 1 - i by omega]
    rw [hsum, dividedPower_convolution _ _ _ (Nat.succ_pos n), bernoulliConvolution_eq]
    simp only [Nat.succ_pos, ite_true]
    rw [show a + 1 + (b + 1) - 1 = a + b + 1 by omega]

private lemma subst_eulerian (k m : ℕ) (hm : 0 < m) :
    substAlgHom (HasSubst.X_pow (R := ℚ) hm.ne') (eulerianQSeries k 1) =
      eulerianQSeries k m := by
  ext n : 1
  rw [coe_substAlgHom, coeff_subst_X_pow hm.ne', eulerian_one_coeff]
  by_cases h : m ∣ n
  · have hpos : 0 < n / m ↔ 0 < n := by
      rw [Nat.div_pos_iff]
      exact ⟨fun h => lt_of_lt_of_le hm h.2, fun hn => ⟨hm, Nat.le_of_dvd hn h⟩⟩
    simp [h, hpos, eulerianQSeries, dividedPower]
  · simp [h, eulerianQSeries]

private lemma eulerian_product (a b m : ℕ) (hm : 0 < m) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    eulerianQSeries a m * eulerianQSeries b m =
      eulerianQSeries (a + b) m +
        (∑ j ∈ Icc 1 a, biBracketLambda a b j • eulerianQSeries j m) +
        ∑ j ∈ Icc 1 b, biBracketLambda b a j • eulerianQSeries j m := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  let f : ℚ⟦X⟧ →ₐ[ℚ] ℚ⟦X⟧ := substAlgHom (HasSubst.X_pow (R := ℚ) hm.ne')
  have h := congrArg f (eulerian_product_one a b)
  simpa only [f, map_add, map_mul, map_sum, AlgHom.map_smul_of_tower, subst_eulerian _ _ hm]
    using h

/-- The weight of a single letter at a given summation index. -/
private noncomputable def letterValue (a : ℕ × ℕ) (m : ℕ) : ℚ⟦X⟧ :=
  dividedPower m a.2 • eulerianQSeries a.1 m

private lemma dividedPower_mul (m d e : ℕ) :
    dividedPower m d * dividedPower m e = ((d + e).choose d : ℚ) * dividedPower m (d + e) := by
  have h := congrArg (fun x : ℕ => (x : ℚ))
    (Nat.choose_mul_factorial_mul_factorial (by omega : d ≤ d + e))
  rw [Nat.add_sub_cancel_left] at h
  push_cast at h
  unfold dividedPower
  rw [pow_add]
  field_simp
  linear_combination -((m : ℚ) ^ d * (m : ℚ) ^ e) * h

private lemma letterValue_mul (a b : ℕ × ℕ) (m : ℕ) (hm : 0 < m)
    (ha : 1 ≤ a.1) (hb : 1 ≤ b.1) :
    letterValue a m * letterValue b m =
      Finsupp.linearCombination ℚ (letterValue · m) (biBracketDiamond a b) := by
  simp only [letterValue, smul_mul_smul_comm, dividedPower_mul, mul_smul,
    eulerian_product _ _ _ hm ha hb, biBracketDiamond, map_smul, map_add, map_sum,
    Finsupp.linearCombination_single, one_smul]
  congr 1
  simp only [smul_add, Finset.smul_sum]
  simp only [smul_comm (dividedPower m (a.2 + b.2)), add_comm, add_assoc]

private lemma partial_cons (a : ℕ × ℕ) (u : List (ℕ × ℕ)) (M : ℕ) :
    biBracketPartial (a :: u) M =
      ∑ m ∈ Ioo 0 M, letterValue a m * biBracketPartial u m := by
  rcases a with ⟨k, d⟩
  simp only [biBracketPartial, letterValue, dividedPower, smul_mul_assoc]

private lemma partial_succ (a : ℕ × ℕ) (u : List (ℕ × ℕ)) {m : ℕ} (hm : 0 < m) :
    biBracketPartial (a :: u) (m + 1) =
      biBracketPartial (a :: u) m + letterValue a m * biBracketPartial u m := by
  rw [partial_cons, partial_cons]
  simp only [← Ico_add_one_left_eq_Ioo, zero_add]
  exact sum_Ico_succ_top hm _

private lemma shuffle_cons {α : Type*} (d : α → α → α →₀ ℚ) (a b : α) (u v : List α) :
    weightedQuasiShuffle d (a :: u) (b :: v) =
      (weightedQuasiShuffle d u (b :: v)).mapDomain (a :: ·) +
        (weightedQuasiShuffle d (a :: u) v).mapDomain (b :: ·) +
        (d a b).sum fun c x => x • (weightedQuasiShuffle d u v).mapDomain (c :: ·) := by
  conv_lhs => rw [weightedQuasiShuffle]
  congr 2

local notation "S" => weightedQuasiShuffle biBracketDiamond
local notation "E" => (fun m => Finsupp.linearCombination ℚ (biBracketPartial · m))

private lemma eval_prefix_succ (a : ℕ × ℕ) (s : List (ℕ × ℕ) →₀ ℚ) {m : ℕ} (hm : 0 < m) :
    E (m + 1) (s.mapDomain (a :: ·)) =
      E m (s.mapDomain (a :: ·)) + letterValue a m * E m s := by
  simp only [Finsupp.linearCombination_mapDomain]
  simp only [Finsupp.linearCombination_apply, Function.comp_apply, partial_succ _ _ hm, Finsupp.sum,
    smul_add, sum_add_distrib, mul_sum, mul_smul_comm]

private lemma eval_merge_succ (d : (ℕ × ℕ) →₀ ℚ) (s : List (ℕ × ℕ) →₀ ℚ)
    {m : ℕ} (hm : 0 < m) :
    E (m + 1) (d.sum fun c x => x • s.mapDomain (c :: ·)) =
      E m (d.sum fun c x => x • s.mapDomain (c :: ·)) +
        Finsupp.linearCombination ℚ (letterValue · m) d * E m s := by
  simp only [Finsupp.sum, map_sum, map_smul, eval_prefix_succ _ _ hm, smul_add,
    sum_add_distrib, Finsupp.linearCombination_apply, sum_mul, smul_mul_assoc]

private lemma eval_prefix_one (a : ℕ × ℕ) (s : List (ℕ × ℕ) →₀ ℚ) :
    E 1 (s.mapDomain (a :: ·)) = 0 := by
  have h : Ioo 0 1 = ∅ := by decide
  rw [Finsupp.linearCombination_mapDomain]
  simp [Finsupp.linearCombination_apply, Function.comp_apply, partial_cons, h]

private lemma partial_product (M : ℕ) (u v : List (ℕ × ℕ))
    (hu : ∀ p ∈ u, 1 ≤ p.1) (hv : ∀ p ∈ v, 1 ≤ p.1) :
    biBracketPartial u (M + 1) * biBracketPartial v (M + 1) = E (M + 1) (S u v) := by
  induction M generalizing u v with
  | zero =>
    rcases u with _ | ⟨a, u⟩
    · simp [weightedQuasiShuffle, biBracketPartial]
    rcases v with _ | ⟨b, v⟩
    · simp [weightedQuasiShuffle, biBracketPartial]
    have h : Ioo 0 1 = ∅ := by decide
    simp only [partial_cons, h, sum_empty, zero_mul, shuffle_cons, Finsupp.sum,
      map_add, map_sum, map_smul, eval_prefix_one, smul_zero, sum_const_zero, add_zero]
  | succ M ih =>
    rcases u with _ | ⟨a, u⟩
    · simp [weightedQuasiShuffle, biBracketPartial]
    rcases v with _ | ⟨b, v⟩
    · simp [weightedQuasiShuffle, biBracketPartial]
    have hm := Nat.succ_pos M
    have hu' := fun p hp => hu p (List.mem_cons_of_mem a hp)
    have hv' := fun p hp => hv p (List.mem_cons_of_mem b hp)
    rw [partial_succ a u hm, partial_succ b v hm]
    calc
      _ = biBracketPartial (a :: u) (M + 1) * biBracketPartial (b :: v) (M + 1) +
          letterValue a (M + 1) * (biBracketPartial u (M + 1) * biBracketPartial (b :: v) (M + 1)) +
          letterValue b (M + 1) * (biBracketPartial (a :: u) (M + 1) * biBracketPartial v (M + 1)) +
          (letterValue a (M + 1) * letterValue b (M + 1)) *
            (biBracketPartial u (M + 1) * biBracketPartial v (M + 1)) := by ring
      _ = _ := by
        rw [ih _ _ hu hv, ih _ _ hu' hv, ih _ _ hu hv', ih _ _ hu' hv',
          letterValue_mul _ _ _ hm (hu _ List.mem_cons_self) (hv _ List.mem_cons_self)]
        simp only [shuffle_cons, map_add, eval_prefix_succ _ _ hm, eval_merge_succ _ _ hm]
        ring

private lemma coeff_letterValue_mul_zero (a : ℕ × ℕ) (f : ℚ⟦X⟧) {n m : ℕ} (h : n < m) :
    coeff n (letterValue a m * f) = 0 := by
  rw [letterValue, smul_mul_assoc, coeff_smul, coeff_mul]
  rw [sum_eq_zero, smul_zero]
  intro ij hij
  have hi := Finset.mem_antidiagonal.mp hij
  have hz : coeff ij.1 (eulerianQSeries a.1 m) = 0 := by
    rw [eulerianQSeries, coeff_mk, ite_eq_right]
    exact fun ⟨hp, hd⟩ => (not_le_of_gt (by omega : ij.1 < m)) (Nat.le_of_dvd hp hd)
  rw [hz, zero_mul]

private lemma coeff_biBracket_partial (w : List (ℕ × ℕ)) {n M : ℕ} (h : n < M) :
    coeff n (biBracket w) = coeff n (biBracketPartial w M) := by
  rw [biBracket, coeff_mk]
  induction M, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rcases w with _ | ⟨a, u⟩
    · exact ih
    · rw [partial_succ a u (m := m) (by omega), map_add,
        coeff_letterValue_mul_zero _ _ (by omega : n < m), add_zero, ih]

private lemma biBracket_product (u v : List (ℕ × ℕ))
    (hu : ∀ p ∈ u, 1 ≤ p.1) (hv : ∀ p ∈ v, 1 ≤ p.1) :
    biBracket u * biBracket v = (S u v).sum fun w c => c • biBracket w := by
  ext n : 1
  have hprod : coeff n (biBracket u * biBracket v) =
      coeff n (biBracketPartial u (n + 1) * biBracketPartial v (n + 1)) := by
    simp only [coeff_mul]
    apply sum_congr rfl
    intro ij hij
    have h := Finset.mem_antidiagonal.mp hij
    rw [coeff_biBracket_partial u (by omega : ij.1 < n + 1),
      coeff_biBracket_partial v (by omega : ij.2 < n + 1)]
  rw [hprod, partial_product n u v hu hv]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, coeff_smul]
  exact sum_congr rfl fun w _ => congrArg (_ • ·)
    (coeff_biBracket_partial w (Nat.lt_succ_self n)).symm

end Helpers

/-- **Bi-brackets form a quasi-shuffle algebra.** Let $u$ and $v$ be words in the letters $z_{k,d}$,
indexed by pairs $(k, d)$ of natural numbers, with $k \ge 1$ in every letter. Write
$\sum_w c_w w$ for the quasi-shuffle product of $u$ and $v$ induced by Bachmann's letter product
$\boxtimes$, a formal $\mathbb{Q}$-linear combination of words, and $g(w)$ for the bi-bracket of a
word $w$. Then $g(u) g(v) = \sum_w c_w g(w)$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Theorem 10 (i) (`integers-2024-A6-thm-10`). -/
public theorem biBracket_mul_eq_sum_weightedQuasiShuffle (u v : List (ℕ × ℕ))
    (hu : ∀ p ∈ u, 1 ≤ p.1) (hv : ∀ p ∈ v, 1 ≤ p.1) :
    biBracket u * biBracket v =
      (weightedQuasiShuffle biBracketDiamond u v).sum fun w c => c • biBracket w
    := by
  exact biBracket_product u v hu hv

end

end MetaMathlibExt
