/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SquareSplittingConvolution.DivisorProperties
public import MathlibExt.NumberTheory.SquareSplittingConvolution.MoebiusInversion
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import MathlibExt.NumberTheory.SquareSplittingConvolutionSquareSplitDivisorCountLSeries
public import MathlibExt.NumberTheory.SquareSplittingConvolutionSquareSplitMoebiusFormula
public import MathlibExt.NumberTheory.SquareSplittingConvolutionSquareSplitConvCommRingAxioms
public import MathlibExt.NumberTheory.SquareSplittingConvolutionSquareSplitTotientFormula
public import MathlibExt.NumberTheory.SquareSplittingConvolutionSquareSplitConvInverseOfIsMultiplicative
public import MathlibExt.NumberTheory.SquareSplittingConvolutionSquareSplitMoebiusSupportDensity
public import MathlibExt.NumberTheory.SquareSplittingConvolutionSquareSplitTotientSumAsymptotic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Average order of the square-splitting divisor function

`MetaMathlibExt.squareSplitDivisorCount_sum_asymptotic` gives the asymptotic formula
$\sum_{n \le x} \tau^\star(n) = A_\tau x \log x + A_\tau (2\gamma - 1 - B_\tau - c) x
+ O(x^{1/2} (\log x)^3)$ from Champak Talukdar and Helen K. Saikia,
*A Square-Splitting A-Convolution of Narkiewicz Type*, INTEGERS 26 (2026), Article A56,
Theorem 10.
-/

namespace MetaMathlibExt

@[expose] public section

open Filter Topology Asymptotics

section Helpers

/-! ### The kernel `g` with `τ⋆ = g * d` -/

/-- Local values `g(p^k) = (-1)^(k+1) (k - 1)` of the kernel. -/
private noncomputable def gLoc (k : ℕ) : ℝ := (-1) ^ (k + 1) * ((k : ℝ) - 1)

/-- The multiplicative kernel `g` with `g(p^k) = (-1)^(k+1) (k - 1)`. -/
private noncomputable def gFun : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else n.factorization.prod fun _ k => gLoc k, by simp⟩

private lemma gFun_apply {n : ℕ} (hn : n ≠ 0) :
    gFun n = n.factorization.prod fun _ k => gLoc k := by
  change (if n = 0 then (0 : ℝ) else _) = _
  simp [hn]

private lemma gFun_isMultiplicative : gFun.IsMultiplicative := by
  refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr ⟨?_, ?_⟩
  · rw [gFun_apply one_ne_zero]
    simp
  · intro m n hm hn h
    rw [gFun_apply (mul_ne_zero hm hn), gFun_apply hm, gFun_apply hn,
      Nat.factorization_mul_of_coprime h]
    exact Finsupp.prod_add_index_of_disjoint h.disjoint_primeFactors _

private lemma gFun_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : gFun (p ^ k) = gLoc k := by
  rw [gFun_apply (pow_ne_zero k hp.ne_zero), hp.factorization_pow]
  exact Finsupp.prod_single_index (by norm_num [gLoc])

/-- The square-splitting divisor count as a real arithmetic function. -/
private noncomputable def tauR : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else ((squareSplitDivisors n).card : ℝ), by simp⟩

private lemma tauR_apply {n : ℕ} (hn : n ≠ 0) : tauR n = (squareSplitDivisors n).card := by
  change (if n = 0 then (0 : ℝ) else _) = _
  simp [hn]

private lemma card_squareSplitDivisors_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : m.Coprime n) :
    (squareSplitDivisors (m * n)).card =
      (squareSplitDivisors m).card * (squareSplitDivisors n).card := by
  have hsub : squareSplitDivisors m ×ˢ squareSplitDivisors n ⊆ m.divisors ×ˢ n.divisors :=
    Finset.product_subset_product
      (fun d hd => Nat.mem_divisors.mpr ⟨(squareSplitDivisors_properties.1 m hm).2.2 d hd, hm⟩)
      (fun d hd => Nat.mem_divisors.mpr ⟨(squareSplitDivisors_properties.1 n hn).2.2 d hd, hn⟩)
  rw [squareSplitDivisors_properties.2.1 m n h,
    Finset.card_image_of_injOn ((Nat.Coprime.mul_injOn_divisors h).mono hsub), Finset.card_product]

private lemma tauR_isMultiplicative : tauR.IsMultiplicative := by
  refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr ⟨?_, ?_⟩
  · rw [tauR_apply one_ne_zero, squareSplitDivisors_one]
    simp
  · intro m n hm hn h
    rw [tauR_apply (mul_ne_zero hm hn), tauR_apply hm, tauR_apply hn,
      card_squareSplitDivisors_mul hm hn h]
    push_cast
    ring

private lemma tauR_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    tauR (p ^ k) = (((k % 2 + 1) * (k / 2 + 1) : ℕ) : ℝ) := by
  have hU : squareSplitU (p ^ k) = p ^ (k % 2) := by
    change (p ^ k).factorization.prod (fun p e => p ^ (e % 2)) = _
    rw [Nat.Prime.factorization_pow hp]
    exact Finsupp.prod_single_index (by simp)
  have hV : squareSplitV (p ^ k) = p ^ (k / 2) := by
    change (p ^ k).factorization.prod (fun p e => p ^ (e / 2)) = _
    rw [Nat.Prime.factorization_pow hp]
    exact Finsupp.prod_single_index (by simp)
  have hcard : ∀ j : ℕ, (p ^ j).divisors.card = j + 1 := by
    intro j
    rw [Nat.divisors_prime_pow hp]
    simp
  have hmain :=
    (squareSplitDivisors_properties.2.2 (p ^ k) (pow_ne_zero k hp.ne_zero)).1
  rw [hU, hV] at hmain
  simp only [hcard] at hmain
  rw [tauR_apply (pow_ne_zero k hp.ne_zero), hmain]

/-- The divisor-count function as a real arithmetic function. -/
private noncomputable def dR : ArithmeticFunction ℝ :=
  ((ArithmeticFunction.sigma 0 : ArithmeticFunction ℕ) : ArithmeticFunction ℝ)

private lemma dR_isMultiplicative : dR.IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_sigma.natCast

private lemma dR_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : dR (p ^ k) = (k : ℝ) + 1 := by
  rw [dR, ArithmeticFunction.natCoe_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp]
  push_cast
  ring

private lemma gLoc_even (j : ℕ) : gLoc (2 * j) = 1 - 2 * j := by
  simp only [gLoc, pow_succ, pow_mul]
  push_cast
  norm_num

private lemma gLoc_odd (j : ℕ) : gLoc (2 * j + 1) = 2 * j := by
  have h : 2 * j + 1 + 1 = 2 * (j + 1) := by ring
  simp only [gLoc, h, pow_mul]
  push_cast
  norm_num

private lemma partial_gLoc (j : ℕ) :
    ∑ i ∈ Finset.range (2 * j + 1), gLoc i = 1 - j ∧
      ∑ i ∈ Finset.range (2 * j + 2), gLoc i = j + 1 := by
  induction j with
  | zero => norm_num [Finset.sum_range_succ, gLoc]
  | succ j ih =>
    have h1 : 2 * (j + 1) + 1 = (2 * j + 2) + 1 := by ring
    have h2 : 2 * (j + 1) + 2 = ((2 * j + 2) + 1) + 1 := by ring
    have e1 : gLoc (2 * j + 2) = 1 - 2 * ((j : ℝ) + 1) := by
      rw [show 2 * j + 2 = 2 * (j + 1) by ring, gLoc_even]
      push_cast
      ring
    have e2 : gLoc (2 * j + 2 + 1) = 2 * ((j : ℝ) + 1) := by
      rw [show 2 * j + 2 + 1 = 2 * (j + 1) + 1 by ring, gLoc_odd]
      push_cast
      ring
    constructor
    · rw [h1, Finset.sum_range_succ _ (2 * j + 2), ih.2, e1]
      push_cast
      ring
    · rw [h2, Finset.sum_range_succ _ (2 * j + 2 + 1), Finset.sum_range_succ _ (2 * j + 2), ih.2,
        e1, e2]
      push_cast
      ring

private lemma conv_step (k : ℕ) :
    ∑ i ∈ Finset.range (k + 2), gLoc i * (((k + 1 : ℕ) : ℝ) - i + 1) =
      ∑ i ∈ Finset.range (k + 1), gLoc i * ((k : ℝ) - i + 1) +
        ∑ i ∈ Finset.range (k + 2), gLoc i := by
  rw [Finset.sum_range_succ _ (k + 1), Finset.sum_range_succ (fun i => gLoc i) (k + 1)]
  have h : ∀ i ∈ Finset.range (k + 1),
      gLoc i * (((k + 1 : ℕ) : ℝ) - i + 1) = gLoc i * ((k : ℝ) - i + 1) + gLoc i := by
    intro i _
    push_cast
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib]
  push_cast
  ring

private lemma conv_closed (j : ℕ) :
    ∑ i ∈ Finset.range (2 * j + 1), gLoc i * (((2 * j : ℕ) : ℝ) - i + 1) = j + 1 ∧
      ∑ i ∈ Finset.range (2 * j + 2), gLoc i * (((2 * j + 1 : ℕ) : ℝ) - i + 1) =
        2 * ((j : ℝ) + 1) := by
  induction j with
  | zero => norm_num [Finset.sum_range_succ, gLoc]
  | succ j ih =>
    have hA : ∑ i ∈ Finset.range (2 * j + 2), gLoc i * (((2 * j + 1 : ℕ) : ℝ) - i + 1) =
        ∑ i ∈ Finset.range (2 * j + 1), gLoc i * (((2 * j : ℕ) : ℝ) - i + 1) +
          ∑ i ∈ Finset.range (2 * j + 2), gLoc i := conv_step (2 * j)
    have hB : ∑ i ∈ Finset.range (2 * j + 1 + 2), gLoc i * (((2 * j + 1 + 1 : ℕ) : ℝ) - i + 1) =
        ∑ i ∈ Finset.range (2 * j + 1 + 1), gLoc i * (((2 * j + 1 : ℕ) : ℝ) - i + 1) +
          ∑ i ∈ Finset.range (2 * j + 1 + 2), gLoc i := conv_step (2 * j + 1)
    have hC : ∑ i ∈ Finset.range (2 * j + 2 + 2), gLoc i * (((2 * j + 2 + 1 : ℕ) : ℝ) - i + 1) =
        ∑ i ∈ Finset.range (2 * j + 2 + 1), gLoc i * (((2 * j + 2 : ℕ) : ℝ) - i + 1) +
          ∑ i ∈ Finset.range (2 * j + 2 + 2), gLoc i := conv_step (2 * j + 2)
    have hT1 := (partial_gLoc j).2
    have hT2 := (partial_gLoc (j + 1)).1
    have hT3 := (partial_gLoc (j + 1)).2
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by ring] at hT2
    rw [show 2 * (j + 1) + 2 = 2 * j + 2 + 2 by ring] at hT3
    have e4 : 2 * j + 1 + 2 = 2 * j + 2 + 1 := by ring
    have e5 : 2 * j + 1 + 1 = 2 * j + 2 := by ring
    rw [e5] at hB
    rw [e4] at hB hT2
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, hC, hB, hA, ih.1, hT1, hT2, hT3]
    push_cast
    constructor <;> ring

private lemma conv_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (gFun * dR) (p ^ k) = ∑ i ∈ Finset.range (k + 1), gLoc i * ((k : ℝ) - i + 1) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => gFun a * dR b),
    Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.pow_div hik hp.pos, gFun_prime_pow hp, dR_prime_pow hp, Nat.cast_sub hik]

private lemma tauR_eq : tauR = gFun * dR := by
  refine (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ tauR_isMultiplicative _
    (gFun_isMultiplicative.mul dR_isMultiplicative)).mpr fun p k hp => ?_
  rw [tauR_prime_pow hp, conv_prime_pow hp]
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · have h1 : 2 * j % 2 = 0 := by omega
    have h2 : 2 * j / 2 = j := by omega
    rw [h1, h2, (conv_closed j).1]
    push_cast
    ring
  · have h1 : (2 * j + 1) % 2 = 1 := by omega
    have h2 : (2 * j + 1) / 2 = j := by omega
    have h3 := (conv_closed j).2
    rw [show 2 * j + 2 = 2 * j + 1 + 1 by ring] at h3
    rw [h1, h2, h3]
    push_cast
    ring

/-! ### Dirichlet's divisor problem with error `O(√y)` -/

private lemma card_filter_mul_le {a N : ℕ} (ha : 0 < a) :
    ((Finset.Ioc 0 N).filter fun b => a * b ≤ N).card = N / a := by
  have h : (Finset.Ioc 0 N).filter (fun b => a * b ≤ N) = Finset.Ioc 0 (N / a) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.le_div_iff_mul_le ha]
    constructor
    · rintro ⟨⟨h0, _⟩, h⟩
      exact ⟨h0, by rw [mul_comm]; exact h⟩
    · rintro ⟨h0, h⟩
      refine ⟨⟨h0, ?_⟩, by rw [mul_comm]; exact h⟩
      calc b ≤ b * a := Nat.le_mul_of_pos_right b ha
        _ ≤ N := h
  rw [h, Nat.card_Ioc, Nat.sub_zero]

private lemma filter_le_Ioc {K N : ℕ} (h : K ≤ N) :
    (Finset.Ioc 0 N).filter (· ≤ K) = Finset.Ioc 0 K := by
  ext b
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  omega

/-- The Dirichlet hyperbola identity. -/
private lemma hyperbola (N : ℕ) :
    ∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.sigma 0 n + N.sqrt * N.sqrt =
      2 * ∑ a ∈ Finset.Ioc 0 N.sqrt, N / a := by
  set K := N.sqrt with hK
  have hKN : K ≤ N := Nat.sqrt_le_self N
  have hK1 : ∀ a b, a ≤ K → b ≤ K → a * b ≤ N := fun a b ha hb =>
    (Nat.mul_le_mul ha hb).trans (Nat.sqrt_le N)
  have hK2 : ∀ a b, K < a → K < b → N < a * b := fun a b ha hb =>
    (Nat.lt_succ_sqrt N).trans_le (Nat.mul_le_mul ha hb)
  have hpt : ∀ a b : ℕ,
      ((if a * b ≤ N then 1 else 0) + (if a ≤ K then (if b ≤ K then 1 else 0) else 0) : ℕ) =
        (if a ≤ K then (if a * b ≤ N then 1 else 0) else 0) +
          (if b ≤ K then (if a * b ≤ N then 1 else 0) else 0) := by
    intro a b
    by_cases ha : a ≤ K <;> by_cases hb : b ≤ K
    · simp [ha, hb, hK1 a b ha hb]
    · simp [ha, hb]
    · simp [ha, hb]
    · have := hK2 a b (not_le.mp ha) (not_le.mp hb)
      simp [ha, hb, not_le.mpr this]
  have hrow : ∀ a ∈ Finset.Ioc 0 N,
      ∑ b ∈ Finset.Ioc 0 N, (if a * b ≤ N then 1 else 0) = N / a := by
    intro a ha
    rw [← Finset.card_filter]
    exact card_filter_mul_le (Finset.mem_Ioc.mp ha).1
  have hcol : ∀ b ∈ Finset.Ioc 0 N,
      ∑ a ∈ Finset.Ioc 0 N, (if a * b ≤ N then 1 else 0) = N / b := by
    intro b hb
    simp_rw [mul_comm _ b]
    exact hrow b hb
  have hKcount : ∑ b ∈ Finset.Ioc 0 N, (if b ≤ K then 1 else 0) = K := by
    rw [← Finset.card_filter, filter_le_Ioc hKN, Nat.card_Ioc, Nat.sub_zero]
  have hsum := congrArg (fun F : ℕ → ℕ → ℕ => ∑ a ∈ Finset.Ioc 0 N, ∑ b ∈ Finset.Ioc 0 N, F a b)
    (funext fun a => funext fun b => hpt a b)
  simp only [Finset.sum_add_distrib] at hsum
  rw [Finset.sum_congr rfl hrow] at hsum
  have hA : ∑ a ∈ Finset.Ioc 0 N, ∑ b ∈ Finset.Ioc 0 N,
      (if a ≤ K then (if b ≤ K then 1 else 0) else 0) = K * K := by
    have : ∀ a ∈ Finset.Ioc 0 N, ∑ b ∈ Finset.Ioc 0 N,
        (if a ≤ K then (if b ≤ K then 1 else 0) else 0) = if a ≤ K then K else 0 := by
      intro a _
      split_ifs
      · exact hKcount
      · simp
    rw [Finset.sum_congr rfl this, ← Finset.sum_filter, filter_le_Ioc hKN]
    simp
  have hB : ∑ a ∈ Finset.Ioc 0 N, ∑ b ∈ Finset.Ioc 0 N,
      (if a ≤ K then (if a * b ≤ N then 1 else 0) else 0) = ∑ a ∈ Finset.Ioc 0 K, N / a := by
    have : ∀ a ∈ Finset.Ioc 0 N, ∑ b ∈ Finset.Ioc 0 N,
        (if a ≤ K then (if a * b ≤ N then 1 else 0) else 0) = if a ≤ K then N / a else 0 := by
      intro a ha
      split_ifs
      · exact hrow a ha
      · simp
    rw [Finset.sum_congr rfl this, ← Finset.sum_filter, filter_le_Ioc hKN]
  have hC : ∑ a ∈ Finset.Ioc 0 N, ∑ b ∈ Finset.Ioc 0 N,
      (if b ≤ K then (if a * b ≤ N then 1 else 0) else 0) = ∑ a ∈ Finset.Ioc 0 K, N / a := by
    rw [Finset.sum_comm]
    have : ∀ b ∈ Finset.Ioc 0 N, ∑ a ∈ Finset.Ioc 0 N,
        (if b ≤ K then (if a * b ≤ N then 1 else 0) else 0) = if b ≤ K then N / b else 0 := by
      intro b hb
      split_ifs
      · exact hcol b hb
      · simp
    rw [Finset.sum_congr rfl this, ← Finset.sum_filter, filter_le_Ioc hKN]
  rw [hA, hB, hC] at hsum
  rw [ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div, hsum]
  ring

/-- Dirichlet's divisor problem: `∑_{n ≤ y} d(n) = y log y + (2γ - 1) y + O(√y)`. -/
private lemma divisor_sum_bound {y : ℝ} (hy : 1 ≤ y) :
    |∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, dR n -
      (y * Real.log y + (2 * Real.eulerMascheroniConstant - 1) * y)| ≤ 25 * Real.sqrt y := by
  set N := ⌊y⌋₊ with hN
  set K := N.sqrt with hK
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hy)
  have hK1 : 1 ≤ K := Nat.sqrt_pos.mpr hN1
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hKy : (K : ℝ) ^ 2 ≤ y := by
    have h1 : (K : ℝ) * K ≤ N := by exact_mod_cast Nat.sqrt_le N
    have h2 : (N : ℝ) ≤ y := Nat.floor_le (by linarith)
    nlinarith
  have hyK : y < ((K : ℝ) + 1) ^ 2 := by
    have h1 : (N : ℝ) + 1 ≤ ((K : ℝ) + 1) * ((K : ℝ) + 1) := by
      exact_mod_cast Nat.lt_succ_sqrt N
    have h2 : y < (N : ℝ) + 1 := Nat.lt_floor_add_one y
    nlinarith
  have hKsqrt : (K : ℝ) ≤ Real.sqrt y := Real.le_sqrt_of_sq_le hKy
  -- the hyperbola identity, cast to `ℝ`
  have hhyp : ∑ n ∈ Finset.Ioc 0 N, dR n =
      2 * ∑ a ∈ Finset.Ioc 0 K, ((N / a : ℕ) : ℝ) - (K : ℝ) * K := by
    have h := hyperbola N
    rw [← hK] at h
    have h' := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at h'
    simp only [dR, ArithmeticFunction.natCoe_apply]
    linarith
  -- floor approximation
  have hfl : ∀ a ∈ Finset.Ioc 0 K, |((N / a : ℕ) : ℝ) - y * (a : ℝ)⁻¹| ≤ 1 := by
    intro a ha
    have ha0 : (0 : ℝ) < a := by exact_mod_cast (Finset.mem_Ioc.mp ha).1
    have hfa : ((N / a : ℕ) : ℝ) = (⌊y / a⌋₊ : ℝ) := by
      rw [Nat.floor_div_natCast]
    rw [hfa, abs_le]
    have h1 := Nat.floor_le (div_nonneg (by linarith : (0 : ℝ) ≤ y) ha0.le)
    have h2 := Nat.lt_floor_add_one (y / a)
    rw [← div_eq_mul_inv]
    constructor <;> linarith
  set H : ℝ := ∑ a ∈ Finset.Ioc 0 K, (a : ℝ)⁻¹ with hH
  have hsumfl : |∑ a ∈ Finset.Ioc 0 K, ((N / a : ℕ) : ℝ) - y * H| ≤ K := by
    rw [hH, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ a ∈ Finset.Ioc 0 K, |((N / a : ℕ) : ℝ) - y * (a : ℝ)⁻¹| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ Finset.Ioc 0 K, (1 : ℝ) := Finset.sum_le_sum hfl
      _ = K := by simp
  -- harmonic numbers and Euler's constant
  have hHarm : H = (harmonic K : ℝ) := by
    rw [hH, harmonic_eq_sum_Icc]
    push_cast
    rfl
  have hγ1 := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant K
  have hγ2 := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' K
  rw [Real.eulerMascheroniSeq] at hγ1
  have hK0 : K ≠ 0 := by omega
  simp only [Real.eulerMascheroniSeq', hK0, ↓reduceIte] at hγ2
  rw [← hHarm] at hγ1 hγ2
  have hlogK : Real.log ((K : ℝ) + 1) - Real.log K ≤ 1 / K := by
    rw [← Real.log_div (by linarith) (by linarith)]
    have := Real.log_le_sub_one_of_pos (show 0 < ((K : ℝ) + 1) / K by positivity)
    have e : ((K : ℝ) + 1) / K - 1 = 1 / K := by field_simp; ring
    linarith
  set E2 := H - Real.log K - Real.eulerMascheroniConstant with hE2
  have hE2a : 0 ≤ E2 := by linarith
  have hE2b : E2 ≤ 1 / K := by linarith
  -- the logarithmic comparison
  set L := Real.log (y / (K : ℝ) ^ 2) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
  have hL1 : L ≤ y / (K : ℝ) ^ 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hLeq : L = Real.log y - 2 * Real.log K := by
    rw [hL, Real.log_div (by linarith) (by positivity), Real.log_pow]
    push_cast
    ring
  have hyL : y * L ≤ 12 * K := by
    have h1 : y / (K : ℝ) ^ 2 - 1 = (y - (K : ℝ) ^ 2) / (K : ℝ) ^ 2 := by field_simp
    have h2 : y - (K : ℝ) ^ 2 ≤ 3 * K := by nlinarith
    have h3 : y * L ≤ y * ((y - (K : ℝ) ^ 2) / (K : ℝ) ^ 2) := by
      rw [← h1]; exact mul_le_mul_of_nonneg_left hL1 (by linarith)
    have h4 : y * ((y - (K : ℝ) ^ 2) / (K : ℝ) ^ 2) ≤ 4 * (K : ℝ) ^ 2 * (3 * K / (K : ℝ) ^ 2) := by
      apply mul_le_mul (by nlinarith) (div_le_div_of_nonneg_right h2 (by positivity))
        (div_nonneg (by linarith) (by positivity)) (by positivity)
    have h5 : 4 * (K : ℝ) ^ 2 * (3 * K / (K : ℝ) ^ 2) = 12 * K := by
      field_simp
      norm_num
    linarith
  have hyE2 : y * E2 ≤ 4 * K := by
    have : y * E2 ≤ y * (1 / K) := mul_le_mul_of_nonneg_left hE2b (by linarith)
    have h' : y * (1 / (K : ℝ)) ≤ 4 * K := by
      rw [mul_one_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hyE2' : 0 ≤ y * E2 := mul_nonneg (by linarith) hE2a
  have hyL' : 0 ≤ y * L := mul_nonneg (by linarith) hL0
  have hyK2 : y - (K : ℝ) * K ≤ 3 * K := by nlinarith
  have hyK2' : 0 ≤ y - (K : ℝ) * K := by nlinarith
  have hkey : ∑ n ∈ Finset.Ioc 0 N, dR n -
      (y * Real.log y + (2 * Real.eulerMascheroniConstant - 1) * y) =
      2 * (∑ a ∈ Finset.Ioc 0 K, ((N / a : ℕ) : ℝ) - y * H) + 2 * (y * E2) - y * L +
        (y - (K : ℝ) * K) := by
    rw [hhyp, hE2, hLeq]
    ring
  rw [hkey]
  have habs := abs_le.mp hsumfl
  rw [abs_le]
  constructor <;> nlinarith

/-! ### Rankin-type bounds for the kernel -/

private lemma rpow_natCast_pow (p k : ℕ) (s : ℝ) :
    ((p ^ k : ℕ) : ℝ) ^ s = ((p : ℝ) ^ s) ^ k := by
  rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul (Nat.cast_nonneg _),
    ← Real.rpow_natCast ((p : ℝ) ^ s) k, ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm]

private lemma abs_gLoc_le (k : ℕ) : |gLoc k| ≤ k + 1 := by
  rw [gLoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · norm_num
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [abs_of_nonneg (by linarith)]
    linarith

private lemma abs_gLoc_succ (k : ℕ) : |gLoc (k + 1)| = k := by
  rw [gLoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  push_cast
  simp

private lemma hasSum_local_abs {Y : ℝ} (hY0 : 0 ≤ Y) (hY1 : Y < 1) :
    HasSum (fun k => |gLoc k| * Y ^ k) (1 + Y ^ 2 / (1 - Y) ^ 2) := by
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one (r := Y)
    (by rw [Real.norm_of_nonneg hY0]; exact hY1)).mul_left Y
  refine (hasSum_nat_add_iff' 1).mp ?_
  have e0 : |gLoc 0| = 1 := by norm_num [gLoc]
  rw [Finset.sum_range_one, e0, pow_zero, mul_one]
  convert h using 1
  · funext k
    rw [abs_gLoc_succ, pow_succ]
    ring
  · ring

private lemma local_le {Y : ℝ} (hY0 : 0 ≤ Y) (hY : Y ≤ 5 / 7) :
    1 + Y ^ 2 / (1 - Y) ^ 2 ≤ (1 - Y ^ 2)⁻¹ * (1 + 7 * Y ^ 3) := by
  have h1 : 0 < 1 - Y := by linarith
  have h2 : 0 < 1 - Y ^ 2 := by nlinarith
  rw [inv_mul_eq_div, add_div' _ _ _ (pow_pos h1 2).ne', div_le_div_iff₀ (pow_pos h1 2) h2]
  nlinarith [mul_nonneg (mul_nonneg h1.le (pow_nonneg hY0 3)) (by linarith : (0 : ℝ) ≤ 5 - 7 * Y)]

private lemma Y_facts {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    0 ≤ (p : ℝ) ^ (-σ) ∧ (p : ℝ) ^ (-σ) ≤ 5 / 7 ∧
      ((p : ℝ) ^ (-σ)) ^ 2 = (p : ℝ) ^ (-(2 * σ)) ∧
      ((p : ℝ) ^ (-σ)) ^ 3 ≤ (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hY0 : 0 ≤ (p : ℝ) ^ (-σ) := Real.rpow_nonneg (by linarith) _
  have hsq : ((p : ℝ) ^ (-σ)) ^ 2 = (p : ℝ) ^ (-(2 * σ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1
    push_cast
    ring
  have hcube : ((p : ℝ) ^ (-σ)) ^ 3 = (p : ℝ) ^ (-(3 * σ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1
    push_cast
    ring
  have hle1 : (p : ℝ) ^ (-(2 * σ)) ≤ (p : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have hinv : (p : ℝ) ^ (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.rpow_neg_one, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hp2
  refine ⟨hY0, ?_, hsq, ?_⟩
  · nlinarith
  · rw [hcube]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)

private lemma sum_range_le_euler {f : ℕ → ℝ} (hf0 : f 0 = 0) (hnn : ∀ m, 0 ≤ f m)
    (hf₁ : f 1 = 1) (hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n)
    (hsum : ∀ {p : ℕ}, p.Prime → Summable (fun n : ℕ ↦ ‖f (p ^ n)‖)) (N : ℕ) :
    ∑ m ∈ Finset.range N, f m ≤ ∏ p ∈ N.primesBelow, ∑' k : ℕ, f (p ^ k) := by
  have h := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum hf₁ hmul
    hsum N).2
  have h' := hasSum_subtype_iff_indicator.mp h
  calc ∑ m ∈ Finset.range N, f m = ∑ m ∈ Finset.range N, (N.smoothNumbers).indicator f m := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · rw [Set.indicator_apply]
          split_ifs <;> simp [hf0]
        · rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt hm0 (Finset.mem_range.mp hm))]
    _ ≤ _ := sum_le_hasSum _ (fun i _ => Set.indicator_nonneg (fun m _ => hnn m) i) h'

private lemma tsum_rpow_le {t : ℝ} (ht : 1 < t) :
    ∑' n : ℕ, (n : ℝ) ^ (-t) ≤ 1 / (1 - (2 : ℝ) ^ (1 - t)) := by
  set r : ℝ := (2 : ℝ) ^ (1 - t) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hmono : ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n → (n : ℝ) ^ (-t) ≤ (m : ℝ) ^ (-t) := by
    intro m n hm hmn
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hm) (by exact_mod_cast hmn)
      (by linarith)
  refine Real.tsum_le_of_sum_range_le (fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    fun M => ?_
  have h1 : ∑ i ∈ Finset.range M, (i : ℝ) ^ (-t) ≤ ∑ i ∈ Finset.range (2 ^ M), (i : ℝ) ^ (-t) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono Nat.lt_two_pow_self.le)
      (fun i _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have h2 := Finset.le_sum_condensed hmono M
  have h3 : ∀ k ∈ Finset.range M, 2 ^ k • ((2 ^ k : ℕ) : ℝ) ^ (-t) = r ^ k := by
    intro k _
    rw [nsmul_eq_mul, rpow_natCast_pow, hr, show (1 : ℝ) - t = 1 + -t by ring,
      Real.rpow_add (by norm_num), Real.rpow_one, mul_pow]
    push_cast
    ring
  rw [Finset.sum_congr rfl h3, Nat.cast_zero, Real.zero_rpow (by linarith), zero_add] at h2
  have h4 : ∑ k ∈ Finset.range M, r ^ k ≤ ∑' k, r ^ k :=
    (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun k _ => pow_nonneg hr0 k)
  rw [tsum_geometric_of_lt_one hr0 hr1] at h4
  rw [one_div]
  linarith

private lemma prod_inv_le {t : ℝ} (ht : 1 < t) (N : ℕ) :
    ∏ p ∈ N.primesBelow, (1 - (p : ℝ) ^ (-t))⁻¹ ≤ ∑' n : ℕ, (n : ℝ) ^ (-t) := by
  set f : ℕ → ℝ := fun n => (n : ℝ) ^ (-t) with hf
  have hf1 : f 1 = 1 := by simp [hf]
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n := by
    intro m n _
    simp only [hf, Nat.cast_mul]
    exact Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hloc : ∀ {p : ℕ}, p.Prime → HasSum (fun k => f (p ^ k)) (1 - (p : ℝ) ^ (-t))⁻¹ := by
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have h0 : 0 ≤ (p : ℝ) ^ (-t) := Real.rpow_nonneg (by linarith) _
    have h1 : (p : ℝ) ^ (-t) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
    convert hasSum_geometric_of_lt_one h0 h1 using 1
    funext k
    exact rpow_natCast_pow p k (-t)
  have hnn : ∀ n, 0 ≤ f n := fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsum : ∀ {p : ℕ}, p.Prime → Summable (fun n : ℕ ↦ ‖f (p ^ n)‖) := by
    intro p hp
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hnn _)] using (hloc hp).summable
  have h := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum hf1 hmul
    hsum N).2
  have h' := (hasSum_subtype_iff_indicator (f := f) (s := N.smoothNumbers)).mp h
  have hall : HasSum f (∑' n, f n) := (Real.summable_nat_rpow.mpr (by linarith)).hasSum
  have hle := hasSum_le (fun n => Set.indicator_le_self' (fun m _ => hnn m) n) h' hall
  rwa [Finset.prod_congr rfl (fun p hp => (hloc (Nat.prime_of_mem_primesBelow hp)).tsum_eq)]
    at hle

private lemma geom_bound {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    1 / (1 - (2 : ℝ) ^ (1 - (1 + 2 * ε))) ≤ 2 / ε := by
  have h1 : (2 : ℝ) ^ (1 - (1 + 2 * ε)) = (Real.exp (2 * ε * Real.log 2))⁻¹ := by
    rw [show (1 : ℝ) - (1 + 2 * ε) = -(2 * ε) by ring, Real.rpow_neg (by norm_num),
      Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 2)]
  have hlog : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have h2 : 1 + ε ≤ Real.exp (2 * ε * Real.log 2) := by
    have := Real.add_one_le_exp (2 * ε * Real.log 2)
    nlinarith
  set E := Real.exp (2 * ε * Real.log 2) with hE
  have hE1 : 0 < E - 1 := by linarith
  have hE0 : 0 < E := by linarith
  rw [h1, show 1 - E⁻¹ = (E - 1) / E by field_simp, one_div_div,
    div_le_div_iff₀ hE1 hε]
  nlinarith

/-- **Rankin bound.** `∑_{m < N} |g(m)| m^{-1/2-ε} ≤ K₀ / ε` uniformly in `N`. -/
private lemma rankin : ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ N : ℕ,
    ∑ m ∈ Finset.range N, |gFun m| * (m : ℝ) ^ (-(1 / 2 + ε)) ≤ K₀ / ε := by
  set C : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ)) with hC
  have hCsum : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  refine ⟨2 * Real.exp (7 * C), by positivity, fun ε hε hε1 N => ?_⟩
  set σ : ℝ := 1 / 2 + ε with hσ
  have hσ2 : 1 / 2 ≤ σ := by linarith
  set f : ℕ → ℝ := fun m => |gFun m| * (m : ℝ) ^ (-σ) with hf
  have hf0 : f 0 = 0 := by simp [hf]
  have hnn : ∀ m, 0 ≤ f m :=
    fun m => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hf1 : f 1 = 1 := by simp [hf, gFun_isMultiplicative.map_one]
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n := by
    intro m n h
    simp only [hf, gFun_isMultiplicative.map_mul_of_coprime h, abs_mul, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    ring
  have hpow : ∀ {p : ℕ}, p.Prime → ∀ k, f (p ^ k) = |gLoc k| * ((p : ℝ) ^ (-σ)) ^ k := by
    intro p hp k
    simp only [hf, gFun_prime_pow hp, rpow_natCast_pow]
  have hloc : ∀ {p : ℕ}, p.Prime → HasSum (fun k => f (p ^ k))
      (1 + ((p : ℝ) ^ (-σ)) ^ 2 / (1 - (p : ℝ) ^ (-σ)) ^ 2) := by
    intro p hp
    obtain ⟨h0, h57, -, -⟩ := Y_facts hp hσ2
    simp only [hpow hp]
    exact hasSum_local_abs h0 (by linarith)
  have hsum : ∀ {p : ℕ}, p.Prime → Summable (fun n : ℕ ↦ ‖f (p ^ n)‖) := by
    intro p hp
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hnn _)] using (hloc hp).summable
  have h1 := sum_range_le_euler hf0 hnn hf1 hmul hsum N
  rw [Finset.prod_congr rfl (fun p hp => (hloc (Nat.prime_of_mem_primesBelow hp)).tsum_eq)]
    at h1
  have hpos : ∀ p ∈ N.primesBelow, 0 < 1 - (p : ℝ) ^ (-(1 + 2 * ε)) := by
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt
    have := Real.rpow_lt_one_of_one_lt_of_neg hp1 (show -(1 + 2 * ε) < 0 by linarith)
    linarith
  have h2 : ∏ p ∈ N.primesBelow, (1 + ((p : ℝ) ^ (-σ)) ^ 2 / (1 - (p : ℝ) ^ (-σ)) ^ 2) ≤
      ∏ p ∈ N.primesBelow,
        ((1 - (p : ℝ) ^ (-(1 + 2 * ε)))⁻¹ * (1 + 7 * (p : ℝ) ^ (-(3 / 2 : ℝ)))) := by
    refine Finset.prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_
    obtain ⟨h0, h57, hsq, hcube⟩ := Y_facts (Nat.prime_of_mem_primesBelow hp) hσ2
    calc _ ≤ (1 - ((p : ℝ) ^ (-σ)) ^ 2)⁻¹ * (1 + 7 * ((p : ℝ) ^ (-σ)) ^ 3) := local_le h0 h57
      _ ≤ _ := by
        rw [hsq, show 2 * σ = 1 + 2 * ε by rw [hσ]; ring]
        exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (hpos p hp).le)
  rw [Finset.prod_mul_distrib] at h2
  have h3 : ∏ p ∈ N.primesBelow, (1 + 7 * (p : ℝ) ^ (-(3 / 2 : ℝ))) ≤ Real.exp (7 * C) := by
    calc _ ≤ ∏ p ∈ N.primesBelow, Real.exp (7 * (p : ℝ) ^ (-(3 / 2 : ℝ))) :=
          Finset.prod_le_prod₀ (fun p _ => by positivity) fun p _ => by
            have := Real.add_one_le_exp (7 * (p : ℝ) ^ (-(3 / 2 : ℝ)))
            linarith
      _ = Real.exp (∑ p ∈ N.primesBelow, 7 * (p : ℝ) ^ (-(3 / 2 : ℝ))) :=
          (Real.exp_sum _ _).symm
      _ ≤ Real.exp (7 * C) := by
          rw [Real.exp_le_exp, ← Finset.mul_sum]
          gcongr
          calc _ ≤ ∑ n ∈ Finset.range N, (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (fun p hp => Finset.mem_range.mpr (Nat.lt_of_mem_primesBelow hp))
                  (fun n _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
            _ ≤ C := hCsum.sum_le_tsum _ (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have h4 : ∏ p ∈ N.primesBelow, (1 - (p : ℝ) ^ (-(1 + 2 * ε)))⁻¹ ≤ 2 / ε :=
    (prod_inv_le (by linarith) N).trans ((tsum_rpow_le (by linarith)).trans (geom_bound hε hε1))
  have h5 : 0 ≤ ∏ p ∈ N.primesBelow, (1 - (p : ℝ) ^ (-(1 + 2 * ε)))⁻¹ :=
    Finset.prod_nonneg fun p hp => inv_nonneg.mpr (hpos p hp).le
  have h6 : 0 ≤ ∏ p ∈ N.primesBelow, (1 + 7 * (p : ℝ) ^ (-(3 / 2 : ℝ))) :=
    Finset.prod_nonneg fun p _ => by positivity
  calc ∑ m ∈ Finset.range N, |gFun m| * (m : ℝ) ^ (-(1 / 2 + ε)) = ∑ m ∈ Finset.range N, f m :=
        rfl
    _ ≤ _ := h1.trans h2
    _ ≤ 2 / ε * Real.exp (7 * C) := mul_le_mul h4 h3 h6 (by positivity)
    _ = 2 * Real.exp (7 * C) / ε := by ring

/-! ### Tail estimates from the Rankin bound -/

/-- The conclusion of `rankin` for a given constant. -/
private def RankinBound (K₀ : ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ N : ℕ,
    ∑ m ∈ Finset.range N, |gFun m| * (m : ℝ) ^ (-(1 / 2 + ε)) ≤ K₀ / ε

private lemma rankin_shift {K₀ : ℝ} (hK : RankinBound K₀) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (k M : ℕ) :
    ∑ i ∈ Finset.range M, |gFun (i + k)| * ((i + k : ℕ) : ℝ) ^ (-(1 / 2 + ε)) ≤ K₀ / ε := by
  have h := hK ε hε hε1 (k + M)
  rw [Finset.sum_range_add] at h
  have h0 : 0 ≤ ∑ i ∈ Finset.range k, |gFun i| * (i : ℝ) ^ (-(1 / 2 + ε)) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have e : ∑ i ∈ Finset.range M, |gFun (k + i)| * ((k + i : ℕ) : ℝ) ^ (-(1 / 2 + ε)) =
      ∑ i ∈ Finset.range M, |gFun (i + k)| * ((i + k : ℕ) : ℝ) ^ (-(1 / 2 + ε)) :=
    Finset.sum_congr rfl fun i _ => by rw [add_comm k i]
  linarith

private lemma log_ge_four {x : ℝ} (hx : 64 ≤ x) : 4 < Real.log x := by
  have h1 : Real.log 64 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have h2 : Real.log 64 = 6 * Real.log 2 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
    norm_num
  have h3 := Real.log_two_gt_d9
  linarith

private lemma rpow_eps {x : ℝ} (hx : 1 < x) (c : ℝ) :
    x ^ (-(1 / 2 : ℝ) + c * (1 / Real.log x)) = Real.exp c / Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos hx
  rw [Real.rpow_add hx0, Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos hx0, show Real.log x * (c * (1 / Real.log x)) = c by field_simp]
  ring

private lemma pt1 {x : ℝ} (hx : 64 ≤ x) {m : ℕ} (hm : x ≤ m) :
    (m : ℝ)⁻¹ ≤ (m : ℝ) ^ (-(1 / 2 + 1 / Real.log x)) * (Real.exp 1 / Real.sqrt x) := by
  have hl := log_ge_four hx
  have hm0 : (0 : ℝ) < m := by linarith
  have hε2 : 1 / Real.log x ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have h : (m : ℝ)⁻¹ = (m : ℝ) ^ (-(1 / 2 + 1 / Real.log x)) *
      (m : ℝ) ^ (-(1 / 2 : ℝ) + 1 * (1 / Real.log x)) := by
    rw [← Real.rpow_add hm0, ← Real.rpow_neg_one]
    congr 1
    ring
  rw [h, ← rpow_eps (by linarith) 1]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) hm (by linarith))
    (Real.rpow_nonneg hm0.le _)

private lemma pt2 {x : ℝ} (hx : 64 ≤ x) {m : ℕ} (hm : x ≤ m) :
    Real.log m * (m : ℝ)⁻¹ ≤
      Real.log x * ((m : ℝ) ^ (-(1 / 2 + 1 / Real.log x)) * (Real.exp 2 / Real.sqrt x)) := by
  have hl := log_ge_four hx
  set ε := 1 / Real.log x with hε
  have hεpos : 0 < ε := by positivity
  have hε4 : ε ≤ 1 / 4 := by
    rw [hε, div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hlogm : Real.log m ≤ Real.log x * (m : ℝ) ^ ε := by
    have h := Real.log_le_rpow_div hm0.le hεpos
    have e : (m : ℝ) ^ ε / ε = Real.log x * (m : ℝ) ^ ε := by
      rw [hε]
      field_simp
    linarith
  have hsplit : (m : ℝ) ^ ε * (m : ℝ)⁻¹ =
      (m : ℝ) ^ (-(1 / 2 + ε)) * (m : ℝ) ^ (-(1 / 2 : ℝ) + 2 * ε) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hm0, ← Real.rpow_add hm0]
    congr 1
    ring
  have hcmp : (m : ℝ) ^ (-(1 / 2 : ℝ) + 2 * ε) ≤ x ^ (-(1 / 2 : ℝ) + 2 * ε) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hm (by linarith)
  rw [hε, rpow_eps (by linarith) 2, ← hε] at hcmp
  have hlx : 0 ≤ Real.log x := by linarith
  calc Real.log m * (m : ℝ)⁻¹ ≤ Real.log x * (m : ℝ) ^ ε * (m : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right hlogm (by positivity)
    _ = Real.log x * ((m : ℝ) ^ (-(1 / 2 + ε)) * (m : ℝ) ^ (-(1 / 2 : ℝ) + 2 * ε)) := by
        rw [mul_assoc, hsplit]
    _ ≤ _ := by
        gcongr

private lemma pt3 {x : ℝ} (hx : 64 ≤ x) {m : ℕ} (hm1 : 1 ≤ m) (hm : (m : ℝ) ≤ x) :
    (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Real.exp 1 * (m : ℝ) ^ (-(1 / 2 + 1 / Real.log x)) := by
  have hl := log_ge_four hx
  set ε := 1 / Real.log x with hε
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have h : (m : ℝ) ^ (-(1 / 2 : ℝ)) = (m : ℝ) ^ (-(1 / 2 + ε)) * (m : ℝ) ^ ε := by
    rw [← Real.rpow_add hm0]
    congr 1
    ring
  have hxε : x ^ ε = Real.exp 1 := by
    rw [Real.rpow_def_of_pos (by linarith), hε, show Real.log x * (1 / Real.log x) = 1 by
      field_simp]
  have hcmp : (m : ℝ) ^ ε ≤ x ^ ε := Real.rpow_le_rpow hm0.le hm (by positivity)
  rw [h, hxε.symm, mul_comm]
  exact mul_le_mul_of_nonneg_right hcmp (Real.rpow_nonneg hm0.le _)

private lemma tail_le {F : ℕ → ℝ} (hF : Summable F) (k : ℕ) {B : ℝ}
    (hB : ∀ M, ∑ i ∈ Finset.range M, |F (i + k)| ≤ B) :
    |∑' m, F m - ∑ m ∈ Finset.range k, F m| ≤ B := by
  rw [← hF.sum_add_tsum_nat_add k, add_sub_cancel_left]
  have hs : Summable fun i => |F (i + k)| := ((summable_nat_add_iff k).mpr hF).abs
  calc |∑' i, F (i + k)| ≤ ∑' i, |F (i + k)| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun i => F (i + k))
          (by simpa only [Real.norm_eq_abs] using hs)
    _ ≤ B := Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _) hB

private lemma summ_abs1 {K₀ : ℝ} (hK : RankinBound K₀) :
    Summable fun m : ℕ => |gFun m| * (m : ℝ)⁻¹ := by
  refine summable_of_sum_range_le (c := K₀ / (1 / 2))
    (fun m => mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg _))) fun N => ?_
  have h := hK (1 / 2) (by norm_num) (by norm_num) N
  have e : ∀ m : ℕ, (m : ℝ) ^ (-(1 / 2 + 1 / 2 : ℝ)) = (m : ℝ)⁻¹ := by
    intro m
    rw [show -(1 / 2 + 1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  simpa only [e] using h

private lemma summ_abs2 {K₀ : ℝ} (hK : RankinBound K₀) :
    Summable fun m : ℕ => |gFun m| * Real.log m * (m : ℝ)⁻¹ := by
  refine summable_of_sum_range_le (c := 4 * (K₀ / (1 / 4)))
    (fun m => mul_nonneg (mul_nonneg (abs_nonneg _) (Real.log_natCast_nonneg m))
      (inv_nonneg.mpr (Nat.cast_nonneg _))) fun N => ?_
  have h := hK (1 / 4) (by norm_num) (by norm_num) N
  have hpt : ∀ m : ℕ, |gFun m| * Real.log m * (m : ℝ)⁻¹ ≤
      4 * (|gFun m| * (m : ℝ) ^ (-(1 / 2 + 1 / 4 : ℝ))) := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hlog := Real.log_le_rpow_div hm0.le (show (0 : ℝ) < 1 / 4 by norm_num)
    have e : (m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ)⁻¹ = (m : ℝ) ^ (-(1 / 2 + 1 / 4 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hm0]
      norm_num
    calc |gFun m| * Real.log m * (m : ℝ)⁻¹
        ≤ |gFun m| * ((m : ℝ) ^ (1 / 4 : ℝ) / (1 / 4)) * (m : ℝ)⁻¹ := by
          gcongr
      _ = 4 * (|gFun m| * ((m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ)⁻¹)) := by ring
      _ = _ := by rw [e]
  calc _ ≤ ∑ m ∈ Finset.range N, 4 * (|gFun m| * (m : ℝ) ^ (-(1 / 2 + 1 / 4 : ℝ))) :=
        Finset.sum_le_sum fun m _ => hpt m
    _ = 4 * ∑ m ∈ Finset.range N, |gFun m| * (m : ℝ) ^ (-(1 / 2 + 1 / 4 : ℝ)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by gcongr

private lemma summ1 {K₀ : ℝ} (hK : RankinBound K₀) : Summable fun m : ℕ => gFun m / m :=
  Summable.of_abs ((summ_abs1 hK).congr fun m => by rw [abs_div, Nat.abs_cast, div_eq_mul_inv])

private lemma summ2 {K₀ : ℝ} (hK : RankinBound K₀) :
    Summable fun m : ℕ => gFun m * Real.log m / m :=
  Summable.of_abs ((summ_abs2 hK).congr fun m => by
    rw [abs_div, abs_mul, Nat.abs_cast, abs_of_nonneg (Real.log_natCast_nonneg m),
      div_eq_mul_inv])

private lemma tail1 {K₀ : ℝ} (hK : RankinBound K₀) {x : ℝ} (hx : 64 ≤ x) :
    |∑' m : ℕ, gFun m / m - ∑ m ∈ Finset.range (⌊x⌋₊ + 1), gFun m / m| ≤
      Real.exp 1 * K₀ * Real.log x / Real.sqrt x := by
  have hl := log_ge_four hx
  refine tail_le (summ1 hK) _ fun M => ?_
  have hR := rankin_shift hK (ε := 1 / Real.log x) (by positivity)
    (by rw [div_le_one (by linarith)]; linarith) (⌊x⌋₊ + 1) M
  have hpt : ∀ i ∈ Finset.range M, |gFun (i + (⌊x⌋₊ + 1)) / ((i + (⌊x⌋₊ + 1) : ℕ) : ℝ)| ≤
      Real.exp 1 / Real.sqrt x * (|gFun (i + (⌊x⌋₊ + 1))| *
        ((i + (⌊x⌋₊ + 1) : ℕ) : ℝ) ^ (-(1 / 2 + 1 / Real.log x))) := by
    intro i _
    have hxm : x ≤ ((i + (⌊x⌋₊ + 1) : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one x
      push_cast
      linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    rw [abs_div, Nat.abs_cast, div_eq_mul_inv]
    have := pt1 hx hxm
    calc |gFun (i + (⌊x⌋₊ + 1))| * (((i + (⌊x⌋₊ + 1) : ℕ) : ℝ))⁻¹ ≤
        |gFun (i + (⌊x⌋₊ + 1))| * (((i + (⌊x⌋₊ + 1) : ℕ) : ℝ) ^ (-(1 / 2 + 1 / Real.log x)) *
          (Real.exp 1 / Real.sqrt x)) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = _ := by ring
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  calc _ ≤ ∑ i ∈ Finset.range M, Real.exp 1 / Real.sqrt x * (|gFun (i + (⌊x⌋₊ + 1))| *
        ((i + (⌊x⌋₊ + 1) : ℕ) : ℝ) ^ (-(1 / 2 + 1 / Real.log x))) := Finset.sum_le_sum hpt
    _ = Real.exp 1 / Real.sqrt x * ∑ i ∈ Finset.range M, |gFun (i + (⌊x⌋₊ + 1))| *
        ((i + (⌊x⌋₊ + 1) : ℕ) : ℝ) ^ (-(1 / 2 + 1 / Real.log x)) := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp 1 / Real.sqrt x * (K₀ / (1 / Real.log x)) := by gcongr
    _ = _ := by field_simp

private lemma tail2 {K₀ : ℝ} (hK : RankinBound K₀) {x : ℝ} (hx : 64 ≤ x) :
    |∑' m : ℕ, gFun m * Real.log m / m -
        ∑ m ∈ Finset.range (⌊x⌋₊ + 1), gFun m * Real.log m / m| ≤
      Real.exp 2 * K₀ * Real.log x ^ 2 / Real.sqrt x := by
  have hl := log_ge_four hx
  refine tail_le (summ2 hK) _ fun M => ?_
  have hR := rankin_shift hK (ε := 1 / Real.log x) (by positivity)
    (by rw [div_le_one (by linarith)]; linarith) (⌊x⌋₊ + 1) M
  have hpt : ∀ i ∈ Finset.range M,
      |gFun (i + (⌊x⌋₊ + 1)) * Real.log ((i + (⌊x⌋₊ + 1) : ℕ) : ℝ) /
        ((i + (⌊x⌋₊ + 1) : ℕ) : ℝ)| ≤
      Real.log x * (Real.exp 2 / Real.sqrt x) * (|gFun (i + (⌊x⌋₊ + 1))| *
        ((i + (⌊x⌋₊ + 1) : ℕ) : ℝ) ^ (-(1 / 2 + 1 / Real.log x))) := by
    intro i _
    have hxm : x ≤ ((i + (⌊x⌋₊ + 1) : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one x
      push_cast
      linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    rw [abs_div, abs_mul, Nat.abs_cast, abs_of_nonneg (Real.log_natCast_nonneg _),
      div_eq_mul_inv, mul_assoc]
    have := pt2 hx hxm
    calc |gFun (i + (⌊x⌋₊ + 1))| * (Real.log ((i + (⌊x⌋₊ + 1) : ℕ) : ℝ) *
          (((i + (⌊x⌋₊ + 1) : ℕ) : ℝ))⁻¹) ≤
        |gFun (i + (⌊x⌋₊ + 1))| * (Real.log x * (((i + (⌊x⌋₊ + 1) : ℕ) : ℝ) ^
          (-(1 / 2 + 1 / Real.log x)) * (Real.exp 2 / Real.sqrt x))) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = _ := by ring
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  have hlx : 0 ≤ Real.log x := by linarith
  calc _ ≤ ∑ i ∈ Finset.range M, Real.log x * (Real.exp 2 / Real.sqrt x) *
        (|gFun (i + (⌊x⌋₊ + 1))| * ((i + (⌊x⌋₊ + 1) : ℕ) : ℝ) ^ (-(1 / 2 + 1 / Real.log x))) :=
        Finset.sum_le_sum hpt
    _ = Real.log x * (Real.exp 2 / Real.sqrt x) * ∑ i ∈ Finset.range M,
        |gFun (i + (⌊x⌋₊ + 1))| * ((i + (⌊x⌋₊ + 1) : ℕ) : ℝ) ^ (-(1 / 2 + 1 / Real.log x)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ Real.log x * (Real.exp 2 / Real.sqrt x) * (K₀ / (1 / Real.log x)) := by gcongr
    _ = _ := by field_simp

private lemma head3 {K₀ : ℝ} (hK : RankinBound K₀) {x : ℝ} (hx : 64 ≤ x) :
    ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, |gFun m| * (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      Real.exp 1 * K₀ * Real.log x := by
  have hl := log_ge_four hx
  have hR := hK (1 / Real.log x) (by positivity) (by rw [div_le_one (by linarith)]; linarith)
    (⌊x⌋₊ + 1)
  have hsub : Finset.Ioc 0 ⌊x⌋₊ ⊆ Finset.range (⌊x⌋₊ + 1) := by
    intro m hm
    simp only [Finset.mem_Ioc, Finset.mem_range] at hm ⊢
    omega
  have hpt : ∀ m ∈ Finset.Ioc 0 ⌊x⌋₊, |gFun m| * (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      Real.exp 1 * (|gFun m| * (m : ℝ) ^ (-(1 / 2 + 1 / Real.log x))) := by
    intro m hm
    have hm' := Finset.mem_Ioc.mp hm
    have hmx : (m : ℝ) ≤ x := (Nat.cast_le.mpr hm'.2).trans (Nat.floor_le (by linarith))
    have := pt3 hx hm'.1 hmx
    calc |gFun m| * (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        |gFun m| * (Real.exp 1 * (m : ℝ) ^ (-(1 / 2 + 1 / Real.log x))) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = _ := by ring
  calc _ ≤ ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, Real.exp 1 * (|gFun m| *
        (m : ℝ) ^ (-(1 / 2 + 1 / Real.log x))) := Finset.sum_le_sum hpt
    _ = Real.exp 1 * ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, |gFun m| *
        (m : ℝ) ^ (-(1 / 2 + 1 / Real.log x)) := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp 1 * ∑ m ∈ Finset.range (⌊x⌋₊ + 1), |gFun m| *
        (m : ℝ) ^ (-(1 / 2 + 1 / Real.log x)) := by
        gcongr
    _ ≤ Real.exp 1 * (K₀ / (1 / Real.log x)) := by gcongr
    _ = _ := by field_simp

/-! ### The constants -/

private lemma hasSum_gLoc {X : ℝ} (hX0 : 0 ≤ X) (hX1 : X < 1) :
    HasSum (fun k => gLoc k * X ^ k) (X / (1 + X) ^ 2 + (1 + X)⁻¹) := by
  have hr : ‖-X‖ < 1 := by rw [norm_neg, Real.norm_of_nonneg hX0]; exact hX1
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hr
  have h2 := hasSum_geometric_of_norm_lt_one hr
  convert h2.sub h1 using 1
  · funext k
    simp only [gLoc, neg_pow X k]
    ring
  · ring

private lemma hasSum_kk1 {r : ℝ} (hr : ‖r‖ < 1) :
    HasSum (fun k : ℕ => (k : ℝ) * ((k : ℝ) - 1) * r ^ k) (2 * r ^ 2 / (1 - r) ^ 3) := by
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one 2 hr).mul_left (2 * r ^ 2)
  refine (hasSum_nat_add_iff' 2).mp ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    zero_mul, sub_self, mul_zero, zero_add, sub_zero]
  convert h using 1
  · funext n
    rw [Nat.cast_choose_two]
    push_cast
    ring
  · ring

private lemma hasSum_k_gLoc {X : ℝ} (hX0 : 0 ≤ X) (hX1 : X < 1) :
    HasSum (fun k : ℕ => (k : ℝ) * (gLoc k * X ^ k)) (-(2 * X ^ 2 / (1 + X) ^ 3)) := by
  have hr : ‖-X‖ < 1 := by rw [norm_neg, Real.norm_of_nonneg hX0]; exact hX1
  convert (hasSum_kk1 hr).neg using 1
  · funext k
    simp only [gLoc, neg_pow X k]
    ring
  · ring

private lemma norm_k_gLoc {X : ℝ} (hX0 : 0 ≤ X) (k : ℕ) :
    ‖(k : ℝ) * (gLoc k * X ^ k)‖ = (k : ℝ) * ((k : ℝ) - 1) * X ^ k := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hX0 k), Nat.abs_cast]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [abs_gLoc_succ]
    push_cast
    ring

/-- `g(m)/m` as a function `ℕ → ℝ`. -/
private noncomputable def fR (m : ℕ) : ℝ := gFun m / m

private lemma fR_zero : fR 0 = 0 := by simp [fR]

private lemma fR_one : fR 1 = 1 := by simp [fR, gFun_isMultiplicative.map_one]

private lemma fR_mul {m n : ℕ} (h : Nat.Coprime m n) : fR (m * n) = fR m * fR n := by
  simp only [fR, gFun_isMultiplicative.map_mul_of_coprime h, Nat.cast_mul]
  rw [mul_div_mul_comm]

private lemma fR_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    fR (p ^ k) = gLoc k * ((p : ℝ)⁻¹) ^ k := by
  rw [fR, gFun_prime_pow hp, Nat.cast_pow, inv_pow, div_eq_mul_inv]

private lemma inv_prime_facts {p : ℕ} (hp : p.Prime) :
    0 ≤ (p : ℝ)⁻¹ ∧ (p : ℝ)⁻¹ < 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact ⟨inv_nonneg.mpr (by linarith), inv_lt_one_of_one_lt₀ hp1⟩

private lemma summ_fR {K₀ : ℝ} (hK : RankinBound K₀) : Summable fun m => ‖fR m‖ := by
  simpa only [fR, Real.norm_eq_abs] using (summ1 hK).abs

private lemma local_fR {p : ℕ} (hp : p.Prime) :
    ∑' k, fR (p ^ k) = 1 - 1 / ((p : ℝ) + 1) ^ 2 := by
  obtain ⟨h0, h1⟩ := inv_prime_facts hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  simp only [fR_prime_pow hp]
  rw [(hasSum_gLoc h0 h1).tsum_eq]
  field_simp
  ring

/-- **The leading constant.** `∑ g(m)/m = ∏_p (1 - 1/(p+1)²)`. -/
private lemma tsum_fR {K₀ : ℝ} (hK : RankinBound K₀) :
    ∑' m, fR m = ∏' p : Nat.Primes, (1 - 1 / (((p : ℕ) : ℝ) + 1) ^ 2) := by
  rw [← EulerProduct.eulerProduct_tprod fR_one (fun h => fR_mul h) (summ_fR hK) fR_zero]
  exact tprod_congr fun p => local_fR p.prop

/-- Splitting off the `p`-part of the summation variable. -/
private lemma tsum_split_prime {f : ℕ → ℝ} (hf0 : f 0 = 0)
    (hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n)
    (hfs : Summable fun m => ‖f m‖) {p : ℕ} (hp : p.Prime) (φ : ℕ → ℝ)
    (hφ : Summable fun k => ‖φ k * f (p ^ k)‖) :
    ∑' m, f m * φ (m.factorization p) =
      (∑' k, φ k * f (p ^ k)) * ∑' m : {m : ℕ // ¬ p ∣ m}, f m := by
  have hs2 : Summable fun m : {m : ℕ // ¬ p ∣ m} => ‖f m‖ :=
    hfs.comp_injective Subtype.val_injective
  rw [tsum_mul_tsum_of_summable_norm hφ hs2]
  set e : ℕ × {m : ℕ // ¬ p ∣ m} → ℕ := fun c => p ^ c.1 * c.2 with he
  have hv : ∀ c : ℕ × {m : ℕ // ¬ p ∣ m}, (e c).factorization p = c.1 := by
    rintro ⟨k, m, hm⟩
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact hm (dvd_zero p)
    simp only [he]
    rw [Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hm0, Finsupp.add_apply,
      hp.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hm,
      add_zero]
  have hinj : Function.Injective e := by
    rintro ⟨k, m, hm⟩ ⟨k', m', hm'⟩ h
    have hk : k = k' := by
      have h1 := hv (k, ⟨m, hm⟩)
      have h2 := hv (k', ⟨m', hm'⟩)
      rw [h] at h1
      exact h1.symm.trans h2
    subst hk
    have hmm : m = m' := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k) h
    subst hmm
    rfl
  have hsupp : Function.support (fun m => f m * φ (m.factorization p)) ⊆ Set.range e := by
    intro m hm
    have hm0 : m ≠ 0 := by
      rintro rfl
      simp [hf0] at hm
    refine ⟨(m.factorization p, ⟨m / p ^ m.factorization p, Nat.not_dvd_ordCompl hp hm0⟩), ?_⟩
    simp only [he]
    exact Nat.ordProj_mul_ordCompl_eq_self m p
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun c => ?_
  rw [hv]
  obtain ⟨k, m, hm⟩ := c
  simp only [he]
  rw [hmul (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm))]
  ring

private lemma local_value {K₀ : ℝ} (hK : RankinBound K₀) {p : ℕ} (hp : p.Prime) :
    ∑' m, fR m * (m.factorization p : ℝ) =
      -2 * (∑' m, fR m) / (((p : ℝ) + 1) * ((p : ℝ) + 2)) := by
  obtain ⟨h0, h1⟩ := inv_prime_facts hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hV := tsum_split_prime fR_zero (fun h => fR_mul h) (summ_fR hK) hp (fun k => (k : ℝ))
    (by
      simp only [fR_prime_pow hp, norm_k_gLoc h0]
      exact (hasSum_kk1 (r := (p : ℝ)⁻¹) (by rw [Real.norm_of_nonneg h0]; exact h1)).summable)
  have hA := tsum_split_prime fR_zero (fun h => fR_mul h) (summ_fR hK) hp (fun _ => (1 : ℝ))
    (by
      simp only [fR_prime_pow hp, one_mul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (pow_nonneg h0 _)]
      exact (hasSum_local_abs h0 h1).summable)
  simp only [mul_one, one_mul] at hA
  simp only [fR_prime_pow hp] at hV hA
  rw [(hasSum_k_gLoc h0 h1).tsum_eq] at hV
  rw [(hasSum_gLoc h0 h1).tsum_eq] at hA
  rw [hV, hA]
  field_simp
  ring

private lemma log_eq_sum {m : ℕ} (hm : m ≠ 0) :
    Real.log m = ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log p := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm]
  rw [Finsupp.prod, Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr (Nat.support_factorization m) fun p _ => ?_
    rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    have : 0 < p := Nat.pos_of_mem_primeFactors (by rwa [Nat.support_factorization] at hp)
    positivity

private lemma tsum_log_eq {K₀ : ℝ} (hK : RankinBound K₀) :
    ∑' m : ℕ, gFun m * Real.log m / m =
      ∑' p : ℕ, Real.log p * ∑' m : ℕ, fR m * (m.factorization p : ℝ) := by
  set W : ℕ → ℕ → ℝ := fun m p => fR m * (m.factorization p : ℝ) * Real.log p with hW
  have hzero : ∀ m p, p ∉ m.primeFactors → W m p = 0 := by
    intro m p hp
    have h0 : m.factorization p = 0 := by
      rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
    simp only [hW, h0]
    simp
  have hrow : ∀ m, ∑' p, W m p = gFun m * Real.log m / m := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · simp [hW, fR]
    rw [tsum_eq_sum (s := m.primeFactors) (fun p hp => hzero m p hp), log_eq_sum hm,
      Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [hW, fR]
    ring
  have habs_row : ∀ m, ∑' p, |W m p| = |gFun m| * Real.log m * (m : ℝ)⁻¹ := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · simp [hW, fR]
    rw [tsum_eq_sum (s := m.primeFactors) (fun p hp => by rw [hzero m p hp, abs_zero]),
      log_eq_sum hm, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [hW, fR]
    rw [abs_mul, abs_mul, abs_div, Nat.abs_cast, Nat.abs_cast,
      abs_of_nonneg (Real.log_natCast_nonneg p)]
    ring
  have hsumm : Summable (Function.uncurry W) := by
    refine Summable.of_abs ((summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
      ⟨fun m => ?_, ?_⟩)
    · exact summable_of_ne_finset_zero (s := m.primeFactors) fun p hp => by
        simp only [Function.uncurry_apply_pair]
        rw [hzero m p hp, abs_zero]
    · simp only [Function.uncurry_apply_pair, habs_row]
      exact summ_abs2 hK
  rw [← tsum_congr hrow, ← hsumm.tsum_comm]
  refine tsum_congr fun p => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  simp only [hW]
  ring

/-- **The second constant.** `∑ g(m) log m / m = -2 A_τ ∑_p log p / ((p+1)(p+2))`. -/
private lemma tsum_log_formula {K₀ : ℝ} (hK : RankinBound K₀) :
    ∑' m : ℕ, gFun m * Real.log m / m = -2 * (∑' m, fR m) *
      ∑' p : Nat.Primes, Real.log (p : ℕ) / ((((p : ℕ) : ℝ) + 1) * (((p : ℕ) : ℝ) + 2)) := by
  rw [tsum_log_eq hK]
  set G : ℕ → ℝ := fun p => if p.Prime then
    -2 * (∑' m, fR m) * (Real.log p / (((p : ℝ) + 1) * ((p : ℝ) + 2))) else 0 with hG
  have hpt : ∀ p : ℕ, Real.log p * ∑' m : ℕ, fR m * (m.factorization p : ℝ) = G p := by
    intro p
    by_cases hp : p.Prime
    · rw [local_value hK hp]
      simp only [hG, hp, ↓reduceIte]
      ring
    · simp only [hG, hp, ↓reduceIte, Nat.factorization_eq_zero_of_not_prime _ hp]
      simp
  rw [tsum_congr hpt, ← tsum_mul_left]
  have hsupp : Function.support G ⊆ Set.range ((↑) : Nat.Primes → ℕ) := by
    intro p hp
    by_cases h : p.Prime
    · exact ⟨⟨p, h⟩, rfl⟩
    · exact absurd (by simp [hG, h]) hp
  rw [← (Subtype.val_injective : Function.Injective ((↑) : Nat.Primes → ℕ)).tsum_eq hsupp]
  refine tsum_congr fun p => ?_
  simp only [hG, p.prop, ↓reduceIte]

/-! ### The logarithmic derivative of `ζ` at `2` -/

private lemma vonMangoldt_div_sq_le (n : ℕ) :
    ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ArithmeticFunction.vonMangoldt n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
  have h2 := Real.log_le_rpow_div hn0.le (show (0 : ℝ) < 1 / 2 by norm_num)
  have e : (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) / (n : ℝ) ^ 2 = 2 * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [show (-(3 / 2 : ℝ)) = (1 / 2 : ℝ) - 2 by norm_num, Real.rpow_sub hn0, Real.rpow_two]
    ring
  calc _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) / (n : ℝ) ^ 2 := by
        gcongr
        linarith
    _ = _ := e

private lemma zeta_part :
    Summable (fun p : Nat.Primes => Real.log (p : ℕ) / (((p : ℕ) : ℝ) ^ 2 - 1)) ∧
    (deriv riemannZeta 2 / riemannZeta 2).re =
      -∑' p : Nat.Primes, Real.log (p : ℕ) / (((p : ℕ) : ℝ) ^ 2 - 1) := by
  set F : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2 with hF
  have hFnn : ∀ n, 0 ≤ F n :=
    fun n => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)
  have hFs : Summable F := Summable.of_nonneg_of_le hFnn vonMangoldt_div_sq_le
    ((Real.summable_nat_rpow.mpr (by norm_num)).mul_left 2)
  have hL : (deriv riemannZeta 2 / riemannZeta 2).re = -∑' n, F n := by
    have h := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
      (s := 2) (by norm_num)
    have h3 : LSeries (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) 2 =
        ((∑' n, F n : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum, LSeries]
      refine tsum_congr fun n => ?_
      rw [LSeries.term_def]
      rcases eq_or_ne n 0 with rfl | hn
      · simp [hF]
      · simp only [hn, ↓reduceIte, hF, Complex.cpow_ofNat]
        push_cast
        rfl
    have h2 : deriv riemannZeta 2 / riemannZeta 2 = -((∑' n, F n : ℝ) : ℂ) := by
      rw [← h3, h]
      ring
    rw [h2, Complex.neg_re, Complex.ofReal_re]
  set e : Nat.Primes × ℕ → ℕ := fun c => (c.1 : ℕ) ^ (c.2 + 1) with he
  have hinj : Function.Injective e := by
    rintro ⟨p, k⟩ ⟨q, l⟩ h
    obtain ⟨h1, h2⟩ := Nat.Prime.pow_inj p.prop q.prop h
    exact Prod.ext (Subtype.ext h1) h2
  have hsupp : Function.support F ⊆ Set.range e := by
    intro n hn
    have hΛ : ArithmeticFunction.vonMangoldt n ≠ 0 := fun h => hn (by simp [hF, h])
    obtain ⟨p, k, hp, hk, rfl⟩ :=
      (isPrimePow_nat_iff n).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
    refine ⟨(⟨p, hp⟩, k - 1), ?_⟩
    simp only [he]
    congr 1
    omega
  have hval : ∀ (p : Nat.Primes) (k : ℕ),
      F (e (p, k)) = Real.log (p : ℕ) * ((((p : ℕ) : ℝ) ^ 2)⁻¹ ^ k * (((p : ℕ) : ℝ) ^ 2)⁻¹) := by
    intro p k
    simp only [hF, he]
    rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero k),
      ArithmeticFunction.vonMangoldt_apply_prime p.prop]
    push_cast
    rw [div_eq_mul_inv, inv_pow]
    ring
  have hs2 : Summable (F ∘ e) := hFs.comp_injective hinj
  have hTot : ∑' n, F n = ∑' p : Nat.Primes, ∑' k : ℕ, F (e (p, k)) := by
    rw [← hinj.tsum_eq hsupp]
    exact hs2.tsum_prod
  have hinner : ∀ p : Nat.Primes,
      ∑' k : ℕ, F (e (p, k)) = Real.log (p : ℕ) / (((p : ℕ) : ℝ) ^ 2 - 1) := by
    intro p
    have hp1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.prop.one_lt
    have hp2 : (1 : ℝ) < ((p : ℕ) : ℝ) ^ 2 := by nlinarith
    have hr0 : 0 ≤ (((p : ℕ) : ℝ) ^ 2)⁻¹ := by positivity
    have hr1 : (((p : ℕ) : ℝ) ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp2
    simp only [hval]
    rw [tsum_mul_left, tsum_mul_right, tsum_geometric_of_lt_one hr0 hr1]
    have hne : ((p : ℕ) : ℝ) ^ 2 - 1 ≠ 0 := by linarith
    field_simp
  have hsumP : Summable fun p : Nat.Primes => ∑' k : ℕ, F (e (p, k)) :=
    ((summable_prod_of_nonneg (fun c => hFnn (e c))).mp hs2).2
  refine ⟨hsumP.congr hinner, ?_⟩
  rw [hL, hTot, tsum_congr hinner]

private lemma const_identity
    (hzs : Summable (fun p : Nat.Primes => Real.log (p : ℕ) / (((p : ℕ) : ℝ) ^ 2 - 1)))
    (hzeta : (deriv riemannZeta 2 / riemannZeta 2).re =
      -∑' p : Nat.Primes, Real.log (p : ℕ) / (((p : ℕ) : ℝ) ^ 2 - 1)) :
    6 * ∑' p : Nat.Primes, Real.log (p : ℕ) /
        ((((p : ℕ) : ℝ) - 1) * (((p : ℕ) : ℝ) + 1) * (((p : ℕ) : ℝ) + 2)) +
      2 * (deriv riemannZeta 2 / riemannZeta 2).re =
    -2 * ∑' p : Nat.Primes, Real.log (p : ℕ) / ((((p : ℕ) : ℝ) + 1) * (((p : ℕ) : ℝ) + 2)) := by
  have hp2 : ∀ p : Nat.Primes, (2 : ℝ) ≤ (p : ℕ) := fun p => by exact_mod_cast p.prop.two_le
  have hlog : ∀ p : Nat.Primes, 0 ≤ Real.log (p : ℕ) := fun p => Real.log_natCast_nonneg _
  have has : Summable (fun p : Nat.Primes => Real.log (p : ℕ) /
      ((((p : ℕ) : ℝ) - 1) * (((p : ℕ) : ℝ) + 1) * (((p : ℕ) : ℝ) + 2))) := by
    refine Summable.of_nonneg_of_le (fun p => div_nonneg (hlog p) ?_) (fun p => ?_) hzs
    · have := hp2 p
      exact (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)).le
    · have := hp2 p
      exact div_le_div_of_nonneg_left (hlog p) (by nlinarith) (by nlinarith)
  rw [hzeta, show ∀ a b : ℝ, 6 * a + 2 * -b = 6 * a - 2 * b by intro a b; ring,
    ← tsum_mul_left, ← tsum_mul_left, ← (has.mul_left 6).tsum_sub (hzs.mul_left 2),
    ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  have := hp2 p
  have h1 : ((p : ℕ) : ℝ) - 1 ≠ 0 := by linarith
  have h2 : ((p : ℕ) : ℝ) + 1 ≠ 0 := by linarith
  have h3 : ((p : ℕ) : ℝ) + 2 ≠ 0 := by linarith
  have h4 : ((p : ℕ) : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp
  ring

/-! ### Assembly -/

private lemma main_bound {K₀ : ℝ} (hK : RankinBound K₀) (hK0 : 0 < K₀) {x : ℝ} (hx : 64 ≤ x)
    {A G₂ B' : ℝ} (hA : ∑' m : ℕ, gFun m / m = A)
    (hG₂ : ∑' m : ℕ, gFun m * Real.log m / m = G₂) (hB' : G₂ = A * B') :
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((squareSplitDivisors n).card : ℝ) -
        (A * x * Real.log x + A * (2 * Real.eulerMascheroniConstant - 1 - B') * x)| ≤
      (Real.exp 1 * K₀ + Real.exp 2 * K₀ +
        |2 * Real.eulerMascheroniConstant - 1| * (Real.exp 1 * K₀) + 25 * (Real.exp 1 * K₀)) *
        (Real.sqrt x * Real.log x ^ 3) := by
  have hl := log_ge_four hx
  have hx0 : 0 < x := by linarith
  set N := ⌊x⌋₊ with hN
  set γ' := 2 * Real.eulerMascheroniConstant - 1 with hγ'
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hIcc : Finset.Icc 1 N = Finset.Ioc 0 N := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hS : ∑ n ∈ Finset.Icc 1 N, ((squareSplitDivisors n).card : ℝ) =
      ∑ m ∈ Finset.Ioc 0 N, gFun m * ∑ j ∈ Finset.Ioc 0 (N / m), dR j := by
    rw [hIcc, ← ArithmeticFunction.sum_Ioc_mul_eq_sum_sum, ← tauR_eq]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [tauR_apply (Finset.mem_Ioc.mp hn).1.ne']
  set E : ℕ → ℝ := fun m => ∑ j ∈ Finset.Ioc 0 (N / m), dR j -
    ((x / m) * Real.log (x / m) + γ' * (x / m)) with hE
  have hEb : ∀ m ∈ Finset.Ioc 0 N, |E m| ≤ 25 * (Real.sqrt x * (m : ℝ) ^ (-(1 / 2 : ℝ))) := by
    intro m hm
    have hm' := Finset.mem_Ioc.mp hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm'.1
    have hy : 1 ≤ x / m := by
      rw [le_div_iff₀ hm0, one_mul]
      exact (Nat.cast_le.mpr hm'.2).trans (Nat.floor_le hx0.le)
    have h := divisor_sum_bound hy
    rw [Nat.floor_div_natCast] at h
    have hsq : Real.sqrt (x / m) = Real.sqrt x * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_div hx0.le, Real.rpow_neg (Nat.cast_nonneg _), ← Real.sqrt_eq_rpow,
        div_eq_mul_inv]
    rw [hsq] at h
    exact h
  have hterm : ∀ m ∈ Finset.Ioc 0 N, gFun m * ∑ j ∈ Finset.Ioc 0 (N / m), dR j =
      x * Real.log x * (gFun m / m) - x * (gFun m * Real.log m / m) + γ' * x * (gFun m / m) +
        gFun m * E m := by
    intro m hm
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Finset.mem_Ioc.mp hm).1.ne'
    simp only [hE]
    rw [Real.log_div hx0.ne' hm0]
    field_simp
    ring
  rw [hS, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have hrange : ∀ F : ℕ → ℝ, F 0 = 0 →
      ∑ m ∈ Finset.range (N + 1), F m = ∑ m ∈ Finset.Ioc 0 N, F m := by
    intro F hF0
    have h : Finset.range (N + 1) = insert 0 (Finset.Ioc 0 N) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]
      omega
    rw [h, Finset.sum_insert (by simp), hF0, zero_add]
  set P₁ := ∑ m ∈ Finset.Ioc 0 N, gFun m / m with hP₁
  set P₂ := ∑ m ∈ Finset.Ioc 0 N, gFun m * Real.log m / m with hP₂
  have ht1 : |P₁ - A| * Real.sqrt x ≤ Real.exp 1 * K₀ * Real.log x := by
    have h := tail1 hK hx
    have hr := hrange (fun m => gFun m / m) (by simp)
    rw [hA, ← hN, hr, ← hP₁, abs_sub_comm, le_div_iff₀ hsx] at h
    exact h
  have ht2 : |P₂ - G₂| * Real.sqrt x ≤ Real.exp 2 * K₀ * Real.log x ^ 2 := by
    have h := tail2 hK hx
    have hr := hrange (fun m => gFun m * Real.log m / m) (by simp)
    rw [hG₂, ← hN, hr, ← hP₂, abs_sub_comm, le_div_iff₀ hsx] at h
    exact h
  have hgE : |∑ m ∈ Finset.Ioc 0 N, gFun m * E m| ≤
      25 * (Real.exp 1 * K₀) * (Real.sqrt x * Real.log x) := by
    calc _ ≤ ∑ m ∈ Finset.Ioc 0 N, |gFun m * E m| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Ioc 0 N, 25 * Real.sqrt x * (|gFun m| * (m : ℝ) ^ (-(1 / 2 : ℝ))) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [abs_mul]
          calc |gFun m| * |E m| ≤ |gFun m| * (25 * (Real.sqrt x * (m : ℝ) ^ (-(1 / 2 : ℝ)))) :=
                mul_le_mul_of_nonneg_left (hEb m hm) (abs_nonneg _)
            _ = _ := by ring
      _ = 25 * Real.sqrt x * ∑ m ∈ Finset.Ioc 0 N, |gFun m| * (m : ℝ) ^ (-(1 / 2 : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 25 * Real.sqrt x * (Real.exp 1 * K₀ * Real.log x) := by
          gcongr
          exact head3 hK hx
      _ = _ := by ring
  have hkey : x * Real.log x * P₁ - x * P₂ + γ' * x * P₁ + ∑ m ∈ Finset.Ioc 0 N, gFun m * E m -
      (A * x * Real.log x + A * (γ' - B') * x) =
      x * Real.log x * (P₁ - A) - x * (P₂ - G₂) + γ' * x * (P₁ - A) +
        ∑ m ∈ Finset.Ioc 0 N, gFun m * E m := by
    rw [hB']
    ring
  rw [hkey]
  set s := Real.sqrt x with hs
  set L := Real.log x with hL
  have hsx2 : s * s = x := Real.mul_self_sqrt hx0.le
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hLL : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
  have hLL' : L ≤ L ^ 3 := by nlinarith
  have hE1 : 0 < Real.exp 1 * K₀ := by positivity
  have hE2 : 0 < Real.exp 2 * K₀ := by positivity
  have ha : |x * L * (P₁ - A)| ≤ Real.exp 1 * K₀ * (s * L ^ 3) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc x * L * |P₁ - A| = s * L * (|P₁ - A| * s) := by rw [← hsx2]; ring
      _ ≤ s * L * (Real.exp 1 * K₀ * L) := by gcongr
      _ = Real.exp 1 * K₀ * (s * L ^ 2) := by ring
      _ ≤ _ := by gcongr
  have hb : |x * (P₂ - G₂)| ≤ Real.exp 2 * K₀ * (s * L ^ 3) := by
    rw [abs_mul, abs_of_nonneg hx0.le]
    calc x * |P₂ - G₂| = s * (|P₂ - G₂| * s) := by rw [← hsx2]; ring
      _ ≤ s * (Real.exp 2 * K₀ * L ^ 2) := by gcongr
      _ = Real.exp 2 * K₀ * (s * L ^ 2) := by ring
      _ ≤ _ := by gcongr
  have hc : |γ' * x * (P₁ - A)| ≤ |γ'| * (Real.exp 1 * K₀) * (s * L ^ 3) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hx0.le]
    calc |γ'| * x * |P₁ - A| = |γ'| * s * (|P₁ - A| * s) := by rw [← hsx2]; ring
      _ ≤ |γ'| * s * (Real.exp 1 * K₀ * L) := by gcongr
      _ = |γ'| * (Real.exp 1 * K₀) * (s * L) := by ring
      _ ≤ _ := by gcongr
  have hd : |∑ m ∈ Finset.Ioc 0 N, gFun m * E m| ≤ 25 * (Real.exp 1 * K₀) * (s * L ^ 3) := by
    calc _ ≤ 25 * (Real.exp 1 * K₀) * (s * L) := hgE
      _ ≤ _ := by gcongr
  calc _ ≤ |x * L * (P₁ - A) - x * (P₂ - G₂) + γ' * x * (P₁ - A)| +
        |∑ m ∈ Finset.Ioc 0 N, gFun m * E m| := abs_add_le _ _
    _ ≤ |x * L * (P₁ - A) - x * (P₂ - G₂)| + |γ' * x * (P₁ - A)| +
        |∑ m ∈ Finset.Ioc 0 N, gFun m * E m| := by gcongr; exact abs_add_le _ _
    _ ≤ |x * L * (P₁ - A)| + |x * (P₂ - G₂)| + |γ' * x * (P₁ - A)| +
        |∑ m ∈ Finset.Ioc 0 N, gFun m * E m| := by gcongr; exact abs_sub _ _
    _ ≤ _ := by nlinarith

end Helpers

/-- **Average order of the square-splitting divisor function.** Let $\tau^\star(n) = |A(n)|$ be
the number of elements of the square-splitting divisor set $A(n)$, let $\gamma$ be the
Euler–Mascheroni constant, and let $A_\tau = \prod_p (1 - 1/(p+1)^2)$ and
$B_\tau = 6 \sum_p \log p / ((p-1)(p+1)(p+2))$, where $p$ runs over the primes. Then, as the real
number $x$ tends to infinity,
$\sum_{1 \le n \le x} \tau^\star(n) - A_\tau x \log x - A_\tau (2\gamma - 1 - B_\tau - c) x$ is
$O(x^{1/2} (\log x)^3)$, where $c = 2\zeta'(2)/\zeta(2)$.

These constants are the ones forced by the Dirichlet series of $\tau^\star$: with
$H(s) = \prod_p (1 - 3p^{-2s} + 2p^{-3s})$, one has $A_\tau = \zeta(2)^2 H(1)$ and
$-B_\tau - 2\zeta'(2)/\zeta(2) = 4\zeta'(2)/\zeta(2) + H'(1)/H(1)$.

Source: Champak Talukdar and Helen K. Saikia, *A Square-Splitting
A-Convolution of Narkiewicz Type*, INTEGERS 26 (2026), Article A56, Theorem 10
(`integers-2026-A56-thm-10`). -/
public theorem squareSplitDivisorCount_sum_asymptotic :
    let Aτ : ℝ := ∏' p : Nat.Primes, (1 - 1 / (((p : ℕ) : ℝ) + 1) ^ 2)
    let Bτ : ℝ := 6 * ∑' p : Nat.Primes, Real.log (p : ℕ) /
      ((((p : ℕ) : ℝ) - 1) * (((p : ℕ) : ℝ) + 1) * (((p : ℕ) : ℝ) + 2))
    (fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((squareSplitDivisors n).card : ℝ) -
        (Aτ * x * Real.log x + Aτ * (2 * Real.eulerMascheroniConstant - 1 - Bτ -
          2 * (deriv riemannZeta 2 / riemannZeta 2).re) * x))
      =O[atTop] fun x => x ^ (1 / 2 : ℝ) * Real.log x ^ 3
    := by
  intro Aτ Bτ
  obtain ⟨K₀, hK0, hK⟩ := rankin
  obtain ⟨hzs, hzeta⟩ := zeta_part
  have hAτ : ∑' m : ℕ, gFun m / m = Aτ := tsum_fR hK
  have hB : Bτ + 2 * (deriv riemannZeta 2 / riemannZeta 2).re =
      -2 * ∑' p : Nat.Primes, Real.log (p : ℕ) / ((((p : ℕ) : ℝ) + 1) * (((p : ℕ) : ℝ) + 2)) :=
    const_identity hzs hzeta
  have hG₂ := tsum_log_formula hK
  have hG₂' : ∑' m : ℕ, gFun m * Real.log m / m =
      Aτ * (Bτ + 2 * (deriv riemannZeta 2 / riemannZeta 2).re) := by
    rw [hG₂, hB, ← hAτ]
    simp only [fR]
    ring
  refine Asymptotics.IsBigO.of_bound (Real.exp 1 * K₀ + Real.exp 2 * K₀ +
    |2 * Real.eulerMascheroniConstant - 1| * (Real.exp 1 * K₀) + 25 * (Real.exp 1 * K₀))
    (Filter.eventually_atTop.mpr ⟨64, fun x hx => ?_⟩)
  have hl := log_ge_four hx
  have hx0 : 0 < x := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← Real.sqrt_eq_rpow,
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg x) (pow_nonneg (by linarith) 3))]
  have h := main_bound hK hK0 hx hAτ hG₂' rfl
  rw [show 2 * Real.eulerMascheroniConstant - 1 - Bτ -
      2 * (deriv riemannZeta 2 / riemannZeta 2).re =
      2 * Real.eulerMascheroniConstant - 1 - (Bτ + 2 * (deriv riemannZeta 2 / riemannZeta 2).re)
      by ring]
  exact h

end

end MetaMathlibExt
