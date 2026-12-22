/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import MathlibExt.NumberTheory.CatalanOddMultipleHarmonicDivTsum
public import MathlibExt.NumberTheory.CentralBinomialBetaPartialFractions
public import MathlibExt.NumberTheory.HyperharmonicEulerCentralBinomial
public import MathlibExt.NumberTheory.HyperharmonicEulerSums
public import MathlibExt.NumberTheory.HyperharmonicEulerSumsCentralBinomOddHarmonicSubDivChooseHalfSqTsum

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import MathlibExt.Analysis.SpecialFunctions.Gamma.PolygammaOne

/-!
# Central binomial odd harmonic sums in the period algebra

* `MetaMathlibExt.centralBinom_oddMultipleHarmonic_div_choose_sum_mem_eulerSumPeriodAlgebra`
  gives convergence and period algebra membership for the binomially weighted sums.
-/

namespace MetaMathlibExt

@[expose] public section

open Real

section Helpers

open Finset Polynomial Filter
open scoped Topology

private noncomputable def harmonic (k n : ℕ) : ℂ :=
  generalizedHyperharmonic n k (1 / 2)

private def InPeriod (f : ℕ → ℂ) : Prop :=
  Summable f ∧ (∑' n, f n) ∈ eulerSumPeriodAlgebra

private lemma period_rat (q : ℚ) : (q : ℂ) ∈ eulerSumPeriodAlgebra :=
  eulerSumPeriodAlgebra.algebraMap_mem q

private lemma period_nat (a : ℕ) : (a : ℂ) ∈ eulerSumPeriodAlgebra :=
  eulerSumPeriodAlgebra.natCast_mem a

private lemma InPeriod.congr {f g : ℕ → ℂ} (hf : InPeriod f) (h : ∀ n, f n = g n) :
    InPeriod g := by
  exact ⟨hf.1.congr h, tsum_congr h ▸ hf.2⟩

private lemma InPeriod.mul {f : ℕ → ℂ} (hf : InPeriod f) {c : ℂ}
    (hc : c ∈ eulerSumPeriodAlgebra) : InPeriod (fun n => c * f n) := by
  refine ⟨hf.1.mul_left c, ?_⟩
  rw [tsum_mul_left]
  exact eulerSumPeriodAlgebra.mul_mem hc hf.2

private lemma InPeriod.add {f g : ℕ → ℂ} (hf : InPeriod f) (hg : InPeriod g) :
    InPeriod (fun n => f n + g n) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  rw [hf.1.tsum_add hg.1]
  exact eulerSumPeriodAlgebra.add_mem hf.2 hg.2

private lemma InPeriod.sub {f g : ℕ → ℂ} (hf : InPeriod f) (hg : InPeriod g) :
    InPeriod (fun n => f n - g n) := by
  refine ⟨hf.1.sub hg.1, ?_⟩
  rw [hf.1.tsum_sub hg.1]
  exact eulerSumPeriodAlgebra.sub_mem hf.2 hg.2

private lemma period_int_sub_inv (a b : ℤ) : ((b : ℂ) - a)⁻¹ ∈ eulerSumPeriodAlgebra := by
  simpa only [Rat.cast_inv, Rat.cast_sub, Rat.cast_intCast] using
    period_rat (((b : ℚ) - a)⁻¹)

-- Adding a simple pole reduces the original multiplicity by one when the shifts differ.
private lemma period_two_poles (f : ℕ → ℂ) (a b : ℤ)
    (ha : ∀ n : ℕ, (n : ℂ) + a = 0 → f n = 0)
    (hb : ∀ n : ℕ, (n : ℂ) + b = 0 → f n = 0)
    (h : ∀ p : ℕ, 0 < p → InPeriod (fun n => f n / ((n : ℂ) + a) ^ p))
    (hb₁ : InPeriod (fun n => f n / ((n : ℂ) + b))) (p : ℕ) :
    InPeriod (fun n => f n / (((n : ℂ) + a) ^ p * ((n : ℂ) + b))) := by
  by_cases he : a = b
  · subst b
    simpa only [pow_succ] using h (p + 1) (by omega)
  induction p with
  | zero => simpa using hb₁
  | succ p ih =>
    refine (((h (p + 1) (by omega)).sub ih).mul (period_int_sub_inv a b)).congr ?_
    intro n
    by_cases hna : (n : ℂ) + a = 0
    · simp [ha n hna]
    by_cases hnb : (n : ℂ) + b = 0
    · simp [hb n hnb]
    have hab : (b : ℂ) - a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm he)
    rw [pow_succ]
    field_simp
    ring

private lemma harmonic_eq_coeff (n k : ℕ) (r : ℂ) :
    generalizedHyperharmonic n k r =
      (∏ j ∈ range n, (X + C (r + j))).coeff k / n.factorial := by
  unfold generalizedHyperharmonic
  split_ifs with h
  · rw [Finset.prod_X_add_C_coeff _ _ (by simpa using h), card_range]
  · rw [coeff_eq_zero_of_natDegree_lt, zero_div]
    apply lt_of_le_of_lt _ (Nat.lt_of_not_le h)
    calc
      _ ≤ ∑ j ∈ range n, (X + C (r + j)).natDegree := natDegree_prod_le _ _
      _ = n := by simp only [Polynomial.natDegree_X_add_C, sum_const, card_range,
          smul_eq_mul, mul_one]

private lemma harmonic_succ (k n : ℕ) :
    harmonic k (n + 1) =
      (((n : ℂ) + 1 / 2) * harmonic k n +
        (if k = 0 then 0 else harmonic (k - 1) n)) / ((n : ℂ) + 1) := by
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  cases k with
  | zero =>
    simp only [harmonic, harmonic_eq_coeff, prod_range_succ, mul_add, coeff_add,
      coeff_mul_X_zero, coeff_mul_C, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      ↓reduceIte, add_zero, zero_add]
    field_simp
    ring
  | succ k =>
    simp only [harmonic, harmonic_eq_coeff, prod_range_succ, mul_add, coeff_add,
      coeff_mul_X, coeff_mul_C, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    field_simp
    ring

private lemma harmonic_zero_at_pole (k : ℕ) (a : ℤ) (ha : -(k : ℤ) < a) (n : ℕ)
    (hn : (n : ℂ) + a = 0) : harmonic k n = 0 := by
  have hz : (n : ℤ) + a = 0 := by exact_mod_cast hn
  exact generalizedHyperharmonic_of_lt (by omega) _

private lemma moment_summable (k p : ℕ) (hp : 0 < p) (a : ℤ) (ha : -(k : ℤ) < a) :
    Summable (fun n : ℕ => harmonic k n / ((n : ℂ) + a) ^ p) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have ha' : (1 - (a : ℂ)).re < (k : ℝ) + 1 := by
    simp only [Complex.sub_re, Complex.one_re, Complex.intCast_re]
    have : -(k : ℝ) < (a : ℝ) := by exact_mod_cast ha
    linarith
  obtain ⟨hs, _, _⟩ := hyperharmonicEulerSum_duality k q (1 / 2) (1 - a)
    (by
      have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg _
      norm_num [Complex.div_re]
      linarith) ha'
  apply (summable_nat_add_iff k).mp
  simpa only [harmonic, sub_sub_cancel, ← Int.natCast_succ, zpow_natCast] using hs

-- Shifting the summation index raises the denominator shift and can lower the depth by one.
private lemma period_moment_of_pos_shift
    (hpos : ∀ (k p : ℕ), 0 < p → ∀ a : ℤ, 0 < a →
      InPeriod (fun n => harmonic k n / ((n : ℂ) + a) ^ p))
    (k : ℕ) : ∀ (a : ℤ), -(k : ℤ) < a → ∀ p : ℕ, 0 < p →
      InPeriod (fun n => harmonic k n / ((n : ℂ) + a) ^ p) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    suffices H : ∀ d : ℕ, ∀ a : ℤ, (1 - a).toNat = d → -(k : ℤ) < a →
        ∀ p : ℕ, 0 < p → InPeriod (fun n => harmonic k n / ((n : ℂ) + a) ^ p) by
      intro a ha p hp
      exact H _ a rfl ha p hp
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ihd =>
      intro a hd ha p hp
      by_cases ha₀ : 0 < a
      · exact hpos k p hp a ha₀
      have hk : 0 < k := by omega
      have hb : -(k : ℤ) < a + 1 := by omega
      have hb' : -((k - 1 : ℕ) : ℤ) < a + 1 := by omega
      have hd' : (1 - (a + 1)).toNat < d := by omega
      have H := ihd _ hd' (a + 1) rfl hb
      have H' := ih (k - 1) (by omega) (a + 1) hb'
      have h1k : -(k : ℤ) < 1 := by omega
      have h1k' : -((k - 1 : ℕ) : ℤ) < 1 := by omega
      have hM := period_two_poles (harmonic k) (a + 1) 1
        (harmonic_zero_at_pole k _ hb) (harmonic_zero_at_pole k _ h1k) H
        (by simpa using hpos k 1 (by omega) 1 (by omega)) p
      have hM' := period_two_poles (harmonic (k - 1)) (a + 1) 1
        (harmonic_zero_at_pole (k - 1) _ hb') (harmonic_zero_at_pole (k - 1) _ h1k') H'
        (by simpa using hpos (k - 1) 1 (by omega) 1 (by omega)) p
      have hh : (1 / 2 : ℂ) ∈ eulerSumPeriodAlgebra := by
        simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using period_rat (1 / 2)
      have ht : InPeriod (fun n => harmonic k (n + 1) / (((n + 1 : ℕ) : ℂ) + a) ^ p) := by
        refine (((H p hp).sub (hM.mul hh)).add hM').congr ?_
        intro n
        have he : ((n : ℂ) + (↑(a + 1) : ℂ)) = ((n + 1 : ℕ) : ℂ) + a := by
          push_cast
          ring
        rw [harmonic_succ, ite_eq_right hk.ne', he]
        push_cast
        by_cases hz : ((n : ℂ) + 1 + a) = 0
        · simp [hz, hp.ne']
        have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        field_simp
        ring
      have hs := moment_summable k p hp a ha
      refine ⟨hs, ?_⟩
      rw [hs.tsum_eq_zero_add, harmonic, generalizedHyperharmonic_of_lt hk, zero_div, zero_add]
      exact ht.2

private noncomputable def chooseWeight (m n : ℕ) : ℂ :=
  ∏ i ∈ range m, ((n : ℂ) + 1 + i)⁻¹

private lemma period_chooseWeight
    (hmoment : ∀ (k : ℕ) (a : ℤ), -(k : ℤ) < a → ∀ p : ℕ, 0 < p →
      InPeriod (fun n => harmonic k n / ((n : ℂ) + a) ^ p))
    (k m : ℕ) (a : ℤ) (ha : -(k : ℤ) < a) (p : ℕ) (hp : 0 < p) :
    InPeriod (fun n => (harmonic k n * chooseWeight m n) / ((n : ℂ) + a) ^ p) := by
  induction m generalizing a p with
  | zero => simpa [chooseWeight] using hmoment k a ha p hp
  | succ m ih =>
    let b : ℤ := (m : ℤ) + 1
    have hb : -(k : ℤ) < b := by dsimp [b]; omega
    let f : ℕ → ℂ := fun n => harmonic k n * chooseWeight m n
    have hf (z : ℤ) (hz : -(k : ℤ) < z) (n : ℕ) (hn : (n : ℂ) + z = 0) :
        f n = 0 := by simp [f, harmonic_zero_at_pole k z hz n hn]
    have h := period_two_poles f a b (hf a ha) (hf b hb) (ih a ha)
      (by simpa using ih b hb 1 (by omega)) p
    refine h.congr fun n => ?_
    rw [chooseWeight, prod_range_succ]
    have he : ((n : ℂ) + (b : ℂ)) = (n : ℂ) + 1 + m := by
      simp [b]
      ring
    rw [he, div_mul_eq_div_div_swap, div_eq_mul_inv _ ((n : ℂ) + 1 + m), mul_assoc]
    rfl

private lemma factorial_mul_chooseWeight (m n : ℕ) :
    (m.factorial : ℂ) * chooseWeight m n = ((n + m).choose m : ℂ)⁻¹ := by
  have hp : (∏ i ∈ range m, ((n : ℂ) + 1 + i)) =
      ((n + 1).ascFactorial m : ℂ) := by
    rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
    simp only [Nat.cast_add, Nat.cast_one]
  rw [chooseWeight, prod_inv_distrib, hp, Nat.ascFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, mul_inv_rev, mul_left_comm,
    mul_inv_cancel₀ (by exact_mod_cast m.factorial_ne_zero), mul_one]

private lemma period_nat_inv (n : ℕ) : (n : ℂ)⁻¹ ∈ eulerSumPeriodAlgebra := by
  simpa only [Rat.cast_inv, Rat.cast_natCast] using period_rat (n : ℚ)⁻¹

private lemma period_zeta (n : ℕ) (hn : 1 < n) :
    riemannZeta (n : ℂ) ∈ eulerSumPeriodAlgebra := by
  by_cases h : Even n
  · obtain ⟨j, rfl⟩ := h
    rw [← two_mul, Nat.cast_mul, Nat.cast_two, riemannZeta_two_mul_nat (by omega)]
    rw [div_eq_mul_inv, pow_mul]
    apply eulerSumPeriodAlgebra.mul_mem _ (period_nat_inv _)
    apply eulerSumPeriodAlgebra.mul_mem _ (period_rat _)
    apply eulerSumPeriodAlgebra.mul_mem
    · apply eulerSumPeriodAlgebra.mul_mem
      · exact eulerSumPeriodAlgebra.pow_mem (eulerSumPeriodAlgebra.neg_mem
          eulerSumPeriodAlgebra.one_mem) _
      · exact eulerSumPeriodAlgebra.pow_mem (period_nat 2) _
    · exact eulerSumPeriodAlgebra.pow_mem generators_mem_eulerSumPeriodAlgebra.2.1 _
  · have hz : n = 2 * ((n - 3) / 2) + 3 := by
      have hn' := Nat.not_even_iff_odd.mp h
      obtain ⟨j, hj⟩ := hn'
      omega
    rw [hz]
    push_cast
    exact generators_mem_eulerSumPeriodAlgebra.2.2 _

private lemma iteratedDeriv_affine (f : ℂ → ℂ) (a c : ℂ) (n : ℕ) :
    iteratedDeriv n (fun z => f (a + c * z)) =
      fun z => c ^ n * iteratedDeriv n f (a + c * z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    ext z
    rw [deriv_const_mul_field]
    have hd := deriv_comp_mul_left c (fun w => iteratedDeriv n f (a + w)) z
    rw [deriv_comp_const_add] at hd
    rw [hd, ← iteratedDeriv_succ, smul_eq_mul, pow_succ, mul_assoc]

private lemma period_polygamma (n : ℕ) (hn : 1 ≤ n) :
    iteratedDeriv n Complex.digamma 1 ∈ eulerSumPeriodAlgebra ∧
      iteratedDeriv n Complex.digamma (1 / 2) ∈ eulerSumPeriodAlgebra := by
  have hc : (-1 : ℂ) ^ (n + 1) * n.factorial ∈ eulerSumPeriodAlgebra :=
    eulerSumPeriodAlgebra.mul_mem
      (eulerSumPeriodAlgebra.pow_mem (eulerSumPeriodAlgebra.neg_mem
        eulerSumPeriodAlgebra.one_mem) _) (period_nat _)
  have hz := period_zeta (n + 1) (by omega)
  constructor
  · rw [Complex.iteratedDeriv_digamma_one hn, ← Nat.cast_one, ← Nat.cast_add]
    simpa only [Nat.cast_one] using eulerSumPeriodAlgebra.mul_mem hc hz
  · rw [Complex.iteratedDeriv_digamma hn (by norm_num [Complex.div_re]),
      (hasSum_one_div_nat_add_half_pow (n + 1) (by omega)).tsum_eq]
    exact eulerSumPeriodAlgebra.mul_mem hc (eulerSumPeriodAlgebra.mul_mem
      (eulerSumPeriodAlgebra.sub_mem (eulerSumPeriodAlgebra.pow_mem (period_nat 2) _)
        eulerSumPeriodAlgebra.one_mem) hz)

private def PeriodJet (f : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ f 0 ∧ ∀ n, iteratedDeriv n f 0 ∈ eulerSumPeriodAlgebra

private lemma PeriodJet.congr {f g : ℂ → ℂ} (h : PeriodJet f) (he : f =ᶠ[𝓝 0] g) :
    PeriodJet g :=
  ⟨h.1.congr he, fun n => (he.iteratedDeriv_eq n) ▸ h.2 n⟩

private lemma PeriodJet.mul {f g : ℂ → ℂ} (hf : PeriodJet f) (hg : PeriodJet g) :
    PeriodJet (fun z => f z * g z) := by
  refine ⟨hf.1.mul hg.1, fun n => ?_⟩
  rw [iteratedDeriv_fun_mul hf.1.contDiffAt hg.1.contDiffAt]
  exact eulerSumPeriodAlgebra.sum_mem fun j _ =>
    eulerSumPeriodAlgebra.mul_mem
      (eulerSumPeriodAlgebra.mul_mem (period_nat _) (hf.2 j)) (hg.2 (n - j))

private lemma PeriodJet.of_deriv_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : PeriodJet g)
    (h0 : f 0 ∈ eulerSumPeriodAlgebra)
    (he : deriv f =ᶠ[𝓝 0] fun z => g z * f z) : PeriodJet f := by
  refine ⟨hf, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa using h0
    | succ n =>
      rw [iteratedDeriv_succ', he.iteratedDeriv_eq n,
        iteratedDeriv_fun_mul hg.1.contDiffAt hf.contDiffAt]
      exact eulerSumPeriodAlgebra.sum_mem fun j _ =>
        eulerSumPeriodAlgebra.mul_mem
          (eulerSumPeriodAlgebra.mul_mem (period_nat _) (hg.2 j)) (ih _ (by omega))

private lemma affine_analytic (a c : ℂ) : AnalyticAt ℂ (fun z => a + c * z) 0 := by
  fun_prop

private lemma affine_psi_analytic {a : ℂ} (ha : 0 < a.re) (c : ℂ) :
    AnalyticAt ℂ (fun z => Complex.digamma (a + c * z)) 0 := by
  have h : AnalyticAt ℂ Complex.digamma (a + c * 0) := by
    simpa using Complex.analyticAt_digamma a (fun m he => by
      have hz := congrArg Complex.re he
      simp only [Complex.neg_re, Complex.natCast_re] at hz
      linarith [Nat.cast_nonneg (α := ℝ) m])
  exact h.comp (f := fun z => a + c * z) (affine_analytic a c)

private lemma affine_Gamma_analytic {a : ℂ} (ha : 0 < a.re) (c : ℂ) :
    AnalyticAt ℂ (fun z => Complex.Gamma (a + c * z)) 0 := by
  have h : AnalyticAt ℂ Complex.Gamma (a + c * 0) := by
    simpa using Complex.analyticAt_Gamma a (fun m he => by
      have hz := congrArg Complex.re he
      simp only [Complex.neg_re, Complex.natCast_re] at hz
      linarith [Nat.cast_nonneg (α := ℝ) m])
  exact h.comp (f := fun z => a + c * z) (affine_analytic a c)

private lemma hasDerivAt_affine_Gamma (a c z : ℂ) (h : 0 < (a + c * z).re) :
    HasDerivAt (fun w => Complex.Gamma (a + c * w))
      ((c * Complex.digamma (a + c * z)) * Complex.Gamma (a + c * z)) z := by
  have hd := (Complex.differentiableAt_Gamma (a + c * z) (fun m he => by
    have hz := congrArg Complex.re he
    simp only [Complex.neg_re, Complex.natCast_re] at hz
    linarith [Nat.cast_nonneg (α := ℝ) m])).hasDerivAt
  have hd' : HasDerivAt (fun w => Complex.Gamma (a + c * w))
      (deriv Complex.Gamma (a + c * z) * c) z := by
    simpa only [Function.comp_def, mul_one] using
      hd.comp z (((hasDerivAt_id' z).const_mul c).const_add a)
  convert hd' using 1
  rw [Complex.digamma_def, logDeriv_apply]
  field_simp [Complex.Gamma_ne_zero_of_re_pos h]

-- The Gamma recurrence separates the rational factor of the beta function at shift one.
private noncomputable def betaCore (v : ℕ) (z : ℂ) : ℂ :=
  Complex.Gamma (1 + -(v : ℂ) * z) * Complex.Gamma (1 / 2 + (-1) * z) /
    Complex.Gamma (1 / 2 + (-(v : ℂ) - 1) * z)

-- Logarithmic differentiation cancels Euler's constant and leaves polygamma values.
private lemma betaCore_jet (v : ℕ) : PeriodJet (betaCore v) := by
  let c : ℂ := -(v : ℂ)
  let G (a b : ℂ) (z : ℂ) := Complex.digamma (a + b * z)
  let g (z : ℂ) := c * G 1 c z + (-1) * G (1 / 2) (-1) z -
    (c - 1) * G (1 / 2) (c - 1) z
  have h1 : 0 < (1 : ℂ).re := by norm_num
  have hh : 0 < (1 / 2 : ℂ).re := by norm_num [Complex.div_re]
  have hG1 := affine_psi_analytic h1 c
  have hG2 := affine_psi_analytic hh (-1)
  have hG3 := affine_psi_analytic hh (c - 1)
  have hg₀ : AnalyticAt ℂ g 0 :=
    ((analyticAt_const.mul hG1).add (analyticAt_const.mul hG2)).sub
      (analyticAt_const.mul hG3)
  have hc : c ∈ eulerSumPeriodAlgebra := eulerSumPeriodAlgebra.neg_mem (period_nat v)
  have hm : (-1 : ℂ) ∈ eulerSumPeriodAlgebra :=
    eulerSumPeriodAlgebra.neg_mem eulerSumPeriodAlgebra.one_mem
  have hc' : c - 1 ∈ eulerSumPeriodAlgebra :=
    eulerSumPeriodAlgebra.sub_mem hc eulerSumPeriodAlgebra.one_mem
  have hg : PeriodJet g := by
    refine ⟨hg₀, fun n => ?_⟩
    by_cases hn : n = 0
    · subst n
      have he : g 0 = (2 : ℂ) * c * (Real.log 2 : ℂ) := by
        simp only [g, G, mul_zero, add_zero, Complex.digamma_one, Complex.digamma_one_half]
        rw [Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
        push_cast
        ring
      rw [iteratedDeriv_zero, he]
      exact eulerSumPeriodAlgebra.mul_mem (eulerSumPeriodAlgebra.mul_mem (period_nat 2) hc)
        generators_mem_eulerSumPeriodAlgebra.1
    have he (a b : ℂ) : iteratedDeriv n (G a b) 0 =
        b ^ n * iteratedDeriv n Complex.digamma a := by
      simp [G, iteratedDeriv_affine]
    obtain ⟨hpn1, hpnh⟩ := period_polygamma n (by omega)
    dsimp only [g]
    have hA : AnalyticAt ℂ (fun z => c * G 1 c z) 0 := analyticAt_const.mul hG1
    have hB : AnalyticAt ℂ (fun z => (-1) * G (1 / 2) (-1) z) 0 := analyticAt_const.mul hG2
    have hC : AnalyticAt ℂ (fun z => (c - 1) * G (1 / 2) (c - 1) z) 0 :=
      analyticAt_const.mul hG3
    have hAB : AnalyticAt ℂ (fun z => c * G 1 c z + (-1) * G (1 / 2) (-1) z) 0 :=
      hA.add hB
    rw [iteratedDeriv_fun_sub hAB.contDiffAt hC.contDiffAt,
      iteratedDeriv_fun_add hA.contDiffAt hB.contDiffAt]
    simp only [iteratedDeriv_const_mul_field, he]
    exact eulerSumPeriodAlgebra.sub_mem
      (eulerSumPeriodAlgebra.add_mem
        (eulerSumPeriodAlgebra.mul_mem hc
          (eulerSumPeriodAlgebra.mul_mem (eulerSumPeriodAlgebra.pow_mem hc _) hpn1))
        (eulerSumPeriodAlgebra.mul_mem hm
          (eulerSumPeriodAlgebra.mul_mem (eulerSumPeriodAlgebra.pow_mem hm _) hpnh)))
      (eulerSumPeriodAlgebra.mul_mem hc'
        (eulerSumPeriodAlgebra.mul_mem (eulerSumPeriodAlgebra.pow_mem hc' _) hpnh))
  have hnz := Complex.Gamma_ne_zero_of_re_pos hh
  apply PeriodJet.of_deriv_mul (f := betaCore v)
    (((affine_Gamma_analytic h1 c).mul (affine_Gamma_analytic hh (-1))).div
      (affine_Gamma_analytic hh (c - 1)) (by simpa using hnz)) hg
  · simp only [betaCore, mul_zero, add_zero, Complex.Gamma_one, one_mul, div_self hnz]
    exact eulerSumPeriodAlgebra.one_mem
  · have hnear (a b : ℂ) (ha : 0 < a.re) :
        ∀ᶠ z in 𝓝 (0 : ℂ), 0 < (a + b * z).re :=
      (isOpen_lt continuous_const (Complex.continuous_re.comp (by fun_prop))).mem_nhds
        (by simpa using ha)
    filter_upwards [hnear 1 c h1, hnear (1 / 2) (-1) hh, hnear (1 / 2) (c - 1) hh]
      with z hz₁ hz₂ hz₃
    have hz := Complex.Gamma_ne_zero_of_re_pos hz₃
    have hd : HasDerivAt (betaCore v) _ z :=
      ((hasDerivAt_affine_Gamma 1 c z hz₁).mul
        (hasDerivAt_affine_Gamma (1 / 2) (-1) z hz₂)).div
        (hasDerivAt_affine_Gamma (1 / 2) (c - 1) z hz₃) hz
    rw [hd.deriv]
    dsimp only [betaCore, g, G, c, Pi.mul_apply, Pi.div_apply] at *
    field_simp

private lemma generalized_zero_product (r : ℂ) (n : ℕ) :
    generalizedHyperharmonic n 0 r = (∏ i ∈ range n, (r + i)) / n.factorial := by
  have hn := powersetCard_self (range n)
  rw [card_range] at hn
  simp [generalizedHyperharmonic, hn]

private lemma generalized_zero_multichoose (r : ℂ) (n : ℕ) :
    generalizedHyperharmonic n 0 r = Ring.multichoose r n := by
  have hprod : (ascPochhammer ℕ n).smeval r = ∏ i ∈ range n, (r + i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ascPochhammer_succ_right, Polynomial.smeval_mul, ih, prod_range_succ]
      simp [Polynomial.smeval_add, Polynomial.smeval_X, Polynomial.smeval_natCast]
  rw [generalized_zero_product, ← hprod, ← Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
    nsmul_eq_mul, mul_div_cancel_left₀ _ (by exact_mod_cast n.factorial_ne_zero)]

private lemma generalized_zero_summable (r a : ℂ) (hr : r.re < 1) (ha : 0 < a.re) :
    Summable (fun n : ℕ => generalizedHyperharmonic n 0 r / ((n : ℂ) + a)) := by
  obtain ⟨hs, _, _⟩ := hyperharmonicEulerSum_duality 0 0 r (1 - a)
    (by simpa using hr) (by simpa using ha)
  simpa using hs

private lemma generalized_zero_bound (r : ℂ) (n : ℕ) :
    ‖generalizedHyperharmonic n 0 r‖ ≤ (generalizedHyperharmonic n 0 (‖r‖ : ℂ)).re := by
  have he : generalizedHyperharmonic n 0 (‖r‖ : ℂ) =
      ((∏ i ∈ range n, (‖r‖ + (i : ℝ))) / n.factorial : ℝ) := by
    rw [generalized_zero_product]
    push_cast
    rfl
  rw [he, Complex.ofReal_re, generalized_zero_product, norm_div, Complex.norm_natCast,
    norm_prod]
  exact div_le_div_of_nonneg_right
    (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => by
      simpa only [Complex.norm_natCast] using norm_add_le r (i : ℂ))) (by positivity)

open MeasureTheory Set in
private lemma pochhammer_hasSum_beta (r a : ℂ) (hr : ‖r‖ < 1) (ha : 0 < a.re) :
    HasSum (fun n : ℕ => generalizedHyperharmonic n 0 r / ((n : ℂ) + a))
      (Complex.Gamma a * Complex.Gamma (1 - r) / Complex.Gamma (a + (1 - r))) := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  let F (n : ℕ) (t : ℝ) :=
    generalizedHyperharmonic n 0 r * (t : ℂ) ^ ((n : ℂ) + a - 1)
  have hpos (n : ℕ) : 0 < ((n : ℂ) + a).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    positivity
  have hF (n : ℕ) : Integrable (F n) μ := by
    apply Integrable.const_mul _ _
    have h := intervalIntegral.intervalIntegrable_cpow' (a := (0 : ℝ)) (b := 1)
      (r := (n : ℂ) + a - 1) (by simp only [Complex.sub_re, Complex.one_re]; linarith [hpos n])
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
      IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc] at h
    exact h
  have hnorm (n : ℕ) : ∫ t, ‖F n t‖ ∂μ =
      ‖generalizedHyperharmonic n 0 r‖ / ((n : ℝ) + a.re) := by
    have ht : ∀ᵐ t ∂μ, ‖F n t‖ =
        ‖generalizedHyperharmonic n 0 r‖ * t ^ ((n : ℝ) + a.re - 1) := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
      simp [F, Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
    have hn : 0 < (n : ℝ) + a.re := by positivity
    rw [integral_congr_ae ht, integral_const_mul]
    dsimp only [μ]
    rw [restrict_Ioo_eq_restrict_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith : -1 < (n : ℝ) + a.re - 1)),
      sub_add_cancel, Real.one_rpow, Real.zero_rpow hn.ne', sub_zero, mul_one_div]
  have hs : Summable (fun n : ℕ => ∫ t, ‖F n t‖ ∂μ) := by
    have hmajor := (Complex.reCLM.summable
      (generalized_zero_summable (‖r‖ : ℂ) (a.re : ℂ) (by simpa using hr) (by simpa using ha)))
    have hmajor' : Summable (fun n : ℕ =>
        (generalizedHyperharmonic n 0 (‖r‖ : ℂ)).re / ((n : ℝ) + a.re)) := by
      convert hmajor using 1
      ext n
      rw [Complex.reCLM_apply, ← Complex.ofReal_natCast, ← Complex.ofReal_add,
        Complex.div_ofReal_re]
    rw [show (fun n : ℕ => ∫ t, ‖F n t‖ ∂μ) = _ from funext hnorm]
    exact Summable.of_nonneg_of_le (fun n => by positivity)
      (fun n => div_le_div_of_nonneg_right (generalized_zero_bound r n) (by positivity)) hmajor'
  have hbin : ∀ᵐ t ∂μ, (∑' n, F n t) =
      (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (-r) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    have hball : (t : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by
      rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, dist_zero_right,
        Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      exact ht.2
    have h := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero r).hasSum hball
    have he : HasSum (fun n : ℕ => generalizedHyperharmonic n 0 r * (t : ℂ) ^ n)
        ((1 - (t : ℂ)) ^ (-r)) := by
      rw [Complex.cpow_neg, ← one_div]
      refine (zero_add (t : ℂ) ▸ h).congr_fun fun n => ?_
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
        generalized_zero_multichoose, Ring.multichoose_eq]
    apply ((he.mul_left ((t : ℂ) ^ (a - 1))).congr_fun (fun n => ?_)).tsum_eq
    dsimp only [F]
    rw [show (n : ℂ) + a - 1 = (a - 1) + n by ring, Complex.cpow_add _ _
      (by exact_mod_cast ht.1.ne'), Complex.cpow_natCast]
    ring
  have h := hasSum_integral_of_summable_integral_norm hF hs
  have hr' : 0 < (1 - r).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith [Complex.re_le_norm r]
  rw [integral_congr_ae hbin] at h
  dsimp only [μ] at h
  rw [restrict_Ioo_eq_restrict_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    show (-r : ℂ) = (1 - r) - 1 by ring, ← Complex.betaIntegral,
    Complex.betaIntegral_eq_Gamma_mul_div a (1 - r) ha hr'] at h
  refine h.congr_fun fun n => ?_
  have hn : (n : ℂ) + a ≠ 0 := by
    intro e
    have := hpos n
    rw [e, Complex.zero_re] at this
    exact (lt_irrefl _ this)
  dsimp only [F, μ]
  rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
    integral_cpow (Or.inl (by simp only [Complex.sub_re, Complex.one_re]; linarith [hpos n])),
    sub_add_cancel, Complex.ofReal_one, Complex.one_cpow, Complex.ofReal_zero,
    Complex.zero_cpow hn, sub_zero, mul_one_div]

private lemma harmonic_nonneg (k n : ℕ) :
    0 ≤ oddMultipleHarmonic k n := by
  unfold oddMultipleHarmonic
  apply sum_nonneg
  intro s hs
  apply prod_nonneg
  intro i hi
  have hi' := (mem_Icc.mp ((mem_powersetCard.mp hs).1 hi)).1
  have : (1 : ℝ) ≤ i := by exact_mod_cast hi'
  exact inv_nonneg.mpr (by linarith)

private lemma harmonic_eq_norm (k n : ℕ) : (‖harmonic k n‖ : ℂ) = harmonic k n := by
  let x : ℝ := ((2 * n).choose n : ℝ) / 4 ^ n * oddMultipleHarmonic k n
  have he : (x : ℂ) = harmonic k n := by
    simpa [x, harmonic] using (generalizedHyperharmonic_half_eq k n).symm
  rw [← he, Complex.norm_real, Real.norm_of_nonneg (by dsimp [x]; positivity [harmonic_nonneg k n])]

private lemma pochhammer_hasSum (z : ℂ) (n : ℕ) :
    HasSum (fun k : ℕ => harmonic k n * z ^ k) (generalizedHyperharmonic n 0 (1 / 2 + z)) := by
  let P : ℂ[X] := ∏ i ∈ range n, ((X : ℂ[X]) + C (1 / 2 + (i : ℂ)))
  have h : HasSum (fun k : ℕ => harmonic k n * z ^ k)
      (∑ k ∈ range (n + 1), harmonic k n * z ^ k) :=
    hasSum_sum_of_ne_finset_zero (fun k hk => by
      have hkn : n < k := by simpa using hk
      simp [harmonic, generalizedHyperharmonic_of_lt hkn])
  have hdeg : P.natDegree < n + 1 := by
    apply Nat.lt_succ_of_le
    calc
      _ ≤ ∑ i ∈ range n, (X + C ((1 / 2 : ℂ) + i)).natDegree := natDegree_prod_le _ _
      _ = n := by simp only [Polynomial.natDegree_X_add_C, sum_const, card_range,
          smul_eq_mul, mul_one]
  convert h using 1
  rw [generalized_zero_product]
  have he (k : ℕ) : harmonic k n = P.coeff k / n.factorial := harmonic_eq_coeff n k _
  simp only [he, div_mul_eq_mul_div]
  rw [← sum_div, ← P.eval_eq_sum_range' hdeg]
  congr 1
  simp only [P, eval_prod, eval_add, eval_X, eval_C]
  apply prod_congr rfl
  intro i _
  ring

private lemma geometric_hasSum (v a n : ℕ) (z : ℂ)
    (h : ‖(v : ℂ) * z / ((n : ℂ) + a)‖ < 1) (ha : 0 < a) :
    HasSum (fun j : ℕ => (v : ℂ) ^ j / ((n : ℂ) + a) ^ (j + 1) * z ^ j)
      (((n : ℂ) + a - (v : ℂ) * z)⁻¹) := by
  have hn : (n : ℂ) + a ≠ 0 := by exact_mod_cast (show n + a ≠ 0 by omega)
  have hn' : (n : ℂ) + a - (v : ℂ) * z ≠ 0 := by
    intro he
    have he' := sub_eq_zero.mp he
    rw [← he', div_self hn, norm_one] at h
    exact (lt_irrefl _ h)
  have he : ((n : ℂ) + a)⁻¹ * (1 - (v : ℂ) * z / ((n : ℂ) + a))⁻¹ =
      ((n : ℂ) + a - (v : ℂ) * z)⁻¹ := by
    rw [show 1 - (v : ℂ) * z / ((n : ℂ) + a) =
      (((n : ℂ) + a) - v * z) / ((n : ℂ) + a) by field_simp]
    field_simp
  rw [← he]
  refine ((hasSum_geometric_of_norm_lt_one h).mul_left (((n : ℂ) + a)⁻¹)).congr_fun fun j => ?_
  simp only [mul_pow, pow_succ, div_eq_mul_inv, mul_inv]
  ring

-- The degree-d coefficient of the n-th summand after setting the two increments to z and -v*z.
private noncomputable def betaRow (v a n d : ℕ) : ℂ :=
  ∑ k ∈ range (d + 1), harmonic k n *
    ((v : ℂ) ^ (d - k) / ((n : ℂ) + a) ^ (d - k + 1))

private lemma betaRow_hasSum (v a n : ℕ) (z : ℂ) (ha : 0 < a)
    (h : ‖(v : ℂ) * z / ((n : ℂ) + a)‖ < 1) :
    HasSum (fun d => betaRow v a n d * z ^ d)
      (generalizedHyperharmonic n 0 (1 / 2 + z) / ((n : ℂ) + a - v * z)) := by
  have hpoly : Summable (fun k : ℕ => ‖harmonic k n * z ^ k‖) :=
    summable_of_ne_finset_zero (s := range (n + 1)) (fun k hk => by
      have hkn : n < k := by simpa using hk
      simp [harmonic, generalizedHyperharmonic_of_lt hkn])
  have hgeom : Summable (fun j : ℕ =>
      ‖(v : ℂ) ^ j / ((n : ℂ) + a) ^ (j + 1) * z ^ j‖) := by
    have he (j : ℕ) : (v : ℂ) ^ j / ((n : ℂ) + a) ^ (j + 1) * z ^ j =
        ((n : ℂ) + a)⁻¹ * ((v : ℂ) * z / ((n : ℂ) + a)) ^ j := by
      simp only [mul_pow, pow_succ, div_eq_mul_inv, mul_inv]
      ring
    simp only [he, norm_mul, norm_pow]
    exact (summable_geometric_of_lt_one (norm_nonneg _) h).mul_left _
  have hs := hasSum_sum_range_mul_of_summable_norm hpoly hgeom
  rw [(pochhammer_hasSum z n).tsum_eq, (geometric_hasSum v a n z h ha).tsum_eq,
    ← div_eq_mul_inv] at hs
  refine hs.congr_fun fun d => ?_
  rw [betaRow, sum_mul]
  apply sum_congr rfl
  intro k hk
  have hpow : z ^ d = z ^ k * z ^ (d - k) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))]
  rw [hpow]
  ring

private lemma betaRow_eq_norm (v a n d : ℕ) : (‖betaRow v a n d‖ : ℂ) = betaRow v a n d := by
  let x : ℝ := ∑ k ∈ range (d + 1), ‖harmonic k n‖ *
    ((v : ℝ) ^ (d - k) / ((n : ℝ) + a) ^ (d - k + 1))
  have he : (x : ℂ) = betaRow v a n d := by
    simp [x, betaRow, Complex.ofReal_sum, harmonic_eq_norm]
  rw [← he, Complex.norm_real, Real.norm_of_nonneg]
  exact sum_nonneg fun k _ => by positivity

private noncomputable def betaLine (v a : ℕ) (z : ℂ) : ℂ :=
  Complex.Gamma ((a : ℂ) - v * z) * Complex.Gamma (1 / 2 - z) /
    Complex.Gamma (((a : ℂ) - v * z) + (1 / 2 - z))

private lemma betaLine_series (v a : ℕ) (ha : 0 < a) :
    HasFPowerSeriesAt (betaLine v a)
      (FormalMultilinearSeries.ofScalars ℂ (fun d => ∑' n, betaRow v a n d)) 0 := by
  let ρ : NNReal := 1 / (4 * ((v : NNReal) + 1))
  have hρ : 0 < ρ := by positivity
  have hρ₁ : (ρ : ℝ) < 1 / 2 := by
    dsimp [ρ]
    push_cast
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hρ₂ : (v : ℝ) * ρ < a := by
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    change (v : ℝ) * (1 / (4 * ((v : ℝ) + 1))) < a
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hg (z : ℂ) (hz : ‖z‖ ≤ ρ) (n : ℕ) :
      ‖(v : ℂ) * z / ((n : ℂ) + a)‖ < 1 := by
    rw [norm_div, norm_mul, Complex.norm_natCast, ← Nat.cast_add, Complex.norm_natCast,
      Nat.cast_add, div_lt_iff₀ (by positivity)]
    simpa only [one_mul] using (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg v)).trans_lt
      (hρ₂.trans_le (le_add_of_nonneg_left (Nat.cast_nonneg n)))
  have hrow (n : ℕ) := betaRow_hasSum v a n (ρ : ℝ) ha
    (hg _ (by simp) n)
  have hreal (n d : ℕ) :
      (betaRow v a n d * ((ρ : ℝ) : ℂ) ^ d).re = ‖betaRow v a n d‖ * (ρ : ℝ) ^ d := by
    nth_rw 1 [← betaRow_eq_norm v a n d]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hnorm : Summable (fun p : ℕ × ℕ => ‖betaRow v a p.1 p.2‖ * (ρ : ℝ) ^ p.2) := by
    apply (summable_prod_of_nonneg (f := fun p : ℕ × ℕ =>
      ‖betaRow v a p.1 p.2‖ * (ρ : ℝ) ^ p.2) (fun p => by positivity)).mpr
    constructor
    · intro n
      simpa only [Complex.reCLM_apply, hreal] using Complex.reCLM.summable (hrow n).summable
    · have hn : Summable (fun n : ℕ =>
          generalizedHyperharmonic n 0 (1 / 2 + ((ρ : ℝ) : ℂ)) /
            ((n : ℂ) + ((a : ℂ) - v * ((ρ : ℝ) : ℂ)))) := by
        apply generalized_zero_summable
        · norm_num [Complex.div_re]
          linarith
        · simpa [Complex.sub_re, Complex.mul_re] using sub_pos.mpr hρ₂
      refine (Complex.reCLM.summable hn).congr fun n => ?_
      have hr := (Complex.reCLM.hasSum (hrow n)).tsum_eq
      simp only [Complex.reCLM_apply, hreal] at hr ⊢
      rw [hr]
      ring_nf
  have hzsum (z : ℂ) (hz : ‖z‖ ≤ ρ) :
      Summable (fun p : ℕ × ℕ => betaRow v a p.1 p.2 * z ^ p.2) := by
    refine Summable.of_norm_bounded hnorm fun p => ?_
    rw [norm_mul, norm_pow]
    gcongr
  have hcols := (summable_prod_of_nonneg (f := fun p : ℕ × ℕ =>
    ‖betaRow v a p.2 p.1‖ * (ρ : ℝ) ^ p.1) (fun _ => by positivity)).mp
    (Equiv.prodComm ℕ ℕ |>.summable_iff.mpr hnorm :
      Summable (fun p : ℕ × ℕ => ‖betaRow v a p.2 p.1‖ * (ρ : ℝ) ^ p.1))
  have hc (d : ℕ) : Summable (fun n => ‖betaRow v a n d‖) :=
    (summable_mul_right_iff (pow_ne_zero d (by exact_mod_cast hρ.ne'))).mp (hcols.1 d)
  let P := FormalMultilinearSeries.ofScalars ℂ (fun d => ∑' n, betaRow v a n d)
  refine ⟨(ρ : ENNReal), ?_⟩
  refine ⟨?_, by exact_mod_cast hρ, ?_⟩
  · apply FormalMultilinearSeries.le_radius_of_summable
    simp only [FormalMultilinearSeries.ofScalars_norm]
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun d => ?_) hcols.2
    simp only [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (hc d)) (by positivity)
  · intro z hz
    have hz' : ‖z‖ < ρ := by simpa [Metric.mem_eball, edist_dist, dist_zero_right,
      ← ENNReal.ofReal_coe_nnreal] using hz
    have hza : 0 < ((a : ℂ) - v * z).re := by
      rw [Complex.sub_re, Complex.natCast_re]
      have h := Complex.re_le_norm ((v : ℂ) * z)
      rw [norm_mul, Complex.norm_natCast] at h
      exact sub_pos.mpr (h.trans_lt ((mul_le_mul_of_nonneg_left hz'.le
        (Nat.cast_nonneg v)).trans_lt hρ₂))
    have hzr : ‖(1 / 2 : ℂ) + z‖ < 1 := by
      refine (norm_add_le _ _).trans_lt ?_
      norm_num [norm_div]
      linarith
    have hb := pochhammer_hasSum_beta (1 / 2 + z) ((a : ℂ) - v * z) hzr hza
    have he : HasSum (fun n : ℕ => generalizedHyperharmonic n 0 (1 / 2 + z) /
        ((n : ℂ) + a - v * z)) (betaLine v a z) := by
      have ht : 1 - ((1 / 2 : ℂ) + z) = 1 / 2 - z := by ring
      rw [ht] at hb
      exact hb.congr_fun fun n => by congr 1; ring
    have hs := hzsum z hz'.le
    have ht := hs.hasSum.prod_fiberwise (fun n => betaRow_hasSum v a n z ha (hg z hz'.le n))
    have hrow_sum := ht.unique he
    have hcomm := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hs.hasSum
    have hcol_sum := hcomm.prod_fiberwise (fun d => (hc d).of_norm.hasSum.mul_right (z ^ d))
    simpa only [P, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add,
      hrow_sum] using hcol_sum

private lemma PeriodJet.inv {f : ℂ → ℂ} (hf : PeriodJet f) (hn : f 0 ≠ 0)
    (h0 : (f 0)⁻¹ ∈ eulerSumPeriodAlgebra) : PeriodJet (fun z => (f z)⁻¹) := by
  have hg : AnalyticAt ℂ (fun z => (f z)⁻¹) 0 := hf.1.inv hn
  refine ⟨hg, fun n => ?_⟩
  have he : (fun z => f z * (f z)⁻¹) =ᶠ[𝓝 0] fun _ => (1 : ℂ) := by
    filter_upwards [hf.1.continuousAt.eventually_ne hn] with z hz
    exact mul_inv_cancel₀ hz
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn₀ : n = 0
    · simpa [hn₀] using h0
    have h := he.iteratedDeriv_eq n
    rw [iteratedDeriv_fun_mul hf.1.contDiffAt hg.contDiffAt, iteratedDeriv_const,
      ite_eq_right hn₀, sum_range_succ'] at h
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero,
      Nat.sub_zero] at h
    let S := ∑ j ∈ range n, (n.choose (j + 1) : ℂ) * iteratedDeriv (j + 1) f 0 *
      iteratedDeriv (n - (j + 1)) (fun z => (f z)⁻¹) 0
    have hS : S ∈ eulerSumPeriodAlgebra := by
      apply eulerSumPeriodAlgebra.sum_mem
      intro j hj
      exact eulerSumPeriodAlgebra.mul_mem (eulerSumPeriodAlgebra.mul_mem (period_nat _)
        (hf.2 _)) (ih _ (by omega))
    change S + f 0 * _ = 0 at h
    have ht : f 0 * iteratedDeriv n (fun z => (f z)⁻¹) 0 = -S := by
      linear_combination h
    have heq : iteratedDeriv n (fun z => (f z)⁻¹) 0 = (f 0)⁻¹ * -S := by
      rw [← ht, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
    rw [heq]
    exact eulerSumPeriodAlgebra.mul_mem h0 (eulerSumPeriodAlgebra.neg_mem hS)

private lemma periodJet_affine (a c : ℚ) :
    PeriodJet (fun z => (a : ℂ) + (c : ℂ) * z) := by
  refine ⟨affine_analytic _ _, fun n => ?_⟩
  rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_const, iteratedDeriv_const_mul_field, iteratedDeriv_fun_id_zero]
  split_ifs <;> simp_all [period_rat, eulerSumPeriodAlgebra.zero_mem]

private lemma periodJet_affine_inv (a c : ℚ) (ha : a ≠ 0) :
    PeriodJet (fun z => ((a : ℂ) + (c : ℂ) * z)⁻¹) := by
  apply (periodJet_affine a c).inv
  · simpa using (Rat.cast_ne_zero.mpr ha : (a : ℂ) ≠ 0)
  · simpa [Rat.cast_inv] using period_rat a⁻¹

private lemma betaLine_jet (v a : ℕ) (ha : 0 < a) : PeriodJet (betaLine v a) := by
  have hn (b c : ℂ) (hb : b ≠ 0) :
      ∀ᶠ z in 𝓝 (0 : ℂ), b + c * z ≠ 0 := by
    apply (affine_analytic b c).continuousAt.eventually_ne
    simpa using hb
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases haz : a = 0
    · subst a
      have hj := (betaCore_jet v).mul (periodJet_affine_inv (1 / 2) (-v - 1) (by norm_num))
      apply hj.congr
      filter_upwards [hn (1 / 2) (-(v : ℂ) - 1) (by norm_num)] with z hz
      simp only [betaLine, betaCore, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
        Rat.cast_neg, Rat.cast_sub, Rat.cast_natCast, Nat.zero_add, Nat.cast_one]
      rw [show (1 : ℂ) - v * z + (1 / 2 - z) =
        (1 / 2 + (-(v : ℂ) - 1) * z) + 1 by ring, Complex.Gamma_add_one _ hz,
        show (1 : ℂ) + -(v : ℂ) * z = 1 - v * z by ring,
        show (1 / 2 : ℂ) + (-1) * z = 1 / 2 - z by ring]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    · have hj := ((ih (by omega)).mul (periodJet_affine a (-v))).mul
        (periodJet_affine_inv (a + 1 / 2) (-v - 1) (by positivity))
      apply hj.congr
      filter_upwards [hn a (-(v : ℂ)) (by exact_mod_cast haz),
        hn ((a : ℂ) + 1 / 2) (-(v : ℂ) - 1) (by
          intro e
          have he := congrArg Complex.re e
          norm_num [Complex.div_re] at he
          linarith [Nat.cast_nonneg (α := ℝ) a])] with z hz hw
      simp only [betaLine, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
        Rat.cast_neg, Rat.cast_sub, Rat.cast_add, Rat.cast_natCast, Nat.cast_succ]
      have hz' : (a : ℂ) - v * z ≠ 0 := by simpa [sub_eq_add_neg, neg_mul] using hz
      have hw' : (a : ℂ) - v * z + (1 / 2 - z) ≠ 0 := by
        convert hw using 1
        ring
      rw [show (a : ℂ) + 1 - v * z = (a - v * z) + 1 by ring,
        show ((a : ℂ) - v * z + 1) + (1 / 2 - z) =
          ((a : ℂ) - v * z + (1 / 2 - z)) + 1 by ring,
        Complex.Gamma_add_one _ hz', Complex.Gamma_add_one _ hw']
      have he : (a : ℂ) + 1 / 2 + (-(v : ℂ) - 1) * z =
          (a : ℂ) - v * z + (1 / 2 - z) := by ring
      rw [he]
      simp only [div_eq_mul_inv, mul_inv]
      ring

private lemma betaRow_tsum_mem (v a d : ℕ) (ha : 0 < a) :
    (∑' n, betaRow v a n d) ∈ eulerSumPeriodAlgebra := by
  obtain ⟨ρ, hρ⟩ := betaLine_series v a ha
  have he := hρ.factorial_smul (y := (1 : ℂ)) d
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
    ← iteratedDeriv_eq_iteratedFDeriv, nsmul_eq_mul] at he
  have hn : (d.factorial : ℂ) ≠ 0 := by exact_mod_cast d.factorial_ne_zero
  have hm := eulerSumPeriodAlgebra.mul_mem (period_nat_inv d.factorial)
    ((betaLine_jet v a ha).2 d)
  rw [← he, ← mul_assoc, inv_mul_cancel₀ hn, one_mul] at hm
  exact hm

-- Interpolation at integer nodes recovers the mixed coefficients by rational linear combinations.
private lemma coeff_period_of_nat_eval (P : ℂ[X]) (d : ℕ) (hd : P.natDegree ≤ d)
    (hP : ∀ v : ℕ, P.eval (v : ℂ) ∈ eulerSumPeriodAlgebra) (j : ℕ) :
    P.coeff j ∈ eulerSumPeriodAlgebra := by
  let s := range (d + 1)
  have hdeg : P.degree < (#s : WithBot ℕ) :=
    lt_of_le_of_lt degree_le_natDegree (by
      change (P.natDegree : WithBot ℕ) < ((range (d + 1)).card : WithBot ℕ)
      rw [card_range, Nat.cast_lt]
      exact Nat.lt_succ_of_le hd)
  have hinj : Set.InjOn (fun v : ℕ => (v : ℂ)) s :=
    Nat.cast_injective.injOn
  have hmap (v : ℕ) : Lagrange.basis s (fun v : ℕ => (v : ℂ)) v =
      (Lagrange.basis s (fun v : ℕ => (v : ℚ)) v).map (algebraMap ℚ ℂ) := by
    simp [Lagrange.basis, Lagrange.basisDivisor, Polynomial.map_prod, Rat.cast_sub,
      Rat.cast_natCast]
  rw [Lagrange.eq_interpolate hinj hdeg, Lagrange.interpolate_apply, finsetSum_coeff]
  apply eulerSumPeriodAlgebra.sum_mem
  intro v _
  rw [coeff_C_mul, hmap, coeff_map]
  exact eulerSumPeriodAlgebra.mul_mem (hP v) (period_rat _)

private lemma period_moment_pos (k p a : ℕ) (hp : 0 < p) (ha : 0 < a) :
    InPeriod (fun n => harmonic k n / ((n : ℂ) + a) ^ p) := by
  have hs (i q : ℕ) (hq : 0 < q) :
      Summable (fun n => harmonic i n / ((n : ℂ) + a) ^ q) := by
    simpa only [Int.cast_natCast] using moment_summable i q hq a (by omega)
  let d := k + (p - 1)
  let A (i : ℕ) := ∑' n, harmonic i n / ((n : ℂ) + a) ^ (d - i + 1)
  let P : ℂ[X] := ∑ i ∈ range (d + 1), monomial (d - i) (A i)
  have hdeg : P.natDegree ≤ d := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_monomial_le _).trans (Nat.sub_le _ _)
  have hval (v : ℕ) : P.eval (v : ℂ) = ∑' n, betaRow v a n d := by
    simp only [P, eval_finsetSum, eval_monomial, A, betaRow]
    rw [Summable.tsum_finsetSum]
    · apply sum_congr rfl
      intro i _
      rw [← tsum_mul_right]
      apply tsum_congr
      intro n
      ring
    · intro i _
      apply Summable.congr ((hs i (d - i + 1) (by omega)).mul_right ((v : ℂ) ^ (d - i)))
      intro n
      ring
  have hcoeff : P.coeff (d - k) = A k := by
    simp only [P, finsetSum_coeff, coeff_monomial]
    rw [sum_eq_single_of_mem k (mem_range.mpr (by dsimp [d]; omega))]
    · simp
    · intro i hi hik
      have hid := mem_range.mp hi
      simp [show d - i ≠ d - k by dsimp [d] at *; omega]
  refine ⟨hs k p hp, ?_⟩
  have hh := coeff_period_of_nat_eval P d hdeg
    (fun v => (hval v).symm ▸ betaRow_tsum_mem v a d ha) (d - k)
  rw [hcoeff] at hh
  dsimp only [A, d] at hh
  rwa [show k + (p - 1) - k + 1 = p by omega] at hh

end Helpers

/-- **Central binomial odd harmonic sums over $\binom{n+m}{m}$ lie in the period algebra.** Let
$O_n(k)$ denote the depth-$k$ odd harmonic number and let
$A = \mathbb{Q}[\log 2, \pi^2, \zeta(3), \zeta(5), \ldots] \subseteq \mathbb{C}$ be the Euler sum
period algebra. For integers $k \ge 0$, $p \ge 1$, $m \ge 1$ and $a > -k$, the series
$$\sum_{n \ge 0} \frac{\binom{2n}{n} O_n(k)}{4^n \binom{n+m}{m} (n + a)^p}$$
converges and its sum lies in $A$.

The terms with $n < k$ are $0$ because $O_n(k) = 0$ there; this includes the term with
$n + a = 0$ when $a \le 0$.

Source: Paul Thomas Young, *Parametric Euler Sums of Generalized Hyperharmonic Numbers*,
INTEGERS 26 (2026), Article A81, Corollary 4, second part (`integers-2026-A81-cor-4`). -/
public theorem centralBinom_oddMultipleHarmonic_div_choose_sum_mem_eulerSumPeriodAlgebra
    (k p m : ℕ) (hp : 0 < p) (hm : 0 < m) (a : ℤ) (ha : -(k : ℤ) < a) :
    Summable (fun n : ℕ => ((2 * n).choose n : ℝ) * oddMultipleHarmonic k n /
        (4 ^ n * ((n + m).choose m : ℝ) * ((n : ℝ) + a) ^ p)) ∧
      ((∑' n : ℕ, ((2 * n).choose n : ℝ) * oddMultipleHarmonic k n /
          (4 ^ n * ((n + m).choose m : ℝ) * ((n : ℝ) + a) ^ p) : ℝ) : ℂ) ∈
        eulerSumPeriodAlgebra
    := by
  have hpos (d q : ℕ) (hq : 0 < q) (b : ℤ) (hb : 0 < b) :
      InPeriod (fun n => harmonic d n / ((n : ℂ) + b) ^ q) := by
    lift b to ℕ using (le_of_lt hb)
    simpa only [Int.cast_natCast] using period_moment_pos d q b hq (by omega)
  have h : InPeriod (fun n => harmonic k n * chooseWeight m n / ((n : ℂ) + a) ^ p) := by
    cases m with
    | zero => exact (Nat.not_lt_zero _ hm).elim
    | succ m => exact period_chooseWeight (period_moment_of_pos_shift hpos) k (m + 1) a ha p hp
  have hc := h.mul (period_nat m.factorial)
  have he := hc.congr (g := fun n : ℕ => Complex.ofReal (((2 * n).choose n : ℝ) *
      oddMultipleHarmonic k n / (4 ^ n * ((n + m).choose m : ℝ) * ((n : ℝ) + a) ^ p)))
    (fun n => by
      rw [← mul_div_assoc, mul_left_comm, factorial_mul_chooseWeight, harmonic,
        generalizedHyperharmonic_half_eq]
      push_cast
      simp only [div_eq_mul_inv, mul_inv]
      ring)
  exact ⟨Complex.summable_ofReal.mp he.1, by rw [Complex.ofReal_tsum]; exact he.2⟩

end

end MetaMathlibExt
