/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import MathlibExt.Analysis.Ramanujan.Part1Ch5Entry10bEuleriansymmetry
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import MathlibExt.NumberTheory.JacobiSum.CubicCharacter
public import Mathlib.RingTheory.Trace.Defs
public import MathlibExt.NumberTheory.ArcSlSubstSl
public import MathlibExt.NumberTheory.SlHurwitzNumbers
public import MathlibExt.NumberTheory.ClassNumberBernoulliEulerCongruenceEisensteinRealPeriodEqBetaGamma

import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.NumberField.Units.Regulator
import Mathlib.NumberTheory.ZetaValues
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import MathlibExt.NumberTheory.Bernoulli.SumModPrime
import MathlibExt.NumberTheory.DirichletCharacter.QuadraticReciprocityBridgeFour
import MathlibExt.NumberTheory.DirichletCharacter.QuadraticReciprocityBridgeNeg
import MathlibExt.NumberTheory.LSeries.LerchHurwitzZeta
import MathlibExt.NumberTheory.NumberField.QuadraticDedekindZeta
import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
import MathlibExt.NumberTheory.QuadraticGaussSumSign
import MathlibExt.NumberTheory.TothOddZeta

/-!
# Class number congruences for imaginary quadratic fields of prime radicand

We express the class number using a weighted quadratic character sum. Reduction modulo the
prime then gives the Bernoulli congruence when the prime is 3 modulo 4 and the Euler
congruence when it is 1 modulo 4.
-/

namespace MetaMathlibExt

open MathlibExt.Analysis.Ramanujan.Part1Ch5.Entry10bEuleriansymmetry NumberField
open Finset Filter Complex NumberField.InfinitePlace NumberField.Units
open scoped Topology
open ZMod (dft)
open scoped ZMod

private lemma neg_prime_squarefree {p : ℕ} (hp : p.Prime) : Squarefree (-(p : ℤ)) := by
  rw [← Int.squarefree_natAbs]
  simpa using hp.squarefree

private lemma quadratic_discriminant {p : ℕ} (hp : p.Prime)
    {K : Type*} [Field K] [NumberField K] (hdeg : Module.finrank ℚ K = 2)
    {x : K} (hx : x ^ 2 = -(p : K)) :
    discr K = if p % 4 = 3 then -(p : ℤ) else 4 * -(p : ℤ) := by
  rw [discr_eq_of_sq_eq hdeg (by simpa using hx) (neg_prime_squarefree hp) (by omega)]
  split_ifs <;> omega

private lemma imaginary_signature {p : ℕ} (hp : p.Prime)
    {K : Type*} [Field K] [NumberField K] (hdeg : Module.finrank ℚ K = 2)
    {x : K} (hx : x ^ 2 = -(p : K)) :
    nrRealPlaces K = 0 ∧ nrComplexPlaces K = 1 := by
  have hr : nrRealPlaces K = 0 := by
    apply nrRealPlaces_eq_zero_iff.mpr
    constructor
    intro w
    apply not_isReal_iff_isComplex.mp
    intro hw
    have h := congrArg (embedding_of_isReal hw) hx
    simp only [map_pow, map_neg, map_natCast] at h
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
    nlinarith [sq_nonneg (embedding_of_isReal hw x)]
  exact ⟨hr, by have h := card_add_two_mul_card_eq_rank K; omega⟩

private lemma imaginary_torsion_order {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    {K : Type*} [Field K] [NumberField K] (hdeg : Module.finrank ℚ K = 2)
    {x : K} (hx : x ^ 2 = -(p : K)) : Units.torsionOrder K = 2 := by
  classical
  let w : InfinitePlace K := Classical.choice inferInstance
  let φ := w.embedding
  have hxs : φ x ^ 2 = -(p : ℂ) := by simpa [φ] using congrArg φ hx
  have hre : (φ x).re ^ 2 - (φ x).im ^ 2 = -(p : ℝ) := by
    simpa [pow_two, Complex.mul_re] using congrArg Complex.re hxs
  have hpodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hpR' : (4 : ℝ) < p := by exact_mod_cast (show 4 < p by omega)
  have hnot : -(p : ℤ) ≠ 1 := by omega
  have ht (u : Units.torsion K) : (u : (𝓞 K)ˣ) = 1 ∨ (u : (𝓞 K)ˣ) = -1 := by
    let y : K := (u.val : K)
    have hnorm : ‖φ y‖ = 1 :=
      (norm_embedding_eq w y).trans ((Units.mem_torsion K).mp u.property w)
    obtain ⟨a, b, hab⟩ := (mem_integralClosure_iff_of_sq_eq hdeg
      (by simpa using hx) (neg_prime_squarefree hp) hnot _).mp u.val.val.property
    change y = _ at hab
    have hi := Complex.sq_norm_sub_sq_re (φ y)
    rw [hnorm] at hi
    have him : (φ y).im =
        (b : ℝ) * (φ x).im / (if (-(p : ℤ)) % 4 = 1 then 2 else 1) := by
      rw [hab]
      split_ifs <;> simp [map_ofNat, map_div₀, Complex.mul_im, Complex.add_im]
      ring
    have hb : b = 0 := by
      by_contra hn
      have hb1 : (1 : ℝ) ≤ (b : ℝ) ^ 2 := by
        have h : (1 : ℤ) ≤ b ^ 2 := by
          rcases lt_or_gt_of_ne hn with h | h
          · have h' : b ≤ -1 := by omega
            nlinarith [sq_nonneg (b + 1)]
          · have h' : 1 ≤ b := by omega
            nlinarith [sq_nonneg (b - 1)]
        exact_mod_cast h
      have hx1 : (4 : ℝ) < (φ x).im ^ 2 := by nlinarith [sq_nonneg (φ x).re]
      have hmul : (4 : ℝ) < (b : ℝ) ^ 2 * (φ x).im ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hb1) (sq_nonneg (φ x).im)]
      rw [him] at hi
      split_ifs at hi <;> nlinarith [sq_nonneg (φ y).re]
    have hy : y = (a : K) := by simpa [hb] using hab
    have hn : (a : ℝ) ^ 2 = 1 := by
      rw [hy, map_intCast, ← Complex.ofReal_intCast, Complex.norm_real] at hnorm
      change |(a : ℝ)| = 1 at hnorm
      rw [← sq_abs, hnorm, one_pow]
    have ha : a = 1 ∨ a = -1 := by
      have hs : (a : ℝ) = 1 ∨ (a : ℝ) = -1 := by
        apply eq_or_eq_neg_of_sq_eq_sq
        simpa using hn
      rcases hs with h | h
      · exact Or.inl (by exact_mod_cast h)
      · exact Or.inr (by exact_mod_cast h)
    rcases ha with rfl | rfl
    · apply Or.inl (Units.coe_injective K _)
      change y = ((↑(1 : (𝓞 K)ˣ) : 𝓞 K) : K)
      simpa using hy
    · apply Or.inr (Units.coe_injective K _)
      change y = ((↑(-1 : (𝓞 K)ˣ) : 𝓞 K) : K)
      simpa using hy
  let instLocalAuto1 := Fintype.ofFinite (Units.torsion K)
  rw [Units.torsionOrder, Nat.card_eq_fintype_card]
  let a : Units.torsion K := 1
  let b : Units.torsion K := ⟨-1, neg_one_mem_torsion⟩
  have hu : univ = {a, b} := by
    ext u
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    exact (ht u).imp Subtype.ext Subtype.ext
  have hab : a ≠ b := by
    intro h
    have he : (1 : (𝓞 K)ˣ) = -1 := congrArg Subtype.val h
    have he' := congrArg (fun u : (𝓞 K)ˣ ↦ (u : K)) he
    rw [Units.coe_one, Units.coe_neg_one] at he'
    exact one_ne_zero ((CharZero.neg_eq_self_iff).mp he'.symm)
  rw [← card_univ, hu, card_insert_of_notMem (by simpa using hab), card_singleton]

private lemma lFunction_one_eq_residue {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.Odd) (hval : ∀ n : ℕ, χ n = (kroneckerSym (discr K) n : ℂ)) :
    χ.LFunction 1 = (dedekindZeta_residue K : ℂ) := by
  have hcast : Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) :=
    continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin (fun s hs ↦ by
      simp only [Set.mem_Ioi] at hs
      simpa [← ofReal_one] using ne_of_gt hs)
  have hz := riemannZeta_residue_one.comp hcast
  have hl : Tendsto (fun s : ℝ ↦ χ.LFunction s) (𝓝[>] 1) (𝓝 (χ.LFunction 1)) := by
    have hne : χ ≠ 1 := by
      intro h
      apply hχ.not_even
      rw [h]
      exact (MulChar.one_apply (isUnit_neg_one))
    have hc := (χ.differentiableAt_LFunction 1 (.inr hne)).continuousAt
    exact hc.tendsto.comp (continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  apply tendsto_nhds_unique ?_ (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
  have ht := hz.mul hl
  rw [one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  have hs' : 1 < (s : ℂ).re := by simpa using hs
  rw [dedekindZeta_eq_riemannZeta_mul_quadraticLSeries hdeg hs',
    DirichletCharacter.LFunction_eq_LSeries _ hs', ← mul_assoc]
  simp only [Function.comp_apply, hval]

private lemma lFunction_zero_eq_sum {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.Odd) :
    χ.LFunction 0 = -(∑ j : ZMod N, χ j * (j.val : ℂ)) / N := by
  rw [DirichletCharacter.LFunction, ZMod.LFunction, neg_zero, cpow_zero, one_mul]
  have hh (j : ZMod N) : χ j * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) 0 =
      χ j * (1 / 2 - (j.val : ℂ) / N) := by
    rcases eq_or_ne j 0 with rfl | hj
    · rw [hχ.to_fun.map_zero, zero_mul, zero_mul]
    have hpos : (0 : ℝ) < j.val / N := by
      exact div_pos (Nat.cast_pos.mpr (ZMod.val_pos.mpr hj)) (Nat.cast_pos.mpr (NeZero.pos N))
    have hlt : (j.val : ℝ) / N < 1 :=
      (div_lt_one (Nat.cast_pos.mpr (NeZero.pos N))).mpr (by exact_mod_cast j.val_lt)
    have hceil : ⌈(j.val : ℝ) / N⌉₊ = 1 :=
      (Nat.ceil_eq_iff (by decide)).mpr ⟨by simpa using hpos, by simpa using hlt.le⟩
    have h := (hurwitzZeta_zero_and_deriv _ hpos).1
    simp only [hceil, Nat.sub_self, Nat.cast_zero, sub_zero, sum_range_zero] at h
    rw [ZMod.toAddCircle_apply, h]
    push_cast
    rfl
  simp_rw [hh, mul_sub, ← mul_div_assoc]
  rw [sum_sub_distrib, ← sum_div, ← sum_mul, hχ.to_fun.sum_eq_zero,
    zero_mul, zero_div, zero_sub, neg_div, sum_div]

private lemma classNumber_eq_character_sum {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) (hr : nrRealPlaces K = 0) (hc : nrComplexPlaces K = 1)
    (hreg : regulator K = 1) (ht : Units.torsionOrder K = 2)
    {N : ℕ} [NeZero N] (hd : (discr K).natAbs = N)
    {χ : DirichletCharacter ℂ N} (hχ : χ.Odd)
    (hval : ∀ n : ℕ, χ n = (kroneckerSym (discr K) n : ℂ))
    (hfourier : dft (χ : ZMod N → ℂ) =
      fun j ↦ (-Complex.I * (Real.sqrt N : ℝ)) * χ j) :
    (classNumber K : ℂ) = -(∑ j : ZMod N, χ j * (j.val : ℂ)) / N := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hs : ((Real.sqrt N : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hN).ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1 := lFunction_one_eq_residue hdeg hχ hval
  rw [dedekindZeta_residue_def, hr, hc, hreg, ht, pow_zero, pow_one, one_mul, mul_one] at h1
  have ha : |(discr K : ℝ)| = (N : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, hd, Int.cast_natCast]
  rw [ha] at h1
  push_cast at h1
  have hgamma : Gammaℝ (1 + 1) = (Real.pi : ℂ)⁻¹ := by
    rw [Gammaℝ, show (1 + 1 : ℂ) / 2 = 1 by norm_num, neg_add_rev,
      show (-1 + -1 : ℂ) / 2 = -1 by norm_num, cpow_neg_one, Gamma_one, mul_one]
  have he := ZMod.completedLFunction_one_sub_odd hχ.to_fun 0
  rw [sub_zero, zero_sub, cpow_neg_one, hfourier] at he
  have hsmul : ZMod.completedLFunction (fun j ↦ (-Complex.I * (Real.sqrt N : ℝ)) * χ j) 0 =
      (-Complex.I * (Real.sqrt N : ℝ)) * ZMod.completedLFunction χ 0 := by
    have ho : (fun j ↦ (-Complex.I * (Real.sqrt N : ℝ)) * χ j).Odd := by
      intro j
      simp only [hχ.to_fun j, mul_neg]
    rw [ZMod.completedLFunction_def_odd ho, ZMod.completedLFunction_def_odd hχ.to_fun]
    simp only [neg_zero, cpow_zero, one_mul, mul_assoc, mul_sum]
  rw [hsmul] at he
  have h0 := ZMod.LFunction_eq_completed_div_gammaFactor_odd hχ.to_fun 0
  rw [zero_add, Gammaℝ_one, div_one] at h0
  have hg := ZMod.LFunction_eq_completed_div_gammaFactor_odd hχ.to_fun 1
  rw [hgamma] at hg
  change χ.LFunction 1 = _ at hg
  change χ.LFunction 0 = _ at h0
  rw [← h0] at he
  rw [← lFunction_zero_eq_sum hχ]
  have hsq : ((Real.sqrt N : ℝ) : ℂ) ^ 2 = (N : ℂ) := by
    exact_mod_cast Real.sq_sqrt hN.le
  rw [he, div_inv_eq_mul, ← hsq] at hg
  rw [hg] at h1
  have heq : (↑(Real.sqrt N) ^ 2 : ℂ)⁻¹ * I *
      (-I * ↑(Real.sqrt N) * χ.LFunction 0) * ↑Real.pi =
      χ.LFunction 0 * ↑Real.pi / ↑(Real.sqrt N) := by
    field_simp [hs]
    linear_combination -(χ.LFunction 0) * Complex.I_sq
  rw [heq] at h1
  field_simp [hs, hπ] at h1
  exact h1.symm

open Units.dirichletUnitTheorem in
private lemma regulator_eq_one_of_signature {K : Type*} [Field K] [NumberField K]
    (hr : nrRealPlaces K = 0) (hc : nrComplexPlaces K = 1) : regulator K = 1 := by
  classical
  have hcard : Fintype.card (InfinitePlace K) = 1 := by
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces, hr, hc, zero_add]
  have : IsEmpty {w : InfinitePlace K // w ≠ w₀} := by
    have hsub : Subsingleton (InfinitePlace K) :=
      Fintype.card_le_one_iff_subsingleton.mp hcard.le
    exact ⟨fun i ↦ i.property (hsub.elim _ _)⟩
  rw [regulator_eq_det', Matrix.det_isEmpty, abs_one]

private lemma sum_zmod_eq_range {N : ℕ} [NeZero N] {A : Type*} [AddCommMonoid A]
    (f : ZMod N → A) : ∑ j : ZMod N, f j = ∑ j ∈ range N, f j := by
  classical
  symm
  refine sum_nbij' (fun n : ℕ ↦ (n : ZMod N)) ZMod.val (by simp)
    (fun j _ ↦ mem_range.mpr j.val_lt) (fun j hj ↦ ZMod.val_natCast_of_lt (mem_range.mp hj))
    (fun j _ ↦ ZMod.natCast_zmod_val j) (fun _ _ ↦ rfl)

private abbrev quadraticComplex (p : ℕ) [Fact p.Prime] : DirichletCharacter ℂ p :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

private lemma quadraticComplex_apply {p : ℕ} [Fact p.Prime] (j : ZMod p) :
    quadraticComplex p j = (quadraticChar (ZMod p) j : ℂ) := rfl

private lemma char_three_kronecker {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) (h3 : p % 4 = 3)
    (n : ℕ) : quadraticComplex p n = (kroneckerSym (-(p : ℤ)) n : ℂ) := by
  have hp : p.Prime := Fact.out
  have hd : -(p : ℤ) ≠ -1 := by omega
  rw [quadraticComplex_apply]
  congr 1
  have hcast (a : ℕ) : quadraticChar (ZMod p) a = jacobiSym (a : ℤ) p := by
    rw [← jacobiSym.legendreSym.to_jacobiSym p, legendreSym, Int.cast_natCast]
  induction n using Nat.recOnMul with
  | zero => simp [kroneckerSym_zero, show p ≠ 1 by omega]
  | one => simp [kroneckerSym_one]
  | prime q hq =>
    rcases eq_or_ne q 2 with rfl | hq2
    · rw [hcast, kroneckerSym_two, Nat.cast_ofNat, jacobiSym.at_two (hp.odd_of_ne_two (by omega)),
        ZMod.χ₈_nat_eq_if_mod_eight]
      have h2 : p % 2 = 1 := by omega
      unfold kroneckerAtTwo
      have hd2 : ¬ (2 : ℤ) ∣ (p : ℤ) := by omega
      have h8 : (-(p : ℤ)) % 8 = 1 ∨ (-(p : ℤ)) % 8 = 7 ↔
          p % 8 = 1 ∨ p % 8 = 7 := by omega
      simp [h2, hd2, h8]
    · rw [hcast]
      simpa using jacobiSym_natAbs_eq_kroneckerSym_of_prime_ne_two_of_one_mod_four_neg
        (-(p : ℤ)) q hq hq2 (by omega) (by omega)
  | mul a b ha hb =>
    rw [Nat.cast_mul, map_mul, ha, hb, kroneckerSym_mul _ hd]

private lemma char_one_kronecker {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) (h1 : p % 4 = 1)
    (n : ℕ) : ZMod.χ₄ (n : ZMod 4) * quadraticChar (ZMod p) n =
      kroneckerSym (4 * -(p : ℤ)) n := by
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨a, ha⟩ := hn.two_dvd
    have h2 : n % 2 = 0 := Nat.even_iff.mp hn
    rw [ZMod.χ₄_nat_eq_if_mod_four, ite_eq_left h2, zero_mul, ha,
      kroneckerSym_mul _ (by omega) 2 a, kroneckerSym_two]
    have he : ¬ (4 * (p : ℤ)) % 2 = 1 := by omega
    simp [kroneckerAtTwo, he]
  · have h := chi4_mul_jacobiSym_natAbs_eq_kroneckerSym_of_odd_of_four_mul_three_mod_four
      (-(p : ℤ)) n hn (by omega)
    rw [Int.natAbs_neg, Int.natAbs_natCast, ← jacobiSym.legendreSym.to_jacobiSym p] at h
    simpa only [legendreSym, Int.cast_natCast] using h

private lemma quadraticComplex_neg {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (j : ZMod p) :
    quadraticComplex p (-j) = (ZMod.χ₄ (p : ZMod 4) : ℂ) * quadraticComplex p j := by
  rw [← neg_one_mul, map_mul, quadraticComplex_apply, quadraticChar_neg_one (by
    rwa [ZMod.ringChar_zmod_n]), ZMod.card]

private lemma quadraticComplex_fourier {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (j : ZMod p) :
    dft (quadraticComplex p : ZMod p → ℂ) j =
      quadraticComplex p (-j) * gaussSum (quadraticComplex p) ZMod.stdAddChar := by
  rw [DirichletCharacter.fourierTransform_eq_gaussSum_mulShift]
  rcases eq_or_ne j 0 with rfl | hj
  · have hsum : ∑ j : ZMod p, quadraticComplex p j = 0 := by
      simp only [quadraticComplex_apply, ← Int.cast_sum, quadraticChar_sum_zero
        (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n]), Int.cast_zero]
    rw [neg_zero, AddChar.mulShift_zero]
    change gaussSum (quadraticComplex p) 1 = quadraticComplex p 0 * _
    rw [show quadraticComplex p 0 = 0 by simp,
      zero_mul, gaussSum]
    simpa only [one_apply, mul_one] using hsum
  · let u := Units.mk0 (-j) (neg_ne_zero.mpr hj)
    have h := gaussSum_mulShift_eq (quadraticComplex p) ZMod.stdAddChar u
    refine h.trans ?_
    rw [MulChar.inv_apply_eq_inv]
    congr 1
    rcases quadraticChar_dichotomy (neg_ne_zero.mpr hj) with h | h <;>
      simp [u, h]

private noncomputable abbrev PrimeIntegral (p : ℕ) [Fact p.Prime] := (Rat.padicValuation p).integer

private noncomputable def reduceAt (p : ℕ) [Fact p.Prime] : PrimeIntegral p →+* ZMod p where
  toFun x := ((x : ℚ) : ZMod p)
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := Rat.cast_add_of_ne_zero
    (mt (ZMod.natCast_eq_zero_iff _ _).mp (Rat.padicValuation_le_one_iff.mp x.property))
    (mt (ZMod.natCast_eq_zero_iff _ _).mp (Rat.padicValuation_le_one_iff.mp y.property))
  map_mul' x y := Rat.cast_mul_of_ne_zero
    (mt (ZMod.natCast_eq_zero_iff _ _).mp (Rat.padicValuation_le_one_iff.mp x.property))
    (mt (ZMod.natCast_eq_zero_iff _ _).mp (Rat.padicValuation_le_one_iff.mp y.property))

private noncomputable def integralInv (p : ℕ) [Fact p.Prime] (d : ℕ) (hd : d ≠ 0)
    (hpd : ¬ p ∣ d) : PrimeIntegral p :=
  ⟨(d : ℚ)⁻¹, Rat.padicValuation_le_one_iff.mpr (by simpa [hd] using hpd)⟩

private lemma reduce_integralInv (p : ℕ) [Fact p.Prime] (d : ℕ) (hd : d ≠ 0)
    (hpd : ¬ p ∣ d) : reduceAt p (integralInv p d hd hpd) = (d : ZMod p)⁻¹ := by
  change ((↑((d : ℚ)⁻¹) : ZMod p)) = _
  rw [Rat.cast_inv_of_ne_zero (by simpa using mt (ZMod.natCast_eq_zero_iff d p).mp hpd),
    Rat.cast_natCast]

private noncomputable def bernoulliAt {p k : ℕ} [Fact p.Prime] (hpk : p = 2 * k + 1)
    (n : ℕ) (_hn : n < p - 1) (x : PrimeIntegral p) : PrimeIntegral p :=
  ∑ i ∈ range (n + 1),
    (if hi : i < p - 1 then
      ⟨bernoulli i, padicValuation_bernoulli_le_one hpk (by omega) (by omega)⟩
      else 0 : PrimeIntegral p) * n.choose i * x ^ (n - i)

private lemma coe_bernoulliAt {p k : ℕ} [Fact p.Prime] (hpk : p = 2 * k + 1)
    (n : ℕ) (hn : n < p - 1) (x : PrimeIntegral p) :
    (bernoulliAt hpk n hn x : ℚ) = (Polynomial.bernoulli n).eval (x : ℚ) := by
  change (PrimeIntegral p).subtype (bernoulliAt hpk n hn x) = _
  rw [bernoulliAt, Polynomial.bernoulli, Polynomial.eval_finsetSum, map_sum]
  apply sum_congr rfl
  intro i hi
  rw [dite_eq_left (by have := mem_range.mp hi; omega)]
  simp

private lemma reduce_bernoulliAt_congr {p k : ℕ} [Fact p.Prime] (hpk : p = 2 * k + 1)
    (n : ℕ) (hn : n < p - 1) (x y : PrimeIntegral p)
    (hxy : reduceAt p x = reduceAt p y) :
    reduceAt p (bernoulliAt hpk n hn x) = reduceAt p (bernoulliAt hpk n hn y) := by
  simp only [bernoulliAt, map_sum, map_mul, map_pow, hxy]

private lemma bernoulli_difference {p k : ℕ} [Fact p.Prime] (hpk : p = 2 * k + 1)
    (e : ℕ) (he : e + 1 < p - 1) (a : ℕ) (x : PrimeIntegral p) :
    (e + 1 : ZMod p) * ∑ j ∈ range a, ((j : ZMod p) + reduceAt p x) ^ e =
      reduceAt p (bernoulliAt hpk (e + 1) he ((a : PrimeIntegral p) + x)) -
        reduceAt p (bernoulliAt hpk (e + 1) he x) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ, mul_add, ih]
    have hstep : bernoulliAt hpk (e + 1) he (((a + 1 : ℕ) : PrimeIntegral p) + x) =
        bernoulliAt hpk (e + 1) he ((a : PrimeIntegral p) + x) +
          (e + 1 : PrimeIntegral p) * (a + x) ^ e := by
      apply Subtype.ext
      simp only [coe_bernoulliAt, Subring.coe_add, Subring.coe_natCast, Subring.coe_one,
        Subring.coe_mul, Subring.coe_pow, Nat.cast_add, Nat.cast_one]
      rw [show (a : ℚ) + 1 + x = 1 + ((a : ℚ) + x) by ring,
        Polynomial.bernoulli_eval_one_add]
      simp
    rw [hstep]
    simp only [map_add, map_mul, map_pow, map_one, map_natCast]
    ring

private lemma bernoulli_half_sum {p k : ℕ} [Fact p.Prime] (hpk : p = 2 * k + 1)
    (hk : 1 < k) :
    (k + 1 : ZMod p) * ∑ j ∈ range (k + 1), (j : ZMod p) ^ k =
      ((2 : ZMod p) ^ k)⁻¹ * (bernoulli (k + 1) : ZMod p) -
        2 * (bernoulli (k + 1) : ZMod p) := by
  have hp : p.Prime := Fact.out
  have h2 : ¬ p ∣ 2 := fun h ↦ by have := Nat.le_of_dvd (by decide) h; omega
  let half := integralInv p 2 (by decide) h2
  have hhalf : reduceAt p half = (2 : ZMod p)⁻¹ := by
    simpa [half] using reduce_integralInv p 2 (by decide) h2
  have h2z : (2 : ZMod p) ≠ 0 := by
    exact mt (ZMod.natCast_eq_zero_iff _ _).mp h2
  have hpz : (p : ZMod p) = 0 := ZMod.natCast_self p
  have hm : reduceAt p ((k + 1 : ℕ) : PrimeIntegral p) = reduceAt p half := by
    rw [hhalf, map_natCast, Nat.cast_add, Nat.cast_one]
    apply (mul_eq_one_iff_eq_inv₀ h2z).mp
    have h := congrArg (fun n : ℕ ↦ (n : ZMod p)) hpk
    push_cast at h
    rw [hpz] at h
    linear_combination -h
  have h := bernoulli_difference hpk k (by omega) (k + 1) 0
  rw [add_zero, reduce_bernoulliAt_congr hpk _ _ _ _ hm] at h
  have hb : (Polynomial.bernoulli (k + 1)).eval (2⁻¹ : ℚ) =
      ((2 : ℚ) ^ k)⁻¹ * bernoulli (k + 1) - bernoulli (k + 1) := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    have h := bernoulliFun_eval_half (k + 1)
    rw [bernoulliFun, Polynomial.eval_map] at h
    have h2' : (2 : ℝ)⁻¹ = algebraMap ℚ ℝ ((2 : ℚ)⁻¹) := by norm_num
    rw [h2', Polynomial.eval₂_at_apply] at h
    change (((Polynomial.bernoulli (k + 1)).eval (2⁻¹ : ℚ) : ℚ) : ℝ) = _ at h
    rw [pow_succ] at h
    field_simp at h ⊢
    linear_combination h
  let b : PrimeIntegral p :=
    ⟨bernoulli (k + 1), padicValuation_bernoulli_le_one hpk (by omega) (by omega)⟩
  have hB0 : bernoulliAt hpk (k + 1) (by omega) 0 = b := by
    apply Subtype.ext
    simp [coe_bernoulliAt, b]
  have hBh : bernoulliAt hpk (k + 1) (by omega) half = half ^ k * b - b := by
    apply Subtype.ext
    simpa [coe_bernoulliAt, half, integralInv, b, inv_pow] using hb
  rw [hB0, hBh] at h
  simp only [map_zero, add_zero, map_sub, map_mul, map_pow, hhalf, inv_pow] at h
  change _ = ((2 : ZMod p) ^ k)⁻¹ * (bernoulli (k + 1) : ZMod p) -
    (bernoulli (k + 1) : ZMod p) - (bernoulli (k + 1) : ZMod p) at h
  linear_combination h

private lemma quadratic_half_sum {p k : ℕ} [Fact p.Prime] (hpk : p = 2 * k + 1)
    (hk : 1 < k) (h : ℤ)
    (hweight : ∑ j : ZMod p, quadraticChar (ZMod p) j * (j.val : ℤ) = -(p : ℤ) * h) :
    ∑ j ∈ range (k + 1), quadraticChar (ZMod p) (j : ZMod p) =
      (2 - quadraticChar (ZMod p) 2) * h := by
  let χ := quadraticChar (ZMod p)
  have h2 : (2 : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff 2 p).mp (fun h ↦ by
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega)
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  let S : ℤ := ∑ j : ZMod p, χ j * (j.val : ℤ)
  let Q : ℤ := ∑ j ∈ range (k + 1), χ (j : ZMod p)
  have hlow : ∑ j : ZMod p, (if j.val < k + 1 then χ j else 0) = Q := by
    rw [sum_zmod_eq_range]
    simp_rw [← sum_filter]
    have aux (j : ℕ) (hj : j < p) : (j : ZMod p).val = j := ZMod.val_natCast_of_lt hj
    congr 1
    ext j
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hj, h⟩
      simpa only [aux j hj] using h
    · intro h
      exact ⟨by omega, by simpa only [aux j (by omega)] using h⟩
  have hu : ∑ j : ZMod p, (if j.val < k + 1 then 0 else χ j) = -Q := by
    have hsum := quadraticChar_sum_zero (F := ZMod p) hchar
    rw [← hlow, eq_neg_iff_add_eq_zero, ← sum_add_distrib]
    convert hsum using 1
    apply sum_congr rfl
    intro j _
    split_ifs <;> simp [χ]
  have hval (j : ZMod p) : ((2 * j : ZMod p).val : ℤ) =
      2 * (j.val : ℤ) - if j.val < k + 1 then 0 else (p : ℤ) := by
    have hj := j.val_lt
    rw [ZMod.val_mul, show (2 : ZMod p).val = 2 from ZMod.val_natCast_of_lt (show 2 < p by omega)]
    split_ifs with hj'
    · rw [Nat.mod_eq_of_lt (by omega)]
      push_cast
      ring
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
  let e := Equiv.mulLeft₀ (2 : ZMod p) h2
  have hperm : (∑ j : ZMod p, χ (2 * j) * ((2 * j : ZMod p).val : ℤ)) = S :=
    Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  have hsquare : χ 2 * χ 2 = 1 := by
    simpa only [pow_two] using quadraticChar_sq_one h2
  have heq : χ 2 * S = ∑ j : ZMod p, χ j * ((2 * j : ZMod p).val : ℤ) := by
    rw [← hperm, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [map_mul, mul_assoc (χ 2) (χ j), ← mul_assoc (χ 2) (χ 2), hsquare, one_mul]
  have hreplace : ∑ j : ZMod p, χ j * ((2 * j : ZMod p).val : ℤ) = 2 * S + p * Q := by
    simp_rw [hval, mul_sub, sum_sub_distrib, mul_left_comm (χ _) 2, ← mul_sum]
    have hterm (j : ZMod p) :
        χ j * (if j.val < k + 1 then 0 else (p : ℤ)) =
          (p : ℤ) * (if j.val < k + 1 then 0 else χ j) := by
      split_ifs <;> ring
    simp_rw [hterm, ← mul_sum, hu]
    change 2 * S - p * -Q = _
    ring
  change S = _ at hweight
  rw [hreplace, hweight] at heq
  change Q = _
  apply mul_left_cancel₀ (a := (p : ℤ)) (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  linear_combination -heq

private lemma bernoulli_congruence_of_weight {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    (h3 : p % 4 = 3) (h : ℕ)
    (hweight : ∑ j : ZMod p, quadraticChar (ZMod p) j * (j.val : ℤ) = -(p : ℤ) * h) :
    (p : ℤ) ∣ ((h : ℚ) + 2 * bernoulli ((p + 1) / 2)).num := by
  let k := p / 2
  have hpk : p = 2 * k + 1 := by dsimp [k]; omega
  have hk : 1 < k := by omega
  have hn : (p + 1) / 2 = k + 1 := by omega
  let χ := quadraticChar (ZMod p)
  let c : ZMod p := (χ 2 : ℤ)
  let b : PrimeIntegral p :=
    ⟨bernoulli (k + 1), padicValuation_bernoulli_le_one hpk (by omega) (by omega)⟩
  have hred (j : ZMod p) : (χ j : ZMod p) = j ^ k := by
    simpa only [ZMod.card, k] using
      quadraticChar_eq_pow_of_char_ne_two' (by rw [ZMod.ringChar_zmod_n]; omega) j
  have hc : c = (2 : ZMod p) ^ k := hred 2
  have h2 : (2 : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff 2 p).mp (fun h ↦ by
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega)
  have hcd : c = 1 ∨ c = -1 := by
    rcases quadraticChar_dichotomy h2 with he | he
    · left; simp [c, χ, he]
    · right; simp [c, χ, he]
  have hci : c⁻¹ = c := by rcases hcd with he | he <;> simp [he]
  have hcn : 2 - c ≠ 0 := by
    rcases hcd with he | he
    · rw [he]; norm_num
    · rw [he, sub_neg_eq_add, show (2 : ZMod p) + 1 = 3 by norm_num]
      exact mt (ZMod.natCast_eq_zero_iff 3 p).mp (fun h ↦ by
        have := Nat.le_of_dvd (by decide : 0 < 3) h
        omega)
  have hsum := congrArg (fun t : ℤ ↦ (t : ZMod p)) (quadratic_half_sum hpk hk h hweight)
  push_cast at hsum
  change ∑ j ∈ range (k + 1), (χ (j : ZMod p) : ZMod p) = (2 - c) * (h : ZMod p) at hsum
  simp_rw [hred] at hsum
  have hb := bernoulli_half_sum hpk hk
  change _ = _ * reduceAt p b - 2 * reduceAt p b at hb
  rw [hsum, ← hc, hci] at hb
  have hkz : (k + 1 : ZMod p) * 2 = 1 := by
    have hh := congrArg (fun t : ℕ ↦ (t : ZMod p)) hpk
    push_cast at hh
    rw [ZMod.natCast_self] at hh
    linear_combination -hh
  have hzero : (h : ZMod p) + 2 * reduceAt p b = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hcn
    linear_combination 2 * hb - ((2 - c) * (h : ZMod p)) * hkz
  let q : PrimeIntegral p := h + ((2 : ℕ) : PrimeIntegral p) * b
  have hq : (q : ℚ) = (h : ℚ) + 2 * bernoulli ((p + 1) / 2) := by
    simp only [q, b, hn, Subring.coe_add, Subring.coe_mul, Subring.coe_natCast]
    rfl
  have hqz : reduceAt p q = 0 := by
    dsimp only [q]
    rw [map_add, map_mul, map_natCast, map_natCast]
    exact hzero
  change (((q : ℚ) : ZMod p)) = 0 at hqz
  rw [Rat.cast_def] at hqz
  have hden : ((q : ℚ).den : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp (Rat.padicValuation_le_one_iff.mp q.property)
  rw [← hq, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact (div_eq_zero_iff.mp hqz).resolve_right hden

private abbrev modFour {p : ℕ} : ZMod (4 * p) →+* ZMod 4 :=
  ZMod.castHom (dvd_mul_right 4 p) (ZMod 4)

private abbrev modPrime (p : ℕ) : ZMod (4 * p) →+* ZMod p :=
  ZMod.castHom (dvd_mul_left p 4) (ZMod p)

private lemma chineseRemainder_apply {p : ℕ} (hc : Nat.Coprime 4 p) (j : ZMod (4 * p)) :
    ZMod.chineseRemainder hc j = (modFour j, modPrime p j) := by
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective j
  simp only [map_intCast]
  rfl

private def chiFourPrime (p : ℕ) [Fact p.Prime] (hc : Nat.Coprime 4 p) :
    DirichletCharacter ℤ (4 * p) where
  toFun j := ZMod.χ₄ (modFour j) * quadraticChar (ZMod p) (modPrime p j)
  map_one' := by simp
  map_mul' a b := by simp only [map_mul]; ring
  map_nonunit' j hj := by
    have h : ¬ IsUnit (modFour j, modPrime p j) := by
      rw [← chineseRemainder_apply hc j]
      intro hu
      have hv := hu.map (ZMod.chineseRemainder hc).symm.toMonoidHom
      change IsUnit ((ZMod.chineseRemainder hc).symm (ZMod.chineseRemainder hc j)) at hv
      exact hj (by simpa only [RingEquiv.symm_apply_apply] using hv)
    rw [Prod.isUnit_iff, not_and_or] at h
    rcases h with h | h
    · rw [ZMod.χ₄.map_nonunit h, zero_mul]
    · rw [(quadraticChar (ZMod p)).map_nonunit h, mul_zero]

private lemma chiFourPrime_apply {p : ℕ} [Fact p.Prime] (hc : Nat.Coprime 4 p)
    (j : ZMod (4 * p)) :
    chiFourPrime p hc j = ZMod.χ₄ (modFour j) * quadraticChar (ZMod p) (modPrime p j) := rfl

private lemma stdAddChar_scaled {a b N : ℕ} [NeZero a] [NeZero b] [NeZero N]
    (hN : N = a * b) (j : ZMod N) :
    ZMod.stdAddChar ((b : ZMod N) * j) =
      ZMod.stdAddChar (ZMod.castHom (hN ▸ dvd_mul_right a b) (ZMod a) j) := by
  subst N
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective j
  rw [map_intCast, ← Int.cast_natCast, ← Int.cast_mul, ZMod.stdAddChar_coe,
    ZMod.stdAddChar_coe]
  push_cast
  congr 1
  have hb : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne b)
  field_simp [hb]

private lemma chiFour_dft (j : ZMod 4) :
    dft (fun i : ZMod 4 ↦ (ZMod.χ₄ i : ℂ)) j = (-2 * Complex.I) * (ZMod.χ₄ j : ℂ) := by
  have h : ZMod.stdAddChar (1 : ZMod 4) = Complex.I := by
    rw [← Int.cast_one, ZMod.stdAddChar_coe]
    push_cast
    rw [show (2 * (Real.pi : ℂ) * Complex.I * 1 / 4) = Real.pi / 2 * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I]
  have h3 : ZMod.stdAddChar (3 : ZMod 4) = -Complex.I := by
    rw [show (3 : ZMod 4) = 1 + 1 + 1 by decide,
      AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, h, ← sq, Complex.I_sq, neg_one_mul]
  have hsum : dft (fun i : ZMod 4 ↦ (ZMod.χ₄ i : ℂ)) j =
      ZMod.stdAddChar (-j) - ZMod.stdAddChar j := by
    rw [ZMod.dft_apply, sum_zmod_eq_range]
    simp only [sum_range_succ, sum_range_zero]
    have h0 : ZMod.χ₄ (0 : ZMod 4) = 0 := by decide
    have h2 : ZMod.χ₄ (2 : ZMod 4) = 0 := by decide
    have hh3 : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
    norm_num only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, h0, map_one, h2, hh3,
      smul_eq_mul, Int.cast_zero, Int.cast_one, Int.cast_neg, mul_zero, mul_one, mul_neg,
      zero_add, add_zero, one_mul, sub_eq_add_neg]
    rw [show (3 : ZMod 4) = -1 by decide, neg_one_mul, neg_neg]
  rw [hsum]
  have e0 : -(0 : ZMod 4) = 0 := neg_zero
  have e1 : -(1 : ZMod 4) = 3 := by decide
  have e2 : -(2 : ZMod 4) = 2 := by decide
  have e3 : -(3 : ZMod 4) = 1 := by decide
  have hcases : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have hj := hcases j
  rcases hj with rfl | rfl | rfl | rfl
  · rw [e0, sub_self, show ZMod.χ₄ (0 : ZMod 4) = 0 by decide]; simp
  · rw [e1, h3, h, map_one]; push_cast; ring
  · rw [e2, sub_self, show ZMod.χ₄ (2 : ZMod 4) = 0 by decide]; simp
  · rw [e3, h, h3, show ZMod.χ₄ (3 : ZMod 4) = -1 by decide]; push_cast; ring

private lemma chiFourPrime_dft {p : ℕ} [Fact p.Prime] [NeZero (4 * p)]
    (hc : Nat.Coprime 4 p) (h1 : p % 4 = 1) (hp3 : 3 < p) :
    dft ((chiFourPrime p hc).ringHomComp (Int.castRingHom ℂ) : ZMod (4 * p) → ℂ) =
      fun j ↦ (-Complex.I * (Real.sqrt (4 * p : ℕ) : ℝ)) *
        ((chiFourPrime p hc).ringHomComp (Int.castRingHom ℂ)) j := by
  let χ := (chiFourPrime p hc).ringHomComp (Int.castRingHom ℂ)
  let ψ : ZMod 4 → ℂ := fun i ↦ (ZMod.χ₄ i : ℂ)
  let e := ZMod.chineseRemainder hc
  have hp : p.Prime := Fact.out
  have hp4 : (p : ZMod 4) = 1 := (ZMod.natCast_eq_natCast_iff' p 1 4).mpr (by omega)
  have h4p : (4 : ZMod p) ≠ 0 := by
    exact mt (ZMod.natCast_eq_zero_iff _ _).mp (fun h ↦ by
      have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (n := 2) (by simpa using h)
      have := Nat.le_of_dvd (by decide) h2
      omega)
  have h2p : (2 : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff 2 p).mp (fun hd ↦ by
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega)
  have hch4 : quadraticComplex p 4 = 1 := by
    rw [quadraticComplex_apply, show (4 : ZMod p) = 2 ^ 2 by ring,
      quadraticChar_sq_one' h2p, Int.cast_one]
  let e' : (ZMod 4 × ZMod p) ≃ ZMod (4 * p) :=
    (Equiv.prodCongr (Equiv.refl _) (Equiv.mulLeft₀ _ h4p)).trans e.symm.toEquiv
  have he (i : ZMod 4) (j : ZMod p) :
      e' (i, j) = p * (i.val : ZMod (4 * p)) + 4 * (j.val : ZMod (4 * p)) := by
    apply e.injective
    rw [show e (e' (i, j)) = (i, 4 * j) from e.apply_symm_apply _,
      chineseRemainder_apply hc]
    simp only [map_add, map_mul, map_natCast, map_ofNat, hp4, one_mul, ZMod.natCast_self,
      zero_mul, zero_add, ZMod.natCast_zmod_val]
    rw [show (4 : ZMod 4) = 0 by decide, zero_mul, add_zero]
  have hχ (i : ZMod 4) (j : ZMod p) : χ (e' (i, j)) = ψ i * quadraticComplex p j := by
    have hf : (modFour (e' (i, j)), modPrime p (e' (i, j))) = (i, 4 * j) :=
      (chineseRemainder_apply hc _).symm.trans (e.apply_symm_apply (i, 4 * j))
    have hfour : modFour (e' (i, j)) = i := congrArg Prod.fst hf
    have hp' : modPrime p (e' (i, j)) = 4 * j := congrArg Prod.snd hf
    change ((chiFourPrime p hc (e' (i, j)) : ℤ) : ℂ) = _
    rw [chiFourPrime_apply, Int.cast_mul, hfour, hp', ← quadraticComplex_apply, map_mul,
      hch4, one_mul]
  funext j
  change dft (χ : ZMod (4 * p) → ℂ) j = _
  rw [ZMod.dft_apply, ← Fintype.sum_equiv e' _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  have hk (i : ZMod 4) (u : ZMod p) :
      ZMod.stdAddChar (-(e' (i, u) * j)) =
        ZMod.stdAddChar (-(i * modFour j)) * ZMod.stdAddChar (-(u * modPrime p j)) := by
    rw [he, add_mul, neg_add, AddChar.map_add_eq_mul]
    simp only [mul_assoc, ← mul_neg]
    have hscale₄ (z : ZMod (4 * p)) :
        ZMod.stdAddChar ((4 : ZMod (4 * p)) * z) = ZMod.stdAddChar (modPrime p z) :=
      stdAddChar_scaled (a := p) (b := 4) (Nat.mul_comm _ _) z
    rw [stdAddChar_scaled (a := 4) (b := p) rfl, hscale₄]
    simp only [map_neg, map_mul, map_natCast, ZMod.natCast_zmod_val]
  simp_rw [hk, hχ, smul_eq_mul]
  have hterm (i : ZMod 4) (u : ZMod p) :
      (ZMod.stdAddChar (-(i * modFour j)) * ZMod.stdAddChar (-(u * modPrime p j))) *
          (ψ i * quadraticComplex p u) =
        (ZMod.stdAddChar (-(i * modFour j)) * ψ i) *
          (ZMod.stdAddChar (-(u * modPrime p j)) * quadraticComplex p u) := by ring
  simp_rw [hterm, ← mul_sum, ← sum_mul]
  have hd₄ := ZMod.dft_apply ψ (modFour j)
  have hdp := ZMod.dft_apply (quadraticComplex p : ZMod p → ℂ) (modPrime p j)
  simp only [smul_eq_mul] at hd₄ hdp
  rw [← hd₄, ← hdp, chiFour_dft, quadraticComplex_fourier (by omega),
    quadraticComplex_neg (by omega), ZMod.χ₄_nat_one_mod_four h1,
    gaussSum_quadraticChar_stdAddChar_of_mod_four_eq_one h1]
  have hs : Real.sqrt (4 * p : ℕ) = 2 * Real.sqrt p := by
    push_cast
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  change _ = _ * (((chiFourPrime p hc) j : ℤ) : ℂ)
  rw [chiFourPrime_apply, Int.cast_mul, hs, quadraticComplex_apply]
  push_cast
  ring

private lemma sum_range_pairs {A : Type*} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) :
    ∑ i ∈ range (2 * n), f i = ∑ i ∈ range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, sum_range_succ, sum_range_succ,
      sum_range_succ, ih, add_assoc]

private lemma chiFourPrime_weight {p : ℕ} [Fact p.Prime] [NeZero (4 * p)]
    (hc : Nat.Coprime 4 p) (h1 : p % 4 = 1) :
    ∑ j : ZMod (4 * p), chiFourPrime p hc j * (j.val : ℤ) =
      -(2 * (p : ℤ)) * ∑ i ∈ range p, (-1 : ℤ) ^ i *
        quadraticChar (ZMod p) ((2 * i + 1 : ℕ) : ZMod p) := by
  let χ := chiFourPrime p hc
  have hval (n : ℕ) :
      χ n = ZMod.χ₄ (n : ZMod 4) * quadraticChar (ZMod p) n := by
    change ZMod.χ₄ (modFour (n : ZMod (4 * p))) *
      quadraticChar (ZMod p) (modPrime p (n : ZMod (4 * p))) = _
    rw [map_natCast (modFour (p := p)), map_natCast (modPrime p)]
  have h4 (a : ZMod 4) : ZMod.χ₄ (a + 2) = -ZMod.χ₄ a := by decide +revert
  have hshift (n : ℕ) : χ (n + 2 * p : ℕ) = -χ n := by
    rw [hval, hval]
    have hp4 : (p : ZMod 4) = 1 := (ZMod.natCast_eq_natCast_iff' p 1 4).mpr (by omega)
    push_cast
    rw [hp4, mul_one, ZMod.natCast_self, mul_zero, add_zero, h4, neg_mul]
  have hsum : ∑ j : ZMod (4 * p), χ j * (j.val : ℤ) =
      ∑ i ∈ range (4 * p), χ i * (i : ℤ) := by
    rw [sum_zmod_eq_range]
    apply sum_congr rfl
    intro i hi
    rw [ZMod.val_natCast_of_lt (mem_range.mp hi)]
  rw [hsum]
  have hsplit : range (4 * p) = range (2 * p + 2 * p) := by congr 1; omega
  rw [hsplit, sum_range_add, ← sum_add_distrib]
  have hterm (i : ℕ) : χ i * (i : ℤ) + χ (2 * p + i : ℕ) * ((2 * p + i : ℕ) : ℤ) =
      -(2 * (p : ℤ)) * χ i := by
    rw [Nat.add_comm (2 * p) i, hshift]
    push_cast
    ring
  simp_rw [hterm, ← mul_sum]
  congr 1
  rw [sum_range_pairs]
  apply sum_congr rfl
  intro i _
  rw [hval, hval, ZMod.χ₄_nat_eq_if_mod_four, ite_eq_left (by omega),
    zero_mul, zero_add, ZMod.χ₄_eq_neg_one_pow (by omega),
    show (2 * i + 1) / 2 = i by omega]

private lemma euler_alternating_sum {p k m : ℕ} [Fact p.Prime] (hpk : p = 2 * k + 1)
    (hkm : k = 2 * m) (hm : 0 < m) :
    ∑ i ∈ range p, (-1 : ZMod p) ^ i * ((2 * i + 1 : ℕ) : ZMod p) ^ k =
      (chapter5EulerEven m : ZMod p) := by
  have hp : p.Prime := Fact.out
  have h4p : ¬ p ∣ 4 := fun h ↦ by have := Nat.le_of_dvd (by decide) h; omega
  have h4 : (4 : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp h4p
  have hpz : (p : ZMod p) = 0 := ZMod.natCast_self p
  let q := integralInv p 4 (by decide) h4p
  have hq : reduceAt p q = (4 : ZMod p)⁻¹ := by
    simpa [q] using reduce_integralInv p 4 (by decide) h4p
  have hkz : 2 * (k : ZMod p) + 1 = 0 := by
    have h := congrArg (fun n : ℕ ↦ (n : ZMod p)) hpk
    push_cast at h
    rwa [hpz, eq_comm] at h
  have ha : reduceAt p (((k + 1 : ℕ) : PrimeIntegral p) + q) = reduceAt p (3 * q) := by
    simp only [map_add, map_natCast, hq, Nat.cast_add, Nat.cast_one, map_mul, map_ofNat, map_one]
    field_simp
    linear_combination 2 * hkz
  have hb : reduceAt p ((k : PrimeIntegral p) + 3 * q) = reduceAt p q := by
    simp only [map_add, map_natCast, hq, map_mul, map_ofNat]
    field_simp
    linear_combination 2 * hkz
  let B := bernoulliAt hpk (k + 1) (by omega)
  have hd₁ := bernoulli_difference hpk k (by omega) (k + 1) q
  have hd₃ := bernoulli_difference hpk k (by omega) k (3 * q)
  change _ = reduceAt p (B ((k + 1 : ℕ) + q)) - reduceAt p (B q) at hd₁
  change _ = reduceAt p (B (k + 3 * q)) - reduceAt p (B (3 * q)) at hd₃
  have hc₁ : reduceAt p (B ((k + 1 : ℕ) + q)) = reduceAt p (B (3 * q)) :=
    reduce_bernoulliAt_congr hpk _ _ _ _ ha
  have hc₃ : reduceAt p (B (k + 3 * q)) = reduceAt p (B q) :=
    reduce_bernoulliAt_congr hpk _ _ _ _ hb
  rw [hc₁] at hd₁
  rw [hc₃] at hd₃
  have hq3 : B (3 * q) = -B q := by
    apply Subtype.ext
    simp only [B, coe_bernoulliAt, Subring.coe_neg, Subring.coe_mul]
    change (Polynomial.bernoulli (k + 1)).eval (3 * (4 : ℚ)⁻¹) =
      -(Polynomial.bernoulli (k + 1)).eval (4⁻¹ : ℚ)
    rw [show (3 * (4 : ℚ)⁻¹) = 1 - 4⁻¹ by norm_num, Polynomial.bernoulli_eval_one_sub,
      (show Odd (k + 1) from ⟨m, by omega⟩).neg_one_pow, neg_one_mul]
  have heval : (4 : PrimeIntegral p) ^ (k + 1) * B q =
      -(k + 1 : PrimeIntegral p) * (chapter5EulerEven m : PrimeIntegral p) := by
    apply Subtype.ext
    simp only [B, Subring.coe_mul, Subring.coe_pow, Subring.coe_neg,
      Subring.coe_add, Subring.coe_natCast, Subring.coe_one, Subring.coe_intCast, coe_bernoulliAt]
    change (4 : ℚ) ^ (k + 1) * (Polynomial.bernoulli (k + 1)).eval (4⁻¹ : ℚ) =
      -((k : ℚ) + 1) * (chapter5EulerEven m : ℚ)
    rw [hkm, ← one_div, bernoulli_eval_quarter_eq_chapter5EulerEven (k := m)]
    push_cast
    field_simp
  have he := congrArg (reduceAt p) heval
  simp only [map_mul, map_pow, map_ofNat, map_neg, map_add, map_natCast, map_one,
    map_intCast] at he
  rw [hq3, map_neg] at hd₁ hd₃
  rw [hq] at hd₁
  have hc (i : ℕ) (a : ℕ) :
      ((4 * i + a : ℕ) : ZMod p) ^ k =
        (4 : ZMod p) ^ k * ((i : ZMod p) + (a : ZMod p) * (4 : ZMod p)⁻¹) ^ k := by
    rw [← mul_pow]
    congr 1
    push_cast
    field_simp
  have hg : ∑ i ∈ range p, (-1 : ZMod p) ^ i * ((2 * i + 1 : ℕ) : ZMod p) ^ k =
      (4 : ZMod p) ^ k *
        ((∑ j ∈ range (k + 1), ((j : ZMod p) + (4 : ZMod p)⁻¹) ^ k) -
          ∑ j ∈ range k, ((j : ZMod p) + 3 * (4 : ZMod p)⁻¹) ^ k) := by
    have hrange : range p = range (2 * k + 1) := congrArg range hpk
    rw [hrange, sum_range_succ, sum_range_pairs, mul_sub, mul_sum, mul_sum, sum_range_succ,
      add_sub_right_comm, ← sum_sub_distrib]
    congr 1
    · apply sum_congr rfl
      intro i _
      rw [show 2 * (2 * i) + 1 = 4 * i + 1 by omega,
        show 2 * (2 * i + 1) + 1 = 4 * i + 3 by omega, hc, hc,
        (show Even (2 * i) from ⟨i, by omega⟩).neg_one_pow,
        (show Odd (2 * i + 1) from ⟨i, rfl⟩).neg_one_pow]
      simp
      ring
    · rw [show 2 * (2 * k) + 1 = 4 * k + 1 by omega, hc,
        (show Even (2 * k) from ⟨k, by omega⟩).neg_one_pow, one_mul, Nat.cast_one, one_mul]
  rw [hg]
  have hne : (k + 1 : ZMod p) ≠ 0 := by
    intro h
    have h' : (1 : ZMod p) = 0 := by linear_combination 2 * h - hkz
    exact one_ne_zero h'
  apply mul_left_cancel₀ (a := (k + 1 : ZMod p)) hne
  simp only [map_mul, map_ofNat, hq] at hd₃
  rw [pow_succ] at he
  linear_combination ((4 : ZMod p) ^ k) * (hd₁ - hd₃) - he

private lemma euler_congruence_of_weight {p : ℕ} [Fact p.Prime] [NeZero (4 * p)]
    (hp3 : 3 < p) (h1 : p % 4 = 1) (hc : Nat.Coprime 4 p) (h : ℕ)
    (hweight : ∑ j : ZMod (4 * p), chiFourPrime p hc j * (j.val : ℤ) =
      -(4 * (p : ℤ)) * (h : ℤ)) :
    (p : ℤ) ∣ 2 * (h : ℤ) - chapter5EulerEven ((p - 1) / 4) := by
  let k := p / 2
  let m := (p - 1) / 4
  have hpk : p = 2 * k + 1 := by dsimp [k]; omega
  have hkm : k = 2 * m := by dsimp [k, m]; omega
  have hm : 0 < m := by dsimp [m]; omega
  rw [chiFourPrime_weight hc h1] at hweight
  have hsum : (∑ i ∈ range p, (-1 : ℤ) ^ i *
        quadraticChar (ZMod p) ((2 * i + 1 : ℕ) : ZMod p)) = 2 * (h : ℤ) := by
    have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    apply mul_left_cancel₀ (a := -(2 * (p : ℤ))) (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hpz))
    linear_combination hweight
  have he := congrArg (fun a : ℤ ↦ (a : ZMod p)) hsum
  push_cast at he
  have hpow (j : ZMod p) : (quadraticChar (ZMod p) j : ZMod p) = j ^ k := by
    simpa only [ZMod.card, k] using
      quadraticChar_eq_pow_of_char_ne_two' (by rw [ZMod.ringChar_zmod_n]; omega) j
  simp_rw [hpow] at he
  have hEuler := euler_alternating_sum hpk hkm hm
  push_cast at hEuler
  rw [hEuler] at he
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact sub_eq_zero.mpr he.symm

/-- **Class number congruences for $\mathbb{Q}(\sqrt{-p})$.** Let $p > 3$ be a prime and let $K$
be a number field of degree $2$ over $\mathbb{Q}$ that contains a square root of $-p$, with class
number $h$. Let $B_n$ be the Bernoulli numbers, $t/(e^t - 1) = \sum_n B_n t^n/n!$, and $E_n$ the
Euler numbers, $2/(e^t + e^{-t}) = \sum_n E_n t^n/n!$ (so $E_2 = -1$). If $p \equiv 3 \pmod 4$,
then $p$ divides the numerator, in lowest terms, of the rational number $h + 2B_{(p+1)/2}$. If
$p \equiv 1 \pmod 4$, then $p$ divides the integer $2h - E_{(p-1)/2}$.

Since the denominator of $B_{(p+1)/2}$ is prime to $p$ for $p > 3$ (von Staudt–Clausen) and $p$
is odd, these are the congruences $h \equiv -2B_{(p+1)/2} \pmod p$ and
$h \equiv E_{(p-1)/2}/2 \pmod p$.

Source: Akihiro Goto, *Congruence Relations Connecting Tate-Shafarevich Groups with
Bernoulli-Hurwitz Numbers by Elliptic Gauss Sums in the Eisenstein Integers Case*, INTEGERS 26
(2026), Article A112, Theorem 1 (`integers-2026-A112-thm-1`), quoting [5]. -/
public theorem classNumber_sqrt_neg_prime_congr_bernoulli_euler (p : ℕ) (hp : p.Prime)
    (hp3 : 3 < p) (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) (hsqrt : ∃ x : K, x ^ 2 = -(p : K)) :
    (p % 4 = 3 →
      (p : ℤ) ∣ ((NumberField.classNumber K : ℚ) + 2 * bernoulli ((p + 1) / 2)).num) ∧
    (p % 4 = 1 →
      (p : ℤ) ∣ 2 * (NumberField.classNumber K : ℤ) - chapter5EulerEven ((p - 1) / 4)) := by
  let instLocalAuto2 : Fact p.Prime := ⟨hp⟩
  let instLocalAuto3 : NeZero (4 * p) := ⟨Nat.mul_ne_zero (by decide) hp.ne_zero⟩
  obtain ⟨x, hx⟩ := hsqrt
  obtain ⟨hr, hc⟩ := imaginary_signature hp hdeg hx
  have hreg := regulator_eq_one_of_signature hr hc
  have ht := imaginary_torsion_order hp hp3 hdeg hx
  have hD := quadratic_discriminant hp hdeg hx
  constructor
  · intro h3
    rw [ite_eq_left h3] at hD
    have hχ : (quadraticComplex p).Odd := by
      change quadraticComplex p (-1) = -1
      rw [quadraticComplex_neg (by omega), ZMod.χ₄_nat_three_mod_four h3, Int.cast_neg,
        Int.cast_one, map_one, mul_one]
    have hfour : dft (quadraticComplex p : ZMod p → ℂ) =
        fun j ↦ (-Complex.I * (Real.sqrt p : ℝ)) * quadraticComplex p j := by
      funext j
      rw [quadraticComplex_fourier (by omega), quadraticComplex_neg (by omega),
        ZMod.χ₄_nat_three_mod_four h3, gaussSum_quadraticChar_stdAddChar_of_mod_four_eq_three h3]
      push_cast
      ring
    have h := classNumber_eq_character_sum hdeg hr hc hreg ht
      (N := p) (by simp [hD]) hχ (fun n ↦ by rw [hD]; exact char_three_kronecker hp3 h3 n) hfour
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hh : ∑ j : ZMod p, quadraticComplex p j * (j.val : ℂ) =
        -(p : ℂ) * (classNumber K : ℂ) := by
      have he := (eq_div_iff hpC).mp h
      linear_combination he
    simp only [quadraticComplex_apply] at hh
    exact bernoulli_congruence_of_weight hp3 h3 (classNumber K) (by exact_mod_cast hh)
  · intro h1
    rw [ite_eq_right (by omega)] at hD
    have hcop : Nat.Coprime 4 p := by
      rw [show 4 = 2 * 2 by decide, Nat.coprime_mul_iff_left, and_self, Nat.coprime_two_left]
      exact hp.odd_of_ne_two (by omega)
    let χ : DirichletCharacter ℂ (4 * p) := (chiFourPrime p hcop).ringHomComp (Int.castRingHom ℂ)
    have hχ : χ.Odd := by
      change ((chiFourPrime p hcop (-1) : ℤ) : ℂ) = -1
      have hp2 : p ≠ 2 := by omega
      rw [chiFourPrime_apply]
      simp only [map_neg (modFour (p := p)), map_one (modFour (p := p)),
        map_neg (modPrime p), map_one (modPrime p)]
      rw [quadraticChar_neg_one (by rwa [ZMod.ringChar_zmod_n] : ringChar (ZMod p) ≠ 2),
        ZMod.card, ZMod.χ₄_nat_one_mod_four h1]
      norm_num [show ZMod.χ₄ (-1 : ZMod 4) = -1 by decide]
    have hN : (discr K).natAbs = 4 * p := by
      rw [hD, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]
      rfl
    have h := classNumber_eq_character_sum hdeg hr hc hreg ht hN hχ (fun n ↦ by
      change ((chiFourPrime p hcop n : ℤ) : ℂ) = _
      rw [hD]
      simp only [chiFourPrime_apply, map_natCast, char_one_kronecker hp3 h1])
      (chiFourPrime_dft hcop h1 hp3)
    have hN' : ((4 * p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
    have hh : ∑ j : ZMod (4 * p), χ j * (j.val : ℂ) =
        -(4 * (p : ℂ)) * (classNumber K : ℂ) := by
      have he := (eq_div_iff hN').mp h
      push_cast at he
      linear_combination he
    have hh' : ∑ j : ZMod (4 * p), ((chiFourPrime p hcop j : ℤ) : ℂ) * (j.val : ℂ) =
        -(4 * (p : ℂ)) * (classNumber K : ℂ) := hh
    exact euler_congruence_of_weight hp3 h1 hcop (classNumber K) (by exact_mod_cast hh')

end MetaMathlibExt
