/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import MathlibExt.NumberTheory.LucasSequence
public import MathlibExt.NumberTheory.PrimitiveDivisor
public import MathlibExt.NumberTheory.Recurrences.LucasDiscriminantGcd
public import MathlibExt.NumberTheory.Recurrences.LucasParityDivisibility
public import MathlibExt.NumberTheory.Recurrences.LucasRecurrenceShift
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceAddition
public import MathlibExt.NumberTheory.Recurrences.DegenerateLucasParameters
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceFirstKind
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceModThree
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceModTwo
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceNegation
public import MathlibExt.NumberTheory.Recurrences.NondegenerateLucasPair
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityGcdLucasUTwoMulDivPEqOne
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityIsLucasFrobeniusPseudoprimeOfIsEulerLucasPseudoprime
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityStrongOddRank
public import MathlibExt.NumberTheory.Recurrences.LucasOddMultipleDivisibility
public import MathlibExt.NumberTheory.Recurrences.LucasDiscriminantCoprimality
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityLucasUCompositeOfDiscrPos
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityIsLucasFrobeniusPseudoprimeOfIsStrongLucasPseudoprime
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityIsStrongLucasPseudoprimeNatAbsLucasU
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityIsLucasPseudoprimeNatAbsLucasUTwoMulDiv
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityLucasRankOfAppearanceProperties
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityLucasUPseudoprimeCandidatesJacobiSym
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityLucasUTwoMulDivIsLucasPseudoprimeOfQEqOneOrNegOne
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityLucasRankOfAppearanceEqLcmAndIsSuperPseudoprimeIff
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityIsSuperPseudoprimeOfLucasRankOfAppearanceEq

import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import MathlibExt.NumberTheory.FermatNumbersModPrime
import MathlibExt.NumberTheory.Recurrences.LucasBinetFormula
import MathlibExt.NumberTheory.Recurrences.LucasDoublingDivisibility

/-! # Frobenius pseudoprimes in arithmetic progressions

For a nondegenerate Lucas pair with second parameter ±1 and coprime positive integers
`a` and `b`, `MetaMathlibExt.infinite_frobenius_pseudoprimes_modEq` proves that infinitely
many Frobenius pseudoprimes are congruent to `b` modulo `a`.

The proof chooses an arbitrarily large prime `p` in a refined progression. It multiplies
`p` by a cyclotomic factor of a Lucas term that is congruent to one modulo `a`. The ranks
of the prime divisors of this factor give the congruences needed for the Euler–Lucas test.

## References

* Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
  INTEGERS 25 (2025), Article A107, Theorem 4.6.
-/

namespace MetaMathlibExt

open Polynomial
open scoped Polynomial

private lemma reverse_cyclotomic_int {n : ℕ} (hn : 1 < n) :
    (cyclotomic n ℤ).reverse = cyclotomic n ℤ := by
  let ζ := Complex.exp (2 * ↑Real.pi * Complex.I / ↑n)
  have hn₀ : 0 < n := by omega
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn₀.ne'
  have hζ₀ := hζ.ne_zero hn₀.ne'
  let invRoot : Invertible ζ := invertibleOfNonzero hζ₀
  have hev : eval₂ (Int.castRingHom ℂ) ζ (cyclotomic n ℤ) = 0 := by
    rw [← eval_map, map_cyclotomic]
    exact (isRoot_cyclotomic_iff_charZero hn₀).mpr hζ
  have hrev : eval₂ (Int.castRingHom ℂ) ζ⁻¹ (cyclotomic n ℤ).reverse = 0 := by
    have h := eval₂_reverse_mul_pow (Int.castRingHom ℂ) ζ (cyclotomic n ℤ)
    rw [invOf_eq_inv, hev, mul_eq_zero] at h
    exact h.resolve_right (pow_ne_zero _ hζ₀)
  have hmonic : (cyclotomic n ℤ).reverse.Monic := by
    have hcoeff := cyclotomic_coeff_zero ℤ hn
    rw [Monic, reverse_leadingCoeff, trailingCoeff_eq_coeff_zero (hcoeff.trans_ne one_ne_zero),
      hcoeff]
  apply eq_of_monic_of_dvd_of_natDegree_le (cyclotomic.monic n ℤ) hmonic
  · nth_rw 1 [cyclotomic_eq_minpoly hζ.inv hn₀]
    exact minpoly.isIntegrallyClosed_dvd (hζ.inv.isIntegral hn₀) hrev
  · exact reverse_natDegree_le _

private abbrev LucasAlgebra (L : LucasSequenceParams) :=
  QuadraticAlgebra ℤ (-L.q) L.p

private def lucasRoot (L : LucasSequenceParams) : LucasAlgebra L := QuadraticAlgebra.omega

private lemma lucasRoot_mul_star (L : LucasSequenceParams) :
    lucasRoot L * star (lucasRoot L) = (L.q : LucasAlgebra L) := by
  ext <;> simp [lucasRoot]

private lemma lucasRoot_add_star (L : LucasSequenceParams) :
    lucasRoot L + star (lucasRoot L) = (L.p : LucasAlgebra L) := by
  ext <;> simp [lucasRoot]

private lemma gcd_unit_param (L : LucasSequenceParams) (hQ : L.q = 1 ∨ L.q = -1) (j : ℤ) :
    Int.gcd j L.q = 1 :=
  Int.isCoprime_iff_gcd_eq_one.mp ⟨0, L.q, by rw [zero_mul, zero_add, mul_self_eq_one_iff.mpr hQ]⟩

private def rootRatio (L : LucasSequenceParams) : LucasAlgebra L :=
  (L.q : LucasAlgebra L) * lucasRoot L ^ 2

private lemma rootRatio_mul_root (L : LucasSequenceParams) (hQ : L.q = 1 ∨ L.q = -1) :
    rootRatio L * star (lucasRoot L) = lucasRoot L := by
  have h := congrArg (fun x : ℤ => (x : LucasAlgebra L)) (mul_self_eq_one_iff.mpr hQ)
  push_cast at h
  calc
    rootRatio L * star (lucasRoot L) =
        (L.q : LucasAlgebra L) * (lucasRoot L * star (lucasRoot L)) * lucasRoot L := by
          unfold rootRatio
          ring
    _ = lucasRoot L := by rw [lucasRoot_mul_star, h, one_mul]

private lemma rootRatio_mul_star (L : LucasSequenceParams) (hQ : L.q = 1 ∨ L.q = -1) :
    rootRatio L * star (rootRatio L) = 1 := by
  have h := congrArg (fun x : ℤ => (x : LucasAlgebra L)) (mul_self_eq_one_iff.mpr hQ)
  push_cast at h
  simp only [rootRatio, star_mul, star_pow, star_intCast]
  calc
    (L.q : LucasAlgebra L) * lucasRoot L ^ 2 *
        (star (lucasRoot L) ^ 2 * (L.q : LucasAlgebra L)) =
        ((L.q : LucasAlgebra L) * L.q) * (lucasRoot L * star (lucasRoot L)) ^ 2 := by
          ring
    _ = 1 := by rw [h, one_mul, lucasRoot_mul_star, sq, h]

private noncomputable def cyclotomicFactor (L : LucasSequenceParams) (n : ℕ) : LucasAlgebra L :=
  star (lucasRoot L) ^ n.totient * aeval (rootRatio L) (cyclotomic n ℤ)

private noncomputable def lucasCyclotomic (L : LucasSequenceParams) (n : ℕ) : ℤ :=
  (cyclotomicFactor L n).re

private lemma cyclotomicFactor_scalar (L : LucasSequenceParams) (hQ : L.q = 1 ∨ L.q = -1)
    {n : ℕ} (hn : 1 < n) : (lucasCyclotomic L n : LucasAlgebra L) = cyclotomicFactor L n := by
  let invRatio : Invertible (rootRatio L) :=
    ⟨star (rootRatio L), by rw [mul_comm, rootRatio_mul_star L hQ], rootRatio_mul_star L hQ⟩
  have he := eval₂_reverse_mul_pow (Int.castRingHom (LucasAlgebra L)) (rootRatio L)
    (cyclotomic n ℤ)
  rw [reverse_cyclotomic_int hn, natDegree_cyclotomic] at he
  change aeval (star (rootRatio L)) (cyclotomic n ℤ) * rootRatio L ^ n.totient =
    aeval (rootRatio L) (cyclotomic n ℤ) at he
  let σ := (QuadraticAlgebra.starAlgEquiv (R := ℤ) (a := -L.q) (b := L.p)).toAlgHom
  have hstar : σ (cyclotomicFactor L n) = cyclotomicFactor L n := by
    rw [cyclotomicFactor, map_mul, map_pow, ← aeval_algHom_apply]
    change star (star (lucasRoot L)) ^ n.totient *
      aeval (star (rootRatio L)) (cyclotomic n ℤ) = _
    rw [star_star, ← he, mul_left_comm (star (lucasRoot L) ^ n.totient),
      ← mul_pow, mul_comm (star (lucasRoot L)), rootRatio_mul_root L hQ, mul_comm]
  have him := congrArg QuadraticAlgebra.im hstar
  change -(cyclotomicFactor L n).im = (cyclotomicFactor L n).im at him
  ext <;> first | rfl | change 0 = _; omega

private lemma scalar_factor_eval (L : LucasSequenceParams) (hQ : L.q = 1 ∨ L.q = -1)
    {n : ℕ} (hn : 1 < n) {R : Type*} [CommRing R] (f : LucasAlgebra L →+* R) :
    (lucasCyclotomic L n : R) =
      f (star (lucasRoot L)) ^ n.totient * (cyclotomic n R).eval (f (rootRatio L)) := by
  have h := congrArg f (cyclotomicFactor_scalar L hQ hn)
  simp only [map_intCast, cyclotomicFactor, map_mul, map_pow] at h
  rw [← map_cyclotomic n (Int.castRingHom R), eval_map]
  rw [aeval_def, hom_eval₂, Subsingleton.elim (f.comp (algebraMap ℤ (LucasAlgebra L)))
    (Int.castRingHom R)] at h
  exact h

private lemma roots_in_field (L : LucasSequenceParams) (K : Type*) [Field K] [IsAlgClosed K] :
    ∃ f : LucasAlgebra L →+* K,
      f (lucasRoot L) + f (star (lucasRoot L)) = (L.p : K) ∧
      f (lucasRoot L) * f (star (lucasRoot L)) = (L.q : K) := by
  let F : K[X] := X ^ 2 - C (L.p : K) * X + C (L.q : K)
  have hdeg : F.degree = 2 := by dsimp [F]; compute_degree!
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root F (by rw [hdeg]; decide)
  have hx' : x * x = (-L.q : ℤ) • (1 : K) + L.p • x := by
    change (X ^ 2 - C (L.p : K) * X + C (L.q : K) : K[X]).eval x = 0 at hx
    simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C] at hx
    simp only [zsmul_eq_mul, mul_one, Int.cast_neg]
    linear_combination hx
  let f := (QuadraticAlgebra.lift ⟨x, hx'⟩).toRingHom
  exact ⟨f, by simpa using congrArg f (lucasRoot_add_star L),
    by simpa using congrArg f (lucasRoot_mul_star L)⟩

open scoped _root_.Nat in
private lemma order_of_prime_dvd_factor (L : LucasSequenceParams) (hQ : L.q = 1 ∨ L.q = -1)
    {n p : ℕ} (hn : 1 < n) (hp : p.Prime) {K : Type*} [Field K] [CharP K p]
    (f : LucasAlgebra L →+* K) (hd : (p : ℤ) ∣ lucasCyclotomic L n) :
    orderOf (f (rootRatio L)) = ordCompl[p] n := by
  let primeFact : Fact p.Prime := ⟨hp⟩
  have hQ₀ : (L.q : K) ≠ 0 := by
    rcases hQ with h | h <;> simp [h]
  have hβ : f (star (lucasRoot L)) ≠ 0 := by
    have h := congrArg f (lucasRoot_mul_star L)
    simp only [map_mul, map_intCast] at h
    exact right_ne_zero_of_mul (h.trans_ne hQ₀)
  have hzero : (lucasCyclotomic L n : K) = 0 := by
    obtain ⟨k, hk⟩ := hd
    simp [hk]
  have hroot : (cyclotomic n K).IsRoot (f (rootRatio L)) :=
    (mul_eq_zero.mp ((scalar_factor_eval L hQ hn f).symm.trans hzero)).resolve_left
      (pow_ne_zero _ hβ)
  have hnc := Nat.not_dvd_ordCompl hp (by omega : n ≠ 0)
  let ordComplNeZero : NeZero ((ordCompl[p] n : ℕ) : K) :=
    ⟨fun h => hnc ((CharP.cast_eq_zero_iff K p _).mp h)⟩
  rw [← Nat.ordProj_mul_ordCompl_eq_self n p] at hroot
  exact (isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp hroot).eq_orderOf.symm

open scoped _root_.Nat in
private lemma rank_of_prime_dvd_factor (L : LucasSequenceParams) (hQ : L.q = 1 ∨ L.q = -1)
    {n p : ℕ} (hn : 1 < n) (hp : p.Prime) (hd : (p : ℤ) ∣ lucasCyclotomic L n)
    (hr : 1 < ordCompl[p] n) : lucasRankOfAppearance L p = ordCompl[p] n := by
  let primeFact : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  obtain ⟨f, hsum, hprod⟩ := roots_in_field L K
  let α := f (lucasRoot L)
  let β := f (star (lucasRoot L))
  have hQ₀ : (L.q : K) ≠ 0 := by
    rcases hQ with h | h <;> simp [h]
  have hβ : β ≠ 0 := right_ne_zero_of_mul (hprod.trans_ne hQ₀)
  have hz : f (rootRatio L) = α / β := by
    apply (eq_div_iff hβ).mpr
    exact (map_mul f _ _).symm.trans (congrArg f (rootRatio_mul_root L hQ))
  have hord := order_of_prime_dvd_factor L hQ hn hp f hd
  rw [hz] at hord
  have hne : α ≠ β := by
    intro h
    rw [h, div_self hβ, orderOf_one] at hord
    omega
  have hiff (j : ℕ) : ((p : ℤ) ∣ lucasU L j) ↔ (α / β) ^ j = 1 := by
    have hcast : (lucasU L j : K) = 0 ↔ (p : ℤ) ∣ lucasU L j := by
      rw [← map_intCast (algebraMap (ZMod p) K),
        map_eq_zero_iff _ (algebraMap (ZMod p) K).injective, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [← hcast, (lucas_binet_formulas_of_field L α β hsum hprod).1 hne j |>.1,
      div_eq_zero_iff, or_iff_left (sub_ne_zero.mpr hne), sub_eq_zero, div_pow,
      div_eq_iff (pow_ne_zero _ hβ), one_mul]
  have hunit := gcd_unit_param L hQ p
  have hcrit := (lucasRankOfAppearance_properties L).1
  apply Nat.dvd_antisymm
  · apply (hcrit p _ hp.pos (by omega) hunit).mp
    rw [hiff, ← hord]
    exact pow_orderOf_eq_one _
  · have hpos : 0 < lucasRankOfAppearance L p := by
      exact (lucasRankOfAppearance_spec L ⟨ordCompl[p] n, by omega,
        (hiff _).mpr (by rw [← hord]; exact pow_orderOf_eq_one _)⟩).1
    rw [← hord, orderOf_dvd_iff_pow_eq_one, ← hiff]
    exact (hcrit p _ hp.pos hpos hunit).mpr (dvd_refl _)

private lemma lucas_powers (L : LucasSequenceParams) (j : ℕ) :
    lucasRoot L ^ j - star (lucasRoot L) ^ j =
      (lucasRoot L - star (lucasRoot L)) * (lucasU L j : LucasAlgebra L) ∧
    lucasRoot L ^ j + star (lucasRoot L) ^ j = (lucasV L j : LucasAlgebra L) := by
  let α := lucasRoot L
  let β := star (lucasRoot L)
  change α ^ j - β ^ j = (α - β) * _ ∧ α ^ j + β ^ j = _
  have hα : α ^ 2 = (L.p : LucasAlgebra L) * α - L.q := by
    rw [← lucasRoot_add_star L, ← lucasRoot_mul_star L]
    change α ^ 2 = (α + β) * α - α * β
    ring
  have hβ : β ^ 2 = (L.p : LucasAlgebra L) * β - L.q := by
    rw [← lucasRoot_add_star L, ← lucasRoot_mul_star L]
    change β ^ 2 = (α + β) * β - α * β
    ring
  induction j using Nat.twoStepInduction with
  | zero => simp [lucasU_zero, lucasV_zero, one_add_one_eq_two]
  | one => simp [lucasU_one, lucasV_one, α, β, lucasRoot_add_star]
  | more j hj hj' =>
    obtain ⟨hu, hv⟩ := hj
    obtain ⟨hu', hv'⟩ := hj'
    constructor
    · rw [lucasU_add_two, Int.cast_sub, Int.cast_mul, Int.cast_mul, pow_add, pow_add, hα, hβ]
      linear_combination (L.p : LucasAlgebra L) * hu' - (L.q : LucasAlgebra L) * hu
    · rw [lucasV_add_two, Int.cast_sub, Int.cast_mul, Int.cast_mul, pow_add, pow_add, hα, hβ]
      linear_combination (L.p : LucasAlgebra L) * hv' - (L.q : LucasAlgebra L) * hv

private lemma cyclotomic_dvd_add_one {n j : ℕ} (hn : 0 < n)
    (h : n ∣ 2 * j) (h' : ¬ n ∣ j) :
    cyclotomic n ℤ ∣ X ^ j + 1 := by
  let ζ := Complex.exp (2 * ↑Real.pi * Complex.I / ↑n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  have hsq : (ζ ^ j) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm j]
    exact (hζ.pow_eq_one_iff_dvd _).mpr h
  have hneg : ζ ^ j + 1 = 0 := by
    have hz := mul_eq_zero.mp (show (ζ ^ j - 1) * (ζ ^ j + 1) = 0 by
      linear_combination hsq)
    exact hz.resolve_left (sub_ne_zero.mpr fun he => h' ((hζ.pow_eq_one_iff_dvd j).mp he))
  rw [cyclotomic_eq_minpoly hζ hn]
  apply minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hn)
  simpa using hneg

private lemma factor_dvd_lucas (L : LucasSequenceParams) (hQ : L.q = 1 ∨ L.q = -1)
    {n j : ℕ} (hn : 1 < n) (hodd : Odd (lucasCyclotomic L n)) :
    (n ∣ j → lucasCyclotomic L n ∣ lucasU L j) ∧
    (n ∣ 2 * j → ¬ n ∣ j → lucasCyclotomic L n ∣ lucasV L j) := by
  let β := star (lucasRoot L)
  let z := rootRatio L
  have hβ : IsUnit β := by
    apply IsUnit.of_mul_eq_one ((L.q : LucasAlgebra L) * lucasRoot L)
    rw [mul_left_comm, ← mul_comm (lucasRoot L), lucasRoot_mul_star L, ← Int.cast_mul,
      mul_self_eq_one_iff.mpr hQ, Int.cast_one]
  have hfactor : (lucasCyclotomic L n : LucasAlgebra L) ∣ aeval z (cyclotomic n ℤ) := by
    rw [cyclotomicFactor_scalar L hQ hn]
    change β ^ n.totient * _ ∣ _
    exact (hβ.pow _).mul_left_dvd.mpr (dvd_refl _)
  have hz : β ^ j * z ^ j = lucasRoot L ^ j := by
    rw [← mul_pow, mul_comm, rootRatio_mul_root L hQ]
  constructor
  · intro hd
    have hpoly : cyclotomic n ℤ ∣ X ^ j - 1 :=
      (cyclotomic.dvd_X_pow_sub_one n ℤ).trans (dvd_pow_sub_one_of_dvd hd)
    have hz' : (lucasCyclotomic L n : LucasAlgebra L) ∣ z ^ j - 1 :=
      hfactor.trans (by simpa using map_dvd (aeval z) hpoly)
    have hdiv := dvd_mul_of_dvd_right hz' (β ^ j)
    rw [mul_sub, hz, mul_one, (lucas_powers L j).1] at hdiv
    have him : lucasCyclotomic L n ∣ 2 * lucasU L j := by
      have hdvd := (QuadraticAlgebra.algebraMap_dvd_iff
        (r := lucasCyclotomic L n) (a := -L.q) (b := L.p)).mp hdiv
      simpa [lucasRoot, two_mul] using hdvd.2
    have hc : IsCoprime (lucasCyclotomic L n) (2 : ℤ) := by
      obtain ⟨k, hk⟩ := hodd
      exact ⟨1, -k, by omega⟩
    exact hc.dvd_of_dvd_mul_left him
  · intro hd hnd
    have hz' : (lucasCyclotomic L n : LucasAlgebra L) ∣ z ^ j + 1 :=
      hfactor.trans (by simpa using map_dvd (aeval z) (cyclotomic_dvd_add_one (by omega) hd hnd))
    have hdiv := dvd_mul_of_dvd_right hz' (β ^ j)
    rw [mul_add, hz, mul_one, (lucas_powers L j).2] at hdiv
    exact (QuadraticAlgebra.algebraMap_dvd_iff_dvd).mp hdiv

private lemma jacobi_modEq {D : ℤ} {r s : ℕ} (hr : Odd r) (hs : Odd s)
    (h : r ≡ s [MOD 4 * D.natAbs]) : jacobiSym D r = jacobiSym D s := by
  rw [jacobiSym.mod_right D hr, jacobiSym.mod_right D hs]
  exact congrArg (jacobiSym D) h

private lemma unit_jacobi (L : LucasSequenceParams) (hQ : L.q = 1 ∨ L.q = -1)
    {N : ℕ} (hN : Odd N) : jacobiSym L.q N = L.q ^ ((N - 1) / 2) := by
  rcases hQ with h | h
  · simp [h, jacobiSym.one_left]
  · rw [h, jacobiSym.at_neg_one hN, ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hN)]
    congr 1
    have := Nat.odd_iff.mp hN
    omega

private lemma param_bounds (L : LucasSequenceParams)
    (hL : IsNondegenerateLucasPair L.p L.q) (hQ : L.q = 1 ∨ L.q = -1) :
    L.p ≠ 0 ∧ 1 ≤ L.p ^ 2 - 2 * L.q - 2 := by
  obtain ⟨f, hs, hm⟩ := roots_in_field L ℂ
  let α := f (lucasRoot L)
  let β := f (star (lucasRoot L))
  have hβ : β ≠ 0 := right_ne_zero_of_mul (hm.trans_ne (by exact_mod_cast L.q_ne_zero))
  have hfin (m : ℕ) (hm₀ : 0 < m) (hu : lucasU L m = 0) : False := by
    have hpow := congrArg f (lucas_powers L m).1
    simp only [map_sub, map_pow, hu, Int.cast_zero, mul_zero, map_zero] at hpow
    apply hL.2 α β hs hm
    apply isOfFinOrder_iff_pow_eq_one.mpr
    exact ⟨m, hm₀, by rw [div_pow, div_eq_iff (pow_ne_zero _ hβ), one_mul, sub_eq_zero.mp hpow]⟩
  have hp : L.p ≠ 0 := fun h => hfin 2 (by decide) (by rwa [lucasU_two])
  refine ⟨hp, ?_⟩
  rcases hQ with h | h
  · rw [h]
    by_contra! hsmall
    have hsquare : L.p ^ 2 < 5 := by omega
    have hlo : -2 ≤ L.p := by nlinarith [sq_nonneg (L.p + 3)]
    have hhi : L.p ≤ 2 := by nlinarith [sq_nonneg (L.p - 3)]
    have hsmall_int (x : ℤ) (hlo : -2 ≤ x) (hhi : x ≤ 2) (hx : x ≠ 0) :
        x ^ 2 = 1 ∨ x ^ 2 = 4 := by
      interval_cases x <;> first | decide | exact False.elim (hx rfl)
    have hq := hsmall_int L.p hlo hhi hp
    rcases hq with hq | hq
    · exact hfin 3 (by decide) (by rw [lucasU_three, hq, h, sub_self])
    · have hαβ : α = β := by
        have hc : (L.p : ℂ) ^ 2 = 4 := by exact_mod_cast hq
        have hm' : α * β = 1 := by simpa [h] using hm
        apply sub_eq_zero.mp
        apply eq_zero_of_pow_eq_zero (n := 2)
        have hs' : α + β = (L.p : ℂ) := hs
        linear_combination hs' * (α + β + L.p) + hc - 4 * hm'
      apply hL.2 α β hs hm
      rw [hαβ, div_self hβ]
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1, by decide, by simp⟩
  · rw [h]
    have hpos : 0 < L.p ^ 2 := sq_pos_of_ne_zero hp
    omega

private lemma factor_gt_one (L : LucasSequenceParams) (hL : IsNondegenerateLucasPair L.p L.q)
    (hQ : L.q = 1 ∨ L.q = -1) {n : ℕ} (hn : 2 < n) :
    1 < lucasCyclotomic L n := by
  have hbnd := (param_bounds L hL hQ).2
  have hD : (0 : ℝ) ≤ (L.p : ℝ) ^ 2 - 4 * L.q := by
    have hi : 0 ≤ L.p ^ 2 - 4 * L.q := by
      rcases hQ with h | h <;> rw [h] at hbnd ⊢ <;> omega
    exact_mod_cast hi
  let w := Real.sqrt ((L.p : ℝ) ^ 2 - 4 * L.q)
  have hw := Real.sq_sqrt hD
  let α := ((L.p : ℝ) + w) / 2
  let β := ((L.p : ℝ) - w) / 2
  have hs : α + β = L.p := by dsimp [α, β]; ring
  have hp : α * β = L.q := by dsimp [α, β, w]; nlinarith [hw]
  have hβ : β ≠ 0 := right_ne_zero_of_mul (hp.trans_ne (by exact_mod_cast L.q_ne_zero))
  have hbound : 1 ≤ α ^ 2 + β ^ 2 - 2 := by
    have h : (1 : ℝ) ≤ (L.p : ℝ) ^ 2 - 2 * L.q - 2 := by exact_mod_cast hbnd
    rw [← hs, ← hp] at h
    linarith
  have hαroot : α * α = (-L.q : ℤ) • (1 : ℝ) + L.p • α := by
    simp only [zsmul_eq_mul, mul_one, Int.cast_neg]
    rw [← hp, ← hs]
    ring
  let f : LucasAlgebra L →+* ℝ := (QuadraticAlgebra.lift ⟨α, hαroot⟩).toRingHom
  have hfα : f (lucasRoot L) = α := by simp [f, lucasRoot]
  have hfβ : f (star (lucasRoot L)) = β := by
    have he := congrArg f (lucasRoot_add_star L)
    rw [map_add, map_intCast, hfα] at he
    linarith
  have hfz : f (rootRatio L) = α / β := by
    apply (eq_div_iff hβ).mpr
    have he := congrArg f (rootRatio_mul_root L hQ)
    simpa only [map_mul, hfα, hfβ] using he
  have hform := scalar_factor_eval L hQ (by omega : 1 < n) f
  rw [hfβ, hfz] at hform
  have hpos : 0 ≤ (lucasCyclotomic L n : ℝ) := by
    rw [hform]
    exact mul_nonneg ((Nat.totient_even hn).pow_nonneg _) (cyclotomic_pos hn _).le
  have hn₀ : 0 < n := by omega
  let ζ := Complex.exp (2 * ↑Real.pi * Complex.I / ↑n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn₀.ne'
  have hprod : ((lucasCyclotomic L n : ℝ) : ℂ) =
      ∏ u ∈ primitiveRoots n ℂ, ((α : ℂ) - u * β) := by
    rw [hform]
    push_cast
    rw [← cyclotomic.eval_apply_ofReal, cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod]
    simp only [eval_sub, eval_X, eval_C]
    rw [← Complex.card_primitiveRoots, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro u _
    have hb : (β : ℂ) ≠ 0 := by exact_mod_cast hβ
    rw [Complex.ofReal_div α β, mul_sub, mul_div_cancel₀ _ hb, mul_comm _ u]
  have hnorm : 1 < ‖((lucasCyclotomic L n : ℝ) : ℂ)‖ := by
    rw [hprod, norm_prod]
    rw [← Finset.prod_const_one (s := primitiveRoots n ℂ) (M := ℝ)]
    apply Finset.prod_lt_prod_of_nonempty₀ (fun _ _ => one_pos)
    · intro u hu
      have hprim := (mem_primitiveRoots hn₀).mp hu
      have hnorm := hprim.norm'_eq_one hn₀.ne'
      have him : u.im ≠ 0 := by
        intro him
        have hu₂ := Complex.mul_conj u
        rw [Complex.conj_eq_iff_im.mpr him, ← sq, Complex.normSq_eq_norm_sq, hnorm,
          one_pow, Complex.ofReal_one] at hu₂
        exact hn.not_ge (Nat.le_of_dvd (by decide) ((hprim.pow_eq_one_iff_dvd 2).mp hu₂))
      have hre : -1 < u.re ∧ u.re < 1 :=
        abs_lt.mp ((Complex.abs_re_lt_norm.mpr him).trans_eq hnorm)
      have hsq := Complex.sq_norm ((α : ℂ) - u * β)
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, zero_sub, zero_add] at hsq
      have hue := Complex.sq_norm u
      rw [hnorm, Complex.normSq_apply] at hue
      have hnormsq : 1 < ‖((α : ℂ) - u * β)‖ ^ 2 := by
        have he : ‖((α : ℂ) - u * β)‖ ^ 2 =
            α ^ 2 + β ^ 2 - 2 * (α * β) * u.re := by
          linear_combination hsq - β ^ 2 * hue
        rw [he]
        rcases hQ with h | h
        · rw [hp, h, Int.cast_one]; linarith [hre.2]
        · rw [hp, h, Int.cast_neg, Int.cast_one]; linarith [hre.1]
      exact (one_lt_sq_iff₀ (norm_nonneg _)).mp hnormsq
    · exact ⟨ζ, (mem_primitiveRoots hn₀).mpr hζ⟩
  rw [Complex.norm_real, Real.norm_of_nonneg hpos] at hnorm
  exact_mod_cast hnorm

private lemma rank_le_prime_succ (L : LucasSequenceParams) (hQ : L.q = 1 ∨ L.q = -1)
    {p : ℕ} (hp : p.Prime) : lucasRankOfAppearance L p ≤ p + 1 := by
  by_cases h₂ : p = 2
  · subst p
    have hq : Odd L.q := by rcases hQ with h | h <;> rw [h] <;> decide
    have ht := lucasU_mod_two L (by rw [gcd_unit_param L hQ]; decide)
    rcases Int.even_or_odd L.p with hP | hP
    · exact (lucasRankOfAppearance_le_of_dvd L (m := 2) (r := 2) (by decide)
        ((ht.2.2.1 hP hq).1 2 |>.mpr (dvd_refl _))).trans (by decide)
    · exact lucasRankOfAppearance_le_of_dvd L (m := 2) (r := 3) (by decide)
        ((ht.2.2.2 hP hq 3).mpr (dvd_refl _))
  · have hQ' : ¬ (p : ℤ) ∣ L.q :=
      (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mp
        (Int.isCoprime_iff_gcd_eq_one.mpr (gcd_unit_param L hQ p))
    let ε := jacobiSym (L.p ^ 2 - 4 * L.q) p
    have hε : ε = 0 ∨ ε = 1 ∨ ε = -1 := jacobiSym.trichotomy _ _
    have hp₂ := hp.two_le
    have hi : 0 < ((p : ℤ) - ε).toNat ∧ ((p : ℤ) - ε).toNat ≤ p + 1 := by
      rcases hε with h | h | h <;> rw [h] <;> omega
    exact (lucasRankOfAppearance_le_of_dvd L hi.1
      ((lucasRankOfAppearance_properties L).2.1 p hp h₂ hQ')).trans hi.2

open scoped _root_.Nat in
private lemma prime_dvd_ordCompl {p r n : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
    (hd : r ∣ n) : r ∣ ordCompl[p] n := by
  rw [← Nat.ordProj_mul_ordCompl_eq_self n p] at hd
  exact (hr.dvd_mul.mp hd).resolve_left fun h =>
    hne ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h)).symm

open scoped _root_.Nat in
private lemma cyclotomic_large_prime_coprime (L : LucasSequenceParams)
    (hQ : L.q = 1 ∨ L.q = -1) {A n s : ℕ} (hA : 0 < A)
    (hs : s.Prime) (hsA : A + 1 < s) (hsn : s ∣ n) (hn : 1 < n) :
    IsCoprime (A : ℤ) (lucasCyclotomic L n) := by
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, Int.natAbs_natCast, ← Nat.coprime_iff_gcd_eq_one]
  by_contra hc
  obtain ⟨p, hp, hpA, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hp₀ : p ≤ A := Nat.le_of_dvd hA hpA
  have hs' := prime_dvd_ordCompl hp hs (by omega) hsn
  have hr := Nat.le_of_dvd (Nat.ordCompl_pos p (by omega)) hs'
  have hd : (p : ℤ) ∣ lucasCyclotomic L n := by
    simpa only [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] using hpn
  have he := rank_of_prime_dvd_factor L hQ hn hp hd (by omega)
  have hle := rank_le_prime_succ L hQ hp
  omega

private lemma exists_factor_period (L : LucasSequenceParams) (hQ : L.q = 1 ∨ L.q = -1)
    {A : ℕ} (hA : 0 < A) :
    ∃ H : ℕ, 0 < H ∧
      ∀ {r s j : ℕ}, r.Prime → r ≡ 1 [MOD H] → ¬ r ∣ j → s.Prime → A + 1 < s →
        s ∣ j → 1 < j → lucasCyclotomic L (j * r) ≡ 1 [ZMOD A] := by
  let modulusNeZero : NeZero A := ⟨hA.ne'⟩
  let R := QuadraticAlgebra (ZMod A) ((Int.castRingHom (ZMod A)) (-L.q))
    ((Int.castRingHom (ZMod A)) L.p)
  let f : LucasAlgebra L →+* R := QuadraticAlgebra.mapRingHom (Int.castRingHom (ZMod A)) _ _
  let finiteAlgebra : Finite R := Finite.of_equiv _ (QuadraticAlgebra.equivProd _ _).symm
  let finiteUnits : Finite Rˣ := Finite.of_injective _ Units.val_injective
  let H := Nat.card Rˣ
  refine ⟨H, Nat.card_pos, ?_⟩
  intro r s j hr hrH hrj hs hsA hsj hj
  let β := f (star (lucasRoot L))
  let z := f (rootRatio L)
  have pow_period (x : R) (hx : IsUnit x) : x ^ r = x := by
    obtain ⟨u, rfl⟩ := hx
    have hh : u ^ H = 1 := pow_card_eq_one'
    have he := pow_eq_pow_of_modEq hrH hh
    simpa only [pow_one, Units.val_pow_eq_pow_val] using congrArg Units.val he
  have hβ : β ^ r = β := by
    apply pow_period
    have hq : IsUnit ((L.q : ℤ) : R) := by
      rcases hQ with h | h <;> simp [h]
    apply isUnit_of_mul_isUnit_right (x := f (lucasRoot L))
    unfold β
    rwa [← map_mul, lucasRoot_mul_star, map_intCast]
  have hz : z ^ r = z := by
    apply pow_period
    apply IsUnit.of_mul_eq_one (f (star (rootRatio L)))
    rw [← map_mul, rootRatio_mul_star L hQ, map_one]
  have hjr : 1 < j * r := by
    nlinarith [hr.two_le]
  have htot : (j * r).totient + j.totient = r * j.totient := by
    rw [mul_comm j r, Nat.totient_mul_of_prime_of_not_dvd hr hrj, ← Nat.succ_mul,
      Nat.sub_one, Nat.succ_pred_eq_of_pos hr.pos]
  have hev : (cyclotomic (j * r) R).eval z * (cyclotomic j R).eval z = (cyclotomic j R).eval z := by
    rw [← eval_mul, ← cyclotomic_expand_eq_cyclotomic_mul hr hrj, expand_eval, hz]
  have he : (lucasCyclotomic L (j * r) : R) * (lucasCyclotomic L j : R) =
      (lucasCyclotomic L j : R) := by
    rw [scalar_factor_eval L hQ hjr f, scalar_factor_eval L hQ hj f]
    change (β ^ (j * r).totient * _ ) * (β ^ j.totient * _) = β ^ j.totient * _
    rw [mul_mul_mul_comm, ← pow_add, htot, pow_mul, hβ, hev]
  have hc := cyclotomic_large_prime_coprime L hQ hA hs hsA hsj hj
  have hdiv : (A : ℤ) ∣ (lucasCyclotomic L (j * r) - 1) * lucasCyclotomic L j := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ A).mp
    have hre := congrArg QuadraticAlgebra.re he
    dsimp only [R] at hre
    simpa [sub_mul] using sub_eq_zero.mpr hre
  exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr (hc.dvd_of_dvd_mul_right hdiv))

private lemma factor_congr_rank (L : LucasSequenceParams) (hQ : L.q = 1 ∨ L.q = -1)
    {n M : ℕ} (hM : M ≠ 0) (hodd : Odd M)
    (hr : ∀ p : ℕ, p.Prime → p ∣ M → lucasRankOfAppearance L p = n) :
    (M : ℤ) ≡ jacobiSym (L.p ^ 2 - 4 * L.q) M [ZMOD n] := by
  let D := L.p ^ 2 - 4 * L.q
  have h (d : ℕ) : d ≠ 0 → d ∣ M → (d : ℤ) ≡ jacobiSym D d [ZMOD n] := by
    induction d using Nat.recOnMul with
    | zero => simp
    | one => simp
    | prime p hp =>
      intro _ hpd
      have hp₂ : p ≠ 2 := by
        rintro rfl
        exact hodd.not_two_dvd_nat hpd
      have hq := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mp
        (Int.isCoprime_iff_gcd_eq_one.mpr (gcd_unit_param L hQ p))
      have hh := (lucasRankOfAppearance_properties L).2.2.2.2.2.2.2.2.2
        (gcd_unit_param L hQ L.p) p hp hp₂ hq
      simpa only [hr p hp hpd] using hh
    | mul u v hu hv =>
      intro h₀ hd
      have hu₀ : u ≠ 0 := left_ne_zero_of_mul h₀
      have hv₀ : v ≠ 0 := right_ne_zero_of_mul h₀
      rw [Nat.cast_mul, jacobiSym.mul_right' _ hu₀ hv₀]
      exact (hu hu₀ ((dvd_mul_right _ _).trans hd)).mul (hv hv₀ ((dvd_mul_left _ _).trans hd))
  exact h M hM (dvd_refl M)

open scoped _root_.Nat in
private lemma select_cyclotomic_factor (L : LucasSequenceParams) (hQ : L.q = 1 ∨ L.q = -1)
    {d r s T p : ℕ} (hd : d.Prime) (hr : r.Prime) (hs : s.Prime)
    (hds : d + 1 < s) (hsr : s < r) (hrT : r ∣ T) (hsT : s ∣ T) (hT : 0 < T)
    (hp : p.Prime) (hpT : ¬ p ∣ d * T) :
    ∃ i ≤ 2, ¬ (p : ℤ) ∣ lucasCyclotomic L (d ^ i * T) ∧
      ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ lucasCyclotomic L (d ^ i * T) →
        lucasRankOfAppearance L ℓ = d ^ i * T := by
  let n (i : ℕ) := d ^ i * T
  have hn₀ (i : ℕ) : 0 < n i := Nat.mul_pos (pow_pos hd.pos i) hT
  have hn (i : ℕ) : 1 < n i :=
    hs.one_lt.trans_le (Nat.le_of_dvd (hn₀ i) (hsT.trans (dvd_mul_left _ _)))
  have hrank {i ℓ : ℕ} (hℓ : ℓ.Prime) (hℓf : (ℓ : ℤ) ∣ lucasCyclotomic L (n i)) :
      lucasRankOfAppearance L ℓ = ordCompl[ℓ] (n i) := by
    apply rank_of_prime_dvd_factor L hQ (hn i) hℓ hℓf
    have hpos := Nat.ordCompl_pos ℓ (hn₀ i).ne'
    by_cases h : ℓ = s
    · have hdiv := prime_dvd_ordCompl hℓ hr (by omega) (hrT.trans (dvd_mul_left T (d ^ i)))
      exact hr.one_lt.trans_le (Nat.le_of_dvd hpos hdiv)
    · have hdiv := prime_dvd_ordCompl hℓ hs h (hsT.trans (dvd_mul_left T (d ^ i)))
      exact hs.one_lt.trans_le (Nat.le_of_dvd hpos hdiv)
  have hinj (i j : ℕ) (heq : n i = n j) : i = j :=
    Nat.pow_right_injective hd.two_le (mul_right_cancel₀ hT.ne' heq)
  have hpn (i : ℕ) : ¬ p ∣ n i := by
    intro h
    rcases hp.dvd_mul.mp h with h | h
    · exact hpT ((hp.dvd_of_dvd_pow h).trans (dvd_mul_right d T))
    · exact hpT (h.trans (dvd_mul_left T d))
  have hpinj {i j : ℕ} (hi : (p : ℤ) ∣ lucasCyclotomic L (n i))
      (hj : (p : ℤ) ∣ lucasCyclotomic L (n j)) : i = j := by
    have hi' := hrank hp hi
    have hj' := hrank hp hj
    rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd (n i) hp).mpr (.inr (hpn i))] at hi'
    rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd (n j) hp).mpr (.inr (hpn j))] at hj'
    exact hinj i j (hi'.symm.trans hj')
  let Bad (i : ℕ) := ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∣ n i ∧ (ℓ : ℤ) ∣ lucasCyclotomic L (n i)
  have bad_gt {i ℓ : ℕ} (hℓ : ℓ.Prime) (hℓf : (ℓ : ℤ) ∣ lucasCyclotomic L (n i)) :
      d < ℓ := by
    by_contra! hle
    have hdiv := prime_dvd_ordCompl hℓ hs (by omega) (hsT.trans (dvd_mul_left T (d ^ i)))
    have hsz : s ≤ ordCompl[ℓ] (n i) :=
      Nat.le_of_dvd (Nat.ordCompl_pos ℓ (hn₀ i).ne') hdiv
    have he := hrank hℓ hℓf
    have hbound := rank_le_prime_succ L hQ hℓ
    omega
  have hbadinj {i j : ℕ} (hi : Bad i) (hj : Bad j) : i = j := by
    obtain ⟨ℓ, hℓ, hℓn, hℓf⟩ := hi
    obtain ⟨q, hq, hqn, hqf⟩ := hj
    have hdl := bad_gt hℓ hℓf
    have hdq := bad_gt hq hqf
    have hnot {u k : ℕ} (hu : u.Prime) (hdu : d < u) : ¬ u ∣ d ^ k := by
      intro h
      exact hdu.not_ge (Nat.le_of_dvd hd.pos (hu.dvd_of_dvd_pow h))
    have hℓT := (hℓ.dvd_mul.mp hℓn).resolve_left (hnot hℓ hdl)
    have hqT := (hq.dvd_mul.mp hqn).resolve_left (hnot hq hdq)
    have hlo {u v k : ℕ} (hu : u.Prime) (hv : v.Prime) (hdu : d < u) (hdv : d < v)
        (hvn : v ∣ T) (hf : (u : ℤ) ∣ lucasCyclotomic L (n k)) : v ≤ u := by
      by_contra! huv
      have hdiv := prime_dvd_ordCompl hu hv huv.ne (hvn.trans (dvd_mul_left T (d ^ k)))
      have hsz : v ≤ ordCompl[u] (n k) :=
        Nat.le_of_dvd (Nat.ordCompl_pos u (hn₀ k).ne') hdiv
      have he := hrank hu hf
      have hbound := rank_le_prime_succ L hQ hu
      have h₂ := hd.two_le
      have huo := Nat.odd_iff.mp (hu.odd_of_ne_two (by omega))
      have hvo := Nat.odd_iff.mp (hv.odd_of_ne_two (by omega))
      omega
    have hsame : ℓ = q := le_antisymm (hlo hq hℓ hdq hdl hℓT hqf) (hlo hℓ hq hdl hdq hqT hℓf)
    subst q
    have heq := (hrank hℓ hℓf).symm.trans (hrank hℓ hqf)
    have hpow (k : ℕ) : ordCompl[ℓ] (n k) = d ^ k * ordCompl[ℓ] T := by
      dsimp only [n]
      rw [Nat.ordCompl_mul,
        (Nat.ordCompl_eq_self_iff_zero_or_not_dvd (d ^ k) hℓ).mpr (.inr (hnot hℓ hdl))]
    rw [hpow i, hpow j] at heq
    exact Nat.pow_right_injective hd.two_le
      (mul_right_cancel₀ (Nat.ordCompl_pos ℓ hT.ne').ne' heq)
  suffices ∃ i ≤ 2, ¬ (p : ℤ) ∣ lucasCyclotomic L (n i) ∧ ¬ Bad i by
    obtain ⟨i, hi, hp', hb⟩ := this
    refine ⟨i, hi, hp', fun ℓ hℓ hℓf => ?_⟩
    have hnd : ¬ ℓ ∣ n i := fun h => hb ⟨ℓ, hℓ, h, hℓf⟩
    have he := hrank hℓ hℓf
    rwa [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd (n i) hℓ).mpr (.inr hnd)] at he
  by_contra hnex
  have h (i : ℕ) (hi : i ≤ 2) : (p : ℤ) ∣ lucasCyclotomic L (n i) ∨ Bad i :=
    or_iff_not_imp_left.mpr fun hpi => Classical.byContradiction fun hb => hnex ⟨i, hi, hpi, hb⟩
  rcases h 0 (by decide) with h0 | h0 <;>
    rcases h 1 (by decide) with h1 | h1 <;>
    rcases h 2 (by decide) with h2 | h2 <;>
    first
    | exact (by decide : (0 : ℕ) ≠ 1) (hpinj h0 h1)
    | exact (by decide : (0 : ℕ) ≠ 2) (hpinj h0 h2)
    | exact (by decide : (1 : ℕ) ≠ 2) (hpinj h1 h2)
    | exact (by decide : (0 : ℕ) ≠ 1) (hbadinj h0 h1)
    | exact (by decide : (0 : ℕ) ≠ 2) (hbadinj h0 h2)
    | exact (by decide : (1 : ℕ) ≠ 2) (hbadinj h1 h2)

private lemma coprime_of_congr {a b m : ℕ} (h : a ≡ b [MOD m]) (hb : b.Coprime m) :
    a.Coprime m := by
  rwa [Nat.coprime_iff_gcd_eq_one, h.gcd_eq, ← Nat.coprime_iff_gcd_eq_one]

private lemma coprime_int_of_natAbs {n : ℕ} {z : ℤ} (h : n.Coprime z.natAbs) :
    IsCoprime (n : ℤ) z := by
  rwa [Int.isCoprime_iff_gcd_eq_one, Int.gcd, Int.natAbs_natCast, ← Nat.coprime_iff_gcd_eq_one]

private lemma signed_index_congr {p b M : ℕ} {ε : ℤ} (h : p ≡ b [MOD M])
    (hp : 0 ≤ (p : ℤ) - ε) (hb : 0 ≤ (b : ℤ) - ε) :
    ((p : ℤ) - ε).toNat ≡ ((b : ℤ) - ε).toNat [MOD M] := by
  apply Int.natCast_modEq_iff.mp
  rw [Int.toNat_of_nonneg hp, Int.toNat_of_nonneg hb]
  exact (Int.natCast_modEq_iff.mpr h).sub (Int.ModEq.refl ε)

private lemma prime_in_signed_class {C b T B : ℕ} (hC : 0 < C) (hb : b.Coprime C)
    (hT : 1 < T) (hc : C.Coprime T) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    ∃ p > max B 2, p.Prime ∧ p ≡ b [MOD C] ∧
      ((p : ℤ) - ε).toNat ≡ T [MOD T ^ 2] := by
  let c := ((T : ℤ) + ε).toNat
  have ht : (c : ℤ) = (T : ℤ) + ε := Int.toNat_of_nonneg (by
    rcases hε with h | h <;> rw [h] <;> omega)
  have htc : c.Coprime (T ^ 2) := by
    by_contra h
    obtain ⟨q, hq, hqc, hqT⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hqT' := hq.dvd_of_dvd_pow hqT
    have h₁ := Int.natCast_dvd_natCast.mpr hqc
    have h₂ := Int.natCast_dvd_natCast.mpr hqT'
    rw [ht] at h₁
    have hl := (dvd_add_right h₂).mp h₁
    rcases hε with h | h
    · rw [h, ← Int.natCast_one, Int.natCast_dvd_natCast] at hl
      exact hq.not_dvd_one hl
    · rw [h, dvd_neg, ← Int.natCast_one, Int.natCast_dvd_natCast] at hl
      exact hq.not_dvd_one hl
  obtain ⟨x, hxb, hxc⟩ := Nat.chineseRemainder (hc.pow_right 2) b c
  have hx : x.Coprime (C * T ^ 2) :=
    (coprime_of_congr hxb hb).mul_right (coprime_of_congr hxc htc)
  obtain ⟨p, hpB, hp, hpmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max B 2) (by positivity) hx
  refine ⟨p, hpB, hp, (hpmod.of_dvd (dvd_mul_right _ _)).trans hxb, ?_⟩
  have h := Int.natCast_modEq_iff.mpr ((hpmod.of_dvd (dvd_mul_left _ _)).trans hxc)
  rw [ht] at h
  apply Int.natCast_modEq_iff.mp
  rw [Int.toNat_of_nonneg (by have := le_max_right B 2; rcases hε with he | he <;>
    rw [he] <;> omega)]
  simpa only [add_sub_cancel_right] using h.sub (Int.ModEq.refl ε)

private lemma recover_index_factors {m T v u : ℕ} (hT : Odd T) (hTpos : 0 < T)
    (hu : Odd u) (hm₂ : m ≡ 2 ^ v * u [MOD 2 ^ (v + 1)])
    (hmT : m ≡ T [MOD T ^ 2]) :
    ∃ t, Odd t ∧ T.Coprime t ∧ m = 2 ^ v * T * t := by
  have hp : (2 : ℕ) ^ v ∣ m :=
    (hm₂.dvd_iff (pow_dvd_pow 2 (by omega))).mpr (dvd_mul_right _ _)
  have ht : T ∣ m :=
    (hmT.dvd_iff (dvd_pow_self _ (by decide))).mpr (dvd_refl _)
  have hc : ((2 : ℕ) ^ v).Coprime T :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hT.not_two_dvd_nat).pow_left _
  obtain ⟨t, he⟩ := hc.mul_dvd_of_dvd_of_dvd hp ht
  have hodd : Odd t := by
    by_contra hn
    have htd : 2 ∣ t := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hn)
    have hnext : (2 : ℕ) ^ (v + 1) ∣ m := by
      rw [he, pow_succ, mul_assoc]
      exact Nat.mul_dvd_mul_left _ (htd.trans (dvd_mul_left t T))
    have hcontra := (hm₂.dvd_iff (dvd_refl _)).mp hnext
    rw [pow_succ] at hcontra
    exact hu.not_two_dvd_nat (Nat.dvd_of_mul_dvd_mul_left (by positivity) hcontra)
  have htmod : t * 2 ^ v ≡ 1 [MOD T] := by
    apply Nat.ModEq.mul_left_cancel' hTpos.ne'
    simpa only [he, sq, mul_one, mul_rotate (2 ^ v) T t, mul_assoc] using hmT
  exact ⟨t, hodd, (Nat.coprime_of_mul_modEq_one _ htmod).symm, he⟩

private lemma frobenius_of_progression_factor (L : LucasSequenceParams)
    (hL : IsNondegenerateLucasPair L.p L.q) (hQ : L.q = 1 ∨ L.q = -1)
    {p M : ℕ} (hp : p.Prime) (hpo : Odd p) (hM : 1 < M) (hMo : Odd M) (hpc : p.Coprime M)
    (hP : IsCoprime ((p * M : ℕ) : ℤ) L.p)
    (hD : IsCoprime ((p * M : ℕ) : ℤ) (L.p ^ 2 - 4 * L.q))
    (hDp : IsCoprime (p : ℤ) (L.p ^ 2 - 4 * L.q))
    (hjac : jacobiSym (L.p ^ 2 - 4 * L.q) M = 1)
    (hMmod : M ≡ 1 [MOD 2 * lucasPseudoprimeIndex L p])
    (hu : jacobiSym L.q p = 1 → (M : ℤ) ∣ lucasU L (lucasPseudoprimeIndex L p / 2))
    (hv : jacobiSym L.q p = -1 → (M : ℤ) ∣ lucasV L (lucasPseudoprimeIndex L p / 2)) :
    IsLucasFrobeniusPseudoprime L (p * M) := by
  let D := L.p ^ 2 - 4 * L.q
  let m := lucasPseudoprimeIndex L p
  let N := p * M
  let ε := jacobiSym D p
  have hep : ε = 1 ∨ ε = -1 :=
    jacobiSym.eq_one_or_neg_one (Int.isCoprime_iff_gcd_eq_one.mp hDp.symm)
  have hp2 := hp.two_le
  have hm : (m : ℤ) = (p : ℤ) - ε := by
    change (((p : ℤ) - ε).toNat : ℤ) = _
    apply Int.toNat_of_nonneg
    rcases hep with h | h <;> rw [h] <;> omega
  have hm₀ : 0 < m := by
    rcases hep with h | h <;> rw [h] at hm <;> omega
  obtain ⟨j, hj⟩ : Even m := by
    apply even_iff_two_dvd.mpr
    rcases hep with h | h <;> rw [h] at hm <;>
      have hodd := Nat.odd_iff.mp hpo <;> omega
  have hj' : m / 2 = j := by omega
  obtain ⟨x, hx⟩ := (Nat.modEq_iff_exists_eq_add hM.le).mp hMmod.symm
  have hN₀ : 1 < N := one_lt_mul_of_lt_of_le hp.one_lt hM.le
  have hNo : Odd N := hpo.mul hMo
  have hNp : ¬ N.Prime := Nat.not_prime_mul hp.ne_one (by omega)
  have hDN : jacobiSym D N = ε := by
    dsimp only [N]
    rw [jacobiSym.mul_right' _ hp.ne_zero (by omega), hjac, mul_one]
  have hidx : lucasPseudoprimeIndex L N = m * (1 + 2 * p * x) := by
    unfold lucasPseudoprimeIndex
    rw [hDN]
    have he : (N : ℤ) - ε = ((m * (1 + 2 * p * x) : ℕ) : ℤ) := by
      dsimp only [N]
      rw [hx]
      push_cast
      linear_combination -hm
    rw [he, Int.toNat_natCast]
  have hhalf : lucasPseudoprimeIndex L N / 2 = j * (1 + 2 * p * x) := by
    rw [hidx, hj, ← two_mul, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  have hQp : ¬ (p : ℤ) ∣ L.q :=
    (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mp
      (Int.isCoprime_iff_gcd_eq_one.mpr (gcd_unit_param L hQ p))
  have hpne : p ≠ 2 := by
    intro h
    have ho := Nat.odd_iff.mp hpo
    omega
  have hQDp : ¬ (p : ℤ) ∣ 2 * L.q * D := by
    have hprime := Nat.prime_iff_prime_int.mp hp
    intro h
    rcases hprime.dvd_mul.mp h with h | h
    · rcases hprime.dvd_mul.mp h with h | h
      · exact hpne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
          (Int.natCast_dvd_natCast.mp h))
      · exact hQp h
    · exact (hprime.coprime_iff_not_dvd.mp hDp) h
  have hprimeU := (lucasRankOfAppearance_properties L).2.2.2.1 p hp hQDp
  have hprimeV (h : jacobiSym L.q p = -1) : (p : ℤ) ∣ lucasV L j := by
    have hdiv := (lucasRankOfAppearance_properties L).2.1 p hp
      hpne hQp
    change (p : ℤ) ∣ lucasU L m at hdiv
    rw [hj, ← two_mul, (lucasU_two_mul_and_lucasU_dvd L).1] at hdiv
    apply ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hdiv).resolve_left
    rw [← hj']
    change ¬ (p : ℤ) ∣ lucasU L (m / 2)
    exact fun hv => (by decide : (-1 : ℤ) ≠ 1) (h.symm.trans (hprimeU.mp hv))
  have hQN : jacobiSym L.q N = jacobiSym L.q p := by
    apply jacobi_modEq hNo hpo
    rcases hQ with h | h <;> rw [h] <;> norm_num
    all_goals
      have hm4 : 4 ∣ 2 * m := ⟨j, by rw [hj]; ring⟩
      simpa only [mul_one] using (Nat.ModEq.refl p).mul (hMmod.of_dvd hm4)
  have hhalfdiv := lucasU_dvd_and_lucasV_dvd_of_dvd L j _
    (hhalf ▸ dvd_mul_right j (1 + 2 * p * x))
  have hcop : IsCoprime (p : ℤ) M := by simpa using hpc
  have hQu := Int.isCoprime_iff_gcd_eq_one.mpr (gcd_unit_param L hQ N)
  apply isLucasFrobeniusPseudoprime_of_isEulerLucasPseudoprime L hL
  · refine ⟨hNo, hN₀, hNp, Int.isCoprime_iff_gcd_eq_one.mp (hQu.mul_right hD), ?_, ?_⟩
    · intro h
      have hh := hQN.symm.trans h
      have hp' : (p : ℤ) ∣ lucasU L j := by
        rw [← hj']
        exact hprimeU.mpr hh
      have hM' := hu hh
      change (M : ℤ) ∣ lucasU L (m / 2) at hM'
      rw [hj'] at hM'
      simpa only [N, Nat.cast_mul] using (hcop.mul_dvd hp' hM').trans hhalfdiv.1
    · intro h
      have hh := hQN.symm.trans h
      have hM' := hv hh
      change (M : ℤ) ∣ lucasV L (m / 2) at hM'
      rw [hj'] at hM'
      have hodd : Odd (lucasPseudoprimeIndex L N / 2 / j) := by
        have hj₀ : 0 < j := by omega
        rw [hhalf, Nat.mul_div_cancel_left _ hj₀]
        exact ⟨p * x, by ring⟩
      simpa only [N, Nat.cast_mul] using
        (hcop.mul_dvd (hprimeV hh) hM').trans (hhalfdiv.2 hodd)
  · exact ⟨hNo, hN₀, hNp, Int.isCoprime_iff_gcd_eq_one.mp hQu.symm,
      (unit_jacobi L hQ hNo).symm ▸ Int.ModEq.refl _⟩
  · exact Int.isCoprime_iff_gcd_eq_one.mp ((hP.mul_right hQu).mul_right hD)

@[expose] public section

set_option maxHeartbeats 700000 in
-- The construction combines the prime progression, rank and divisibility arguments in one proof.
/-- **Rotkiewicz: Frobenius pseudoprimes in arithmetic progressions.** Let $P$ and $Q$ be
integers forming a nondegenerate Lucas pair with $Q = \pm 1$, and let $a$ and $b$ be coprime
positive integers. Then infinitely many natural numbers $N \equiv b \pmod a$ are Frobenius
pseudoprimes with parameters $P$ and $Q$.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Theorem 4.6 (`integers-2025-A107-thm-4-6`). -/
public theorem infinite_frobenius_pseudoprimes_modEq
    (L : LucasSequenceParams) (hL : IsNondegenerateLucasPair L.p L.q) (hQ : L.q = 1 ∨ L.q = -1)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    {N : ℕ | N ≡ b [MOD a] ∧ IsLucasFrobeniusPseudoprime L N}.Infinite
    := by
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  let D := L.p ^ 2 - 4 * L.q
  have hbounds := param_bounds L hL hQ
  have hD : 0 < D := by
    dsimp [D]
    rcases hQ with h | h <;> rw [h] at hbounds ⊢ <;> omega
  let A := a * (4 * D.natAbs) * L.p.natAbs
  have hA : 0 < A := by
    dsimp [A]
    exact Nat.mul_pos (Nat.mul_pos ha (by have := Int.natAbs_pos.mpr hD.ne'; positivity))
      (Int.natAbs_pos.mpr hbounds.1)
  have haA : a ∣ A := (dvd_mul_right a _).trans (dvd_mul_right _ _)
  have hDA : 4 * D.natAbs ∣ A := (dvd_mul_left _ a).trans (dvd_mul_right _ _)
  have hPA : L.p.natAbs ∣ A := dvd_mul_left _ _
  have h4A : 4 ∣ A := (dvd_mul_right 4 _).trans hDA
  have h2A : 2 ∣ A := (by decide : 2 ∣ 4).trans h4A
  have hAge : 4 ≤ A := Nat.le_of_dvd hA h4A
  obtain ⟨c, hc₀, hc, hcmod⟩ := exists_coprime_modEq_of_coprime a b A hA hab
  let c₀ := c + b * A
  have hc₀A : c₀ ≡ c [MOD A] := Nat.add_modEq_left_iff.mpr (dvd_mul_left _ _)
  have hc₀large : 4 ≤ c₀ :=
    hAge.trans ((Nat.le_mul_of_pos_left A hb).trans (Nat.le_add_left _ _))
  have hc₀a : c₀ ≡ b [MOD a] := (hc₀A.of_dvd haA).trans hcmod
  have hcC := coprime_of_congr hc₀A hc
  have hco : Odd c₀ := Nat.not_even_iff_odd.mp fun h =>
    (Nat.prime_two.coprime_iff_not_dvd.mp (hcC.coprime_dvd_right h2A).symm)
      (even_iff_two_dvd.mp h)
  let ε := jacobiSym D c₀
  have hε : ε = 1 ∨ ε = -1 :=
    jacobiSym.eq_one_or_neg_one (Int.isCoprime_iff_gcd_eq_one.mp
      (coprime_int_of_natAbs (hcC.coprime_dvd_right ((dvd_mul_left _ 4).trans hDA))).symm)
  let k := ((c₀ : ℤ) - ε).toNat
  have hk : (k : ℤ) = (c₀ : ℤ) - ε := Int.toNat_of_nonneg (by
    rcases hε with h | h <;> rw [h] <;> omega)
  have hk₀ : k ≠ 0 := by rcases hε with h | h <;> rw [h] at hk <;> omega
  have hk₂ : 2 ∣ k := by
    have hodd := Nat.odd_iff.mp hco
    rcases hε with h | h <;> rw [h] at hk <;> omega
  obtain ⟨v, u, hu, hku⟩ := Nat.exists_eq_two_pow_mul_odd hk₀
  have hv : 0 < v := by
    by_contra! hn
    have hzero : v = 0 := by omega
    rw [hku, hzero, pow_zero, one_mul] at hk₂
    exact hu.not_two_dvd_nat hk₂
  let C := A * 2 ^ (v + 1)
  have hC : 0 < C := by dsimp [C]; positivity
  have hAC : A ∣ C := dvd_mul_right _ _
  have hcc : c₀.Coprime C := hcC.mul_right
    ((Nat.prime_two.coprime_iff_not_dvd.mpr hco.not_two_dvd_nat).symm.pow_right _)
  obtain ⟨d, hdC, hd⟩ := Nat.exists_infinite_primes (C + 2)
  have hd₂ : d ≠ 2 := by omega
  let G := C * d ^ 2
  have hG : 0 < G := Nat.mul_pos hC (pow_pos hd.pos _)
  have hCG : C ∣ G := dvd_mul_right _ _
  have hdG : d ≤ G := Nat.le_of_dvd hG ((dvd_pow_self _ (by decide)).trans (dvd_mul_left _ _))
  obtain ⟨H, hH, hperiod⟩ := exists_factor_period L hQ hG
  obtain ⟨s, hsG, hs⟩ := Nat.exists_infinite_primes (G + 2)
  obtain ⟨r, hrs, hr, hrmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq s hH.ne' (Nat.coprime_one_left H)
  have hds : d + 1 < s := by omega
  let T := d ^ 2 * s * r
  have hCT : C.Coprime T := by
    have h (z : ℕ) (hz : z.Prime) (hcz : C < z) : C.Coprime z :=
      (hz.coprime_iff_not_dvd.mpr (fun hz' => hcz.not_ge (Nat.le_of_dvd hC hz'))).symm
    have hCG' := Nat.le_of_dvd hG hCG
    exact ((h d hd (by omega)).pow_right 2 |>.mul_right (h s hs (by omega))).mul_right
      (h r hr (by omega))
  have hT : 1 < T := one_lt_mul_of_le_of_lt
    (Nat.one_le_of_lt (Nat.mul_pos (pow_pos hd.pos _) hs.pos)) hr.one_lt
  have hTo : Odd T := ((hd.odd_of_ne_two hd₂).pow |>.mul
    (hs.odd_of_ne_two (by omega))).mul (hr.odd_of_ne_two (by omega))
  obtain ⟨p, hpB, hp, hpc₀, hmT⟩ := prime_in_signed_class (B := B) hC hcc hT hCT hε
  have hp2 : 2 < p := (le_max_right B 2).trans_lt hpB
  have hpo := hp.odd_of_ne_two hp2.ne'
  have hpA := hpc₀.of_dvd hAC
  have hpb := (hpA.of_dvd haA).trans hc₀a
  have hpco := coprime_of_congr hpA hcC
  have hεp : jacobiSym D p = ε := jacobi_modEq hpo hco (hpA.of_dvd hDA)
  let m := lucasPseudoprimeIndex L p
  have hm : (m : ℤ) = (p : ℤ) - ε := by
    dsimp only [m, lucasPseudoprimeIndex]
    change (((p : ℤ) - jacobiSym D p).toNat : ℤ) = _
    rw [hεp, Int.toNat_of_nonneg (by rcases hε with h | h <;> rw [h] <;> omega)]
  have hmT' : m ≡ T [MOD T ^ 2] := by simpa only [m, lucasPseudoprimeIndex, ← hεp] using hmT
  have hm₂ : m ≡ 2 ^ v * u [MOD 2 ^ (v + 1)] := by
    have h := signed_index_congr (ε := ε)
      (hpc₀.of_dvd (dvd_mul_left (2 ^ (v + 1)) A)) (by omega : 0 ≤ (p : ℤ) - ε)
      (by omega : 0 ≤ (c₀ : ℤ) - ε)
    change ((p : ℤ) - jacobiSym D p).toNat ≡ 2 ^ v * u [MOD 2 ^ (v + 1)]
    rw [hεp, ← hku]
    exact h
  obtain ⟨t, ht, htT, hmt⟩ := recover_index_factors hTo (by omega : 0 < T) hu hm₂ hmT'
  let W := s * r * t
  have hform : m = 2 ^ v * d ^ 2 * W := by rw [hmt]; dsimp [T, W]; ring
  have hhalf : m / 2 = 2 ^ (v - 1) * d ^ 2 * W := by
    have hv' : (2 : ℕ) ^ v = 2 ^ (v - 1) * 2 := by
      conv_lhs => rw [show v = v - 1 + 1 by omega, pow_succ]
    rw [hform, hv']
    have he : 2 ^ (v - 1) * 2 * d ^ 2 * W = (2 ^ (v - 1) * d ^ 2 * W) * 2 := by ring
    rw [he, Nat.mul_div_cancel _ (by decide)]
  have hWo : Odd W := ((hs.odd_of_ne_two (by omega)).mul
    (hr.odd_of_ne_two (by omega))).mul ht
  have hdW : d.Coprime W :=
    ((Nat.coprime_primes hd hs).mpr (by omega) |>.mul_right
      ((Nat.coprime_primes hd hr).mpr (by omega))).mul_right
      (htT.coprime_dvd_left ((dvd_pow_self _ (by decide)).trans
        ((dvd_mul_right _ _).trans (dvd_mul_right _ _))))
  have hrst : r.Coprime (s * t) :=
    ((Nat.coprime_primes hr hs).mpr (by omega)).mul_right
      (htT.coprime_dvd_left (dvd_mul_left _ _))
  let w := if jacobiSym L.q p = 1 then v - 1 else v
  have hw : w ≤ v := by dsimp [w]; split <;> omega
  let K := 2 ^ w * W
  have hK : 0 < K := Nat.mul_pos (pow_pos (by decide) _)
    (Nat.mul_pos (Nat.mul_pos hs.pos hr.pos) ht.pos)
  have hsK : s ∣ K := (dvd_mul_right s r).trans
    ((dvd_mul_right _ t).trans (dvd_mul_left _ _))
  have hrK : r ∣ K := (dvd_mul_left r s).trans
    ((dvd_mul_right _ t).trans (dvd_mul_left _ _))
  have hKm : K ∣ m := by
    rw [hform]
    exact mul_dvd_mul ((pow_dvd_pow 2 hw).trans (dvd_mul_right _ _)) (dvd_refl _)
  have hdm : d ∣ m := by
    rw [hform]
    exact (dvd_pow_self _ (by decide)).trans ((dvd_mul_left _ _).trans (dvd_mul_right _ _))
  have hpm : ¬ p ∣ m := by
    intro h
    have hz := Int.natCast_dvd_natCast.mpr h
    rw [hm] at hz
    have hh : (p : ℤ) ∣ ε := by
      simpa only [sub_sub_cancel] using dvd_sub (dvd_refl (p : ℤ)) hz
    rcases hε with he | he <;> rw [he] at hh
    · exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one hh
    · exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one (dvd_neg.mp hh)
  have hpdK : ¬ p ∣ d * K := fun h =>
    (hp.dvd_mul.mp h).elim (fun hl => hpm (hl.trans hdm)) (fun hl => hpm (hl.trans hKm))
  obtain ⟨i, hi, hpf, hrf⟩ := select_cyclotomic_factor L hQ hd hr hs hds hrs hrK hsK hK hp hpdK
  let n := d ^ i * K
  let j := d ^ i * (2 ^ w * (s * t))
  have hnj : n = j * r := by dsimp [n, K, j, W]; ring
  have hsj : s ∣ j := by dsimp [j]; exact
    (dvd_mul_right s t).trans ((dvd_mul_left _ _).trans (dvd_mul_left _ _))
  have hj₀ : 0 < j := Nat.mul_pos (pow_pos hd.pos _)
    (Nat.mul_pos (pow_pos (by decide) _) (Nat.mul_pos hs.pos ht.pos))
  have hj : 1 < j := hs.one_lt.trans_le (Nat.le_of_dvd hj₀ hsj)
  have hn : 2 < n := by
    rw [hnj]
    exact (by decide : 2 < 2 * 2).trans_le (Nat.mul_le_mul hj hr.two_le)
  have hrj : ¬ r ∣ j := by
    have hr₂ : r ≠ 2 := by omega
    have hrd : r ≠ d := by omega
    intro h
    rcases hr.dvd_mul.mp h with h | h
    · exact hrd ((Nat.prime_dvd_prime_iff_eq hr hd).mp (hr.dvd_of_dvd_pow h))
    · rcases hr.dvd_mul.mp h with h | h
      · exact hr₂ ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))
      · exact (hr.coprime_iff_not_dvd.mp hrst) h
  have hfg : lucasCyclotomic L n ≡ 1 [ZMOD G] := by
    rw [hnj]
    exact hperiod hr hrmod hrj hs (by omega) hsj hj
  let M := (lucasCyclotomic L n).toNat
  have hF := factor_gt_one L hL hQ hn
  have hcast : (M : ℤ) = lucasCyclotomic L n := Int.toNat_of_nonneg (by omega)
  have hM₀ : 1 < M := by omega
  have hMG : M ≡ 1 [MOD G] := by
    apply Int.natCast_modEq_iff.mp
    simpa only [hcast, Nat.cast_one] using hfg
  have hMo : Odd M := by
    apply Nat.odd_iff.mpr
    exact hMG.of_dvd (h2A.trans (hAC.trans hCG))
  have hFo : Odd (lucasCyclotomic L n) := hcast ▸ (by exact_mod_cast hMo : Odd (M : ℤ))
  have hMJ : jacobiSym D M = 1 := by
    exact (jacobi_modEq hMo odd_one (hMG.of_dvd (hDA.trans (hAC.trans hCG)))).trans
      (jacobiSym.one_right D)
  have hMn : M ≡ 1 [MOD n] := by
    apply Int.natCast_modEq_iff.mp
    have h := factor_congr_rank L hQ (by omega : M ≠ 0) hMo fun ℓ hℓ hℓM =>
      hrf ℓ hℓ (by rw [← hcast]; exact Int.natCast_dvd_natCast.mpr hℓM)
    simpa only [D, hMJ, Nat.cast_one] using h
  have hMW := hMn.of_dvd ((dvd_mul_left W (2 ^ w)).trans (dvd_mul_left K (d ^ i)))
  have hModG : 2 ^ (v + 1) * d ^ 2 ∣ G := by
    dsimp [G, C]
    exact mul_dvd_mul (dvd_mul_left _ _) (dvd_refl _)
  have hcop : (2 ^ (v + 1) * d ^ 2).Coprime W :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr hWo.not_two_dvd_nat).pow_left _).mul_left
      (hdW.pow_left _)
  have hMm : M ≡ 1 [MOD 2 * m] := by
    have h := Nat.mod_lcm (hMG.of_dvd hModG) hMW
    rw [hcop.lcm_eq_mul] at h
    convert h using 1
    rw [hform, pow_succ]
    ring
  have hcM := coprime_of_congr hMG (Nat.coprime_one_left G)
  have hpM : p.Coprime M := hp.coprime_iff_not_dvd.mpr fun h =>
    hpf (by rw [← hcast]; exact Int.natCast_dvd_natCast.mpr h)
  have hpP := coprime_int_of_natAbs (hpco.coprime_dvd_right hPA)
  have hMP := coprime_int_of_natAbs (hcM.coprime_dvd_right (hPA.trans (hAC.trans hCG)))
  have hpD := coprime_int_of_natAbs
    (hpco.coprime_dvd_right ((dvd_mul_left _ 4).trans hDA))
  have hMD := coprime_int_of_natAbs
    (hcM.coprime_dvd_right ((dvd_mul_left _ 4).trans (hDA.trans (hAC.trans hCG))))
  have habs := factor_dvd_lucas L hQ (by omega : 1 < n) hFo (j := m / 2)
  have hnU (h : jacobiSym L.q p = 1) : n ∣ m / 2 := by
    have hw' : w = v - 1 := by simp [w, h]
    rw [hhalf]
    dsimp only [n, K]
    rw [hw', mul_comm (2 ^ (v - 1)) (d ^ 2), mul_assoc (d ^ 2)]
    exact mul_dvd_mul (pow_dvd_pow d hi) (dvd_refl _)
  have hnV (h : jacobiSym L.q p = -1) : n ∣ 2 * (m / 2) ∧ ¬ n ∣ m / 2 := by
    have hw' : w = v := by simp [w, h]
    have hdiv : 2 * (m / 2) = m := by
      have hv' : (2 : ℕ) ^ v = 2 ^ (v - 1) * 2 := by
        conv_lhs => rw [show v = v - 1 + 1 by omega, pow_succ]
      rw [hhalf, hform, hv']
      ring
    constructor
    · rw [hdiv, hform]
      dsimp only [n, K]
      rw [hw', mul_comm (2 ^ v) (d ^ 2), mul_assoc (d ^ 2)]
      exact mul_dvd_mul (pow_dvd_pow d hi) (dvd_refl _)
    · intro hnd
      have h2n : 2 ^ v ∣ n := by
        dsimp [n, K]
        rw [hw']
        exact (dvd_mul_right _ _).trans (dvd_mul_left _ _)
      have h := h2n.trans hnd
      have hv' : (2 : ℕ) ^ v = 2 ^ (v - 1) * 2 := by
        conv_lhs => rw [show v = v - 1 + 1 by omega, pow_succ]
      rw [hhalf, hv', mul_assoc] at h
      have ho : Odd (d ^ 2 * W) := (hd.odd_of_ne_two hd₂).pow.mul hWo
      exact ho.not_two_dvd_nat (Nat.dvd_of_mul_dvd_mul_left (by positivity) h)
  have hFrob : IsLucasFrobeniusPseudoprime L (p * M) :=
    frobenius_of_progression_factor L hL hQ hp hpo hM₀ hMo hpM
      (by rw [Nat.cast_mul]; exact hpP.mul_left hMP)
      (by rw [Nat.cast_mul]; exact hpD.mul_left hMD) hpD hMJ hMm
      (fun h => hcast ▸ habs.1 (hnU h))
      (fun h => hcast ▸ habs.2 (hnV h).1 (hnV h).2)
  refine ⟨p * M, ⟨?_, hFrob⟩, (le_max_left B 2 |>.trans_lt hpB).trans_le ?_⟩
  · exact (by simpa only [mul_one] using
      (Nat.ModEq.refl p).mul (hMG.of_dvd (haA.trans (hAC.trans hCG))) :
        p * M ≡ p [MOD a]).trans hpb
  · exact Nat.le_mul_of_pos_right p (by omega)

end

end MetaMathlibExt
