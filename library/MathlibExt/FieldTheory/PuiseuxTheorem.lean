/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.LaurentSeries
public import MathlibExt.FieldTheory.HahnSeriesRatAlgClosed

import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.HahnSeries.Valuation
import Mathlib.RingTheory.Valuation.ValuationSubring
import MathlibExt.NumberTheory.HenselFactorization
import MathlibExt.RingTheory.HahnSeries.LaurentExpandDecimate

/-!
# Puiseux's theorem

This file proves algebraic closedness of rational-exponent Hahn series and identifies the
bounded-denominator subfield as an algebraic closure of the Laurent series field. It also
records the standard fraction-field equivalence for Laurent and power series.
-/

@[expose] public section

namespace MetaMathlibExt

noncomputable section

open Polynomial

private def puiseux_hahnVal (K : Type*) [Field K] :
    Valuation (HahnSeries Rat K) (Multiplicative (WithTop Rat)ᵒᵈ) :=
  AddValuation.toValuation (HahnSeries.addVal Rat K)

private abbrev puiseuxValuationRing (K : Type*) [Field K] :=
  (puiseux_hahnVal K).valuationSubring

/-- For a field $K$ and a Hahn series $x$ over $K$ with rational exponents, $x$ lies in the
valuation ring of the order valuation if and only if $0 \le \operatorname{ord}(x)$, where
$\operatorname{ord}(0) = \infty$. -/
private theorem puiseux_mem_valuationSubring_iff {K : Type*} [Field K]
    (x : HahnSeries Rat K) :
    x ∈ (puiseux_hahnVal K).valuationSubring ↔ 0 ≤ x.orderTop :=
  Iff.rfl

private theorem puiseux_nonneg_of_coeff_ne_zero {K : Type*} [Field K]
    (x : puiseuxValuationRing K) {q : Rat}
    (hq : (x : HahnSeries Rat K).coeff q ≠ 0) : 0 ≤ q := by
  have hxnonneg := (puiseux_mem_valuationSubring_iff (x : HahnSeries Rat K)).mp x.property
  exact_mod_cast hxnonneg.trans (HahnSeries.orderTop_le_of_coeff_ne_zero hq)

private def puiseux_residueHom {K : Type*} [Field K] :
    puiseuxValuationRing K →+* K where
  toFun x := (x : HahnSeries Rat K).coeff 0
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp
  map_mul' x y := by
    change (((x : puiseuxValuationRing K) : HahnSeries Rat K) *
      ((y : puiseuxValuationRing K) : HahnSeries Rat K)).coeff 0 = _
    rw [HahnSeries.coeff_mul]
    rw [Finset.sum_eq_single (0, 0)]
    · rintro ⟨a, b⟩ hab hne
      simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at hab
      have ha : 0 ≤ a := puiseux_nonneg_of_coeff_ne_zero x hab.1
      have hb : 0 ≤ b := puiseux_nonneg_of_coeff_ne_zero y hab.2.1
      have haz : a = 0 := by linarith [hab.2.2]
      have hbz : b = 0 := by linarith [hab.2.2]
      exact (hne (by simp [haz, hbz])).elim
    · intro hnot
      have hpair : ¬ ((x : HahnSeries Rat K).coeff 0 ≠ 0 ∧
          (y : HahnSeries Rat K).coeff 0 ≠ 0) := by
        rintro ⟨hx, hy⟩
        apply hnot
        exact Finset.mem_antidiagonal.mpr ⟨
          (HahnSeries.mem_support _ _).2 hx,
          (HahnSeries.mem_support _ _).2 hy, by simp⟩
      by_cases hx : (x : HahnSeries Rat K).coeff 0 = 0
      · simp [hx]
      · have hy : (y : HahnSeries Rat K).coeff 0 = 0 := by
          by_contra hy
          exact hpair ⟨hx, hy⟩
        simp [hy]

private def puiseux_residuePolynomial {K : Type*} [Field K]
    (p : (puiseuxValuationRing K)[X]) : K[X] :=
  p.map puiseux_residueHom

namespace puiseux

private abbrev O (K : Type*) [Field K] := puiseuxValuationRing K

private def lowerSupport {K : Type*} [Field K]
    (f : (HahnSeries Rat K)[X]) : Finset ℕ :=
  f.support.erase f.natDegree

private theorem lowerSupport_nonempty {K : Type*} [Field K]
    (f : (HahnSeries Rat K)[X]) (hf : f.Monic)
    (hpow : f ≠ X ^ f.natDegree) : (lowerSupport f).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  apply hpow
  ext i
  by_cases hi : i = f.natDegree
  · subst i
    rw [hf.coeff_natDegree]
    simp
  · have hisupp : i ∉ f.support := by
      intro hisupp
      have hiLower : i ∈ lowerSupport f :=
        Finset.mem_erase.mpr ⟨hi, hisupp⟩
      rw [hempty] at hiLower
      simp at hiLower
    rw [Polynomial.notMem_support_iff.mp hisupp]
    simp [Polynomial.coeff_X_pow, hi]

private def newtonRatio {K : Type*} [Field K]
    (f : (HahnSeries Rat K)[X]) (i : ℕ) : Rat :=
  (f.coeff i).order / ((f.natDegree - i : ℕ) : Rat)

private noncomputable def newtonSlope {K : Type*} [Field K]
    (f : (HahnSeries Rat K)[X]) (hf : f.Monic)
    (hpow : f ≠ X ^ f.natDegree) : Rat :=
  let s := (lowerSupport f).image (newtonRatio f)
  s.min' (Finset.image_nonempty.mpr (lowerSupport_nonempty f hf hpow))

private theorem newtonSlope_le_ratio {K : Type*} [Field K]
    (f : (HahnSeries Rat K)[X]) (hf : f.Monic)
    (hpow : f ≠ X ^ f.natDegree) {i : ℕ} (hi : i ∈ lowerSupport f) :
    newtonSlope f hf hpow ≤ newtonRatio f i := by
  apply Finset.min'_le
  exact Finset.mem_image.mpr ⟨i, hi, rfl⟩

private theorem exists_newtonSlope_eq_ratio {K : Type*} [Field K]
    (f : (HahnSeries Rat K)[X]) (hf : f.Monic)
    (hpow : f ≠ X ^ f.natDegree) :
    ∃ i ∈ lowerSupport f, newtonSlope f hf hpow = newtonRatio f i := by
  let s := (lowerSupport f).image (newtonRatio f)
  have hmem := s.min'_mem
    (Finset.image_nonempty.mpr (lowerSupport_nonempty f hf hpow))
  obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmem
  exact ⟨i, hi, by simpa [newtonSlope, s] using heq.symm⟩

private theorem lowerSupport_lt_natDegree {K : Type*} [Field K]
    (f : (HahnSeries Rat K)[X]) {i : ℕ} (hi : i ∈ lowerSupport f) :
    i < f.natDegree := by
  have hi' := Finset.mem_erase.mp hi
  exact lt_of_le_of_ne (Polynomial.le_natDegree_of_mem_supp i hi'.2) hi'.1

private theorem newtonSlope_mul_le_order {K : Type*} [Field K]
    (f : (HahnSeries Rat K)[X]) (hf : f.Monic)
    (hpow : f ≠ X ^ f.natDegree) {i : ℕ} (hi : i ∈ lowerSupport f) :
    ((f.natDegree - i : ℕ) : Rat) * newtonSlope f hf hpow ≤
      (f.coeff i).order := by
  have hpos : (0 : Rat) < (f.natDegree - i : ℕ) := by
    exact_mod_cast Nat.sub_pos_of_lt (lowerSupport_lt_natDegree f hi)
  have hle := newtonSlope_le_ratio f hf hpow hi
  rw [newtonRatio] at hle
  simpa [mul_comm] using (le_div_iff₀ hpos).mp hle

private def scaledCoeff {K : Type*} [Field K]
    (f : (HahnSeries Rat K)[X]) (s : Rat) (i : ℕ) : HahnSeries Rat K :=
  HahnSeries.single (((i : Rat) - (f.natDegree : Rat)) * s) 1 * f.coeff i

private theorem scaledCoeff_orderTop_nonneg {K : Type*} [Field K]
    (f : (HahnSeries Rat K)[X]) (hf : f.Monic)
    (hpow : f ≠ X ^ f.natDegree) (i : ℕ) (hi : i ≤ f.natDegree) :
    (0 : WithTop Rat) ≤ (scaledCoeff f (newtonSlope f hf hpow) i).orderTop := by
  by_cases hcoeff : f.coeff i = 0
  · simp [scaledCoeff, hcoeff]
  · rw [scaledCoeff, HahnSeries.orderTop_mul,
      HahnSeries.orderTop_single one_ne_zero,
      ← HahnSeries.order_eq_orderTop_of_ne_zero hcoeff]
    apply WithTop.coe_le_coe.mpr
    by_cases hin : i = f.natDegree
    · subst i
      rw [hf.coeff_natDegree, HahnSeries.order_one]
      simp
    · have hiLower : i ∈ lowerSupport f := by
        apply Finset.mem_erase.mpr
        exact ⟨hin, Polynomial.mem_support_iff.mpr hcoeff⟩
      have hbound := newtonSlope_mul_le_order f hf hpow hiLower
      have hcast : ((f.natDegree - i : ℕ) : Rat) =
          (f.natDegree : Rat) - (i : Rat) := by
        rw [Nat.cast_sub hi]
      rw [hcast] at hbound
      linarith

private def integralScaledCoeff {K : Type*} [Field K]
    (f : (HahnSeries Rat K)[X]) (hf : f.Monic)
    (hpow : f ≠ X ^ f.natDegree) (i : Fin (f.natDegree + 1)) : O K :=
  ⟨scaledCoeff f (newtonSlope f hf hpow) i, (puiseux_mem_valuationSubring_iff _).mpr <|
    scaledCoeff_orderTop_nonneg f hf hpow i (Nat.lt_succ_iff.mp i.isLt)⟩

private noncomputable def newtonPolynomial {K : Type*} [Field K]
    (f : (HahnSeries Rat K)[X]) (hf : f.Monic)
    (hpow : f ≠ X ^ f.natDegree) : (O K)[X] := by
  classical
  exact Polynomial.ofFn (f.natDegree + 1) (integralScaledCoeff f hf hpow)

private theorem coeff_newtonPolynomial {K : Type*} [Field K]
    (f : (HahnSeries Rat K)[X]) (hf : f.Monic)
    (hpow : f ≠ X ^ f.natDegree) (i : ℕ) (hi : i ≤ f.natDegree) :
    (newtonPolynomial f hf hpow).coeff i =
      integralScaledCoeff f hf hpow ⟨i, Nat.lt_succ_of_le hi⟩ := by
  classical
  simpa [newtonPolynomial] using
    Polynomial.ofFn_coeff_eq_val_of_lt
      (integralScaledCoeff f hf hpow) (Nat.lt_succ_of_le hi)

private theorem coe_coeff_newtonPolynomial {K : Type*} [Field K]
    (f : (HahnSeries Rat K)[X]) (hf : f.Monic)
    (hpow : f ≠ X ^ f.natDegree) (i : ℕ) (hi : i ≤ f.natDegree) :
    (((newtonPolynomial f hf hpow).coeff i : O K) : HahnSeries Rat K) =
      scaledCoeff f (newtonSlope f hf hpow) i := by
  rw [coeff_newtonPolynomial f hf hpow i hi]
  rfl

private theorem newtonPolynomial_natDegree_le {K : Type*} [Field K]
    (f : (HahnSeries Rat K)[X]) (hf : f.Monic)
    (hpow : f ≠ X ^ f.natDegree) :
    (newtonPolynomial f hf hpow).natDegree ≤ f.natDegree := by
  classical
  have hlt : (newtonPolynomial f hf hpow).natDegree < f.natDegree + 1 := by
    simpa [newtonPolynomial] using
      Polynomial.ofFn_natDegree_lt (R := O K)
        (n := f.natDegree + 1) (by omega)
        (integralScaledCoeff f hf hpow)
  exact Nat.lt_succ_iff.mp hlt

private theorem newtonPolynomial_coeff_natDegree {K : Type*} [Field K]
    (f : (HahnSeries Rat K)[X]) (hf : f.Monic)
    (hpow : f ≠ X ^ f.natDegree) :
    (newtonPolynomial f hf hpow).coeff f.natDegree = 1 := by
  apply Subtype.ext
  rw [coe_coeff_newtonPolynomial f hf hpow f.natDegree le_rfl]
  simp [scaledCoeff, hf.coeff_natDegree]

private theorem newtonPolynomial_monic {K : Type*} [Field K]
    (f : (HahnSeries Rat K)[X]) (hf : f.Monic)
    (hpow : f ≠ X ^ f.natDegree) : (newtonPolynomial f hf hpow).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one f.natDegree
    (newtonPolynomial_natDegree_le f hf hpow)
    (newtonPolynomial_coeff_natDegree f hf hpow)

private theorem newtonPolynomial_natDegree {K : Type*} [Field K]
    (f : (HahnSeries Rat K)[X]) (hf : f.Monic)
    (hpow : f ≠ X ^ f.natDegree) :
    (newtonPolynomial f hf hpow).natDegree = f.natDegree := by
  apply Nat.le_antisymm (newtonPolynomial_natDegree_le f hf hpow)
  apply Polynomial.le_natDegree_of_ne_zero
  rw [newtonPolynomial_coeff_natDegree f hf hpow]
  exact one_ne_zero

private theorem newtonPolynomial_nextCoeff_eq_zero {K : Type*} [Field K]
    (f : (HahnSeries Rat K)[X]) (hf : f.Monic) (hn : 0 < f.natDegree)
    (hnext : f.nextCoeff = 0) (hpow : f ≠ X ^ f.natDegree) :
    (newtonPolynomial f hf hpow).nextCoeff = 0 := by
  have hpdeg := newtonPolynomial_natDegree f hf hpow
  rw [nextCoeff_of_natDegree_pos (hpdeg.symm ▸ hn), hpdeg]
  have hpred : f.natDegree - 1 ≤ f.natDegree := Nat.sub_le _ _
  apply Subtype.ext
  rw [coe_coeff_newtonPolynomial f hf hpow (f.natDegree - 1) hpred]
  have hcoeff : f.coeff (f.natDegree - 1) = 0 := by
    rw [← nextCoeff_of_natDegree_pos hn]
    exact hnext
  simp [scaledCoeff, hcoeff]

private theorem residuePolynomial_monic {K : Type*} [Field K]
    (f : (HahnSeries Rat K)[X]) (hf : f.Monic)
    (hpow : f ≠ X ^ f.natDegree) :
    (puiseux_residuePolynomial (newtonPolynomial f hf hpow)).Monic :=
  (newtonPolynomial_monic f hf hpow).map puiseux_residueHom

private theorem residuePolynomial_natDegree {K : Type*} [Field K]
    (f : (HahnSeries Rat K)[X]) (hf : f.Monic)
    (hpow : f ≠ X ^ f.natDegree) :
    (puiseux_residuePolynomial (newtonPolynomial f hf hpow)).natDegree =
      f.natDegree := by
  rw [puiseux_residuePolynomial,
    (newtonPolynomial_monic f hf hpow).natDegree_map puiseux_residueHom,
    newtonPolynomial_natDegree]

private theorem residuePolynomial_nextCoeff_eq_zero {K : Type*} [Field K]
    (f : (HahnSeries Rat K)[X]) (hf : f.Monic) (hn : 0 < f.natDegree)
    (hnext : f.nextCoeff = 0) (hpow : f ≠ X ^ f.natDegree) :
    (puiseux_residuePolynomial (newtonPolynomial f hf hpow)).nextCoeff = 0 := by
  have hunit : IsUnit (newtonPolynomial f hf hpow).leadingCoeff := by
    rw [(newtonPolynomial_monic f hf hpow).leadingCoeff]
    exact isUnit_one
  rw [puiseux_residuePolynomial,
    Polynomial.nextCoeff_map_eq_of_isUnit_leadingCoeff puiseux_residueHom hunit,
    newtonPolynomial_nextCoeff_eq_zero f hf hn hnext hpow, map_zero]

private theorem exists_residuePolynomial_coeff_ne_zero {K : Type*} [Field K]
    (f : (HahnSeries Rat K)[X]) (hf : f.Monic)
    (hpow : f ≠ X ^ f.natDegree) :
    ∃ i < f.natDegree,
      (puiseux_residuePolynomial (newtonPolynomial f hf hpow)).coeff i ≠ 0 := by
  obtain ⟨i, hiLower, hslope⟩ := exists_newtonSlope_eq_ratio f hf hpow
  have hi : i < f.natDegree := lowerSupport_lt_natDegree f hiLower
  have hcoeff : f.coeff i ≠ 0 :=
    Polynomial.mem_support_iff.mp (Finset.mem_erase.mp hiLower).2
  have hdenom : (0 : Rat) < (f.natDegree - i : ℕ) := by
    exact_mod_cast Nat.sub_pos_of_lt hi
  have hmul : ((f.natDegree - i : ℕ) : Rat) *
      newtonSlope f hf hpow = (f.coeff i).order := by
    rw [hslope, newtonRatio]
    simpa [mul_comm] using
      (div_mul_cancel₀ (f.coeff i).order hdenom.ne')
  have hcast : ((f.natDegree - i : ℕ) : Rat) =
      (f.natDegree : Rat) - (i : Rat) := by
    rw [Nat.cast_sub hi.le]
  rw [hcast] at hmul
  have horder : (scaledCoeff f (newtonSlope f hf hpow) i).orderTop =
      (0 : Rat) := by
    rw [scaledCoeff, HahnSeries.orderTop_mul,
      HahnSeries.orderTop_single one_ne_zero,
      ← HahnSeries.order_eq_orderTop_of_ne_zero hcoeff]
    apply WithTop.coe_eq_coe.mpr
    linarith
  refine ⟨i, hi, ?_⟩
  rw [puiseux_residuePolynomial, Polynomial.coeff_map]
  change (((newtonPolynomial f hf hpow).coeff i : O K) :
    HahnSeries Rat K).coeff 0 ≠ 0
  rw [coe_coeff_newtonPolynomial f hf hpow i hi.le]
  exact HahnSeries.coeff_orderTop_ne horder

private theorem residuePolynomial_ne_X_pow {K : Type*} [Field K]
    (f : (HahnSeries Rat K)[X]) (hf : f.Monic)
    (hpow : f ≠ X ^ f.natDegree) :
    puiseux_residuePolynomial (newtonPolynomial f hf hpow) ≠
      X ^ f.natDegree := by
  obtain ⟨i, hi, hcoeff⟩ := exists_residuePolynomial_coeff_ne_zero f hf hpow
  intro heq
  have heqcoeff := congrArg (fun p : K[X] ↦ p.coeff i) heq
  simp only [Polynomial.coeff_X_pow, hi.ne, reduceIte] at heqcoeff
  exact hcoeff heqcoeff

private theorem scaledCoeff_eq {K : Type*} [Field K]
    (f : (HahnSeries Rat K)[X]) (s : Rat) (i : ℕ) :
    scaledCoeff f s i =
      HahnSeries.single (-((f.natDegree : Rat) * s)) 1 *
        (f.coeff i * (HahnSeries.single s 1) ^ i) := by
  rw [scaledCoeff]
  calc
    HahnSeries.single (((i : Rat) - (f.natDegree : Rat)) * s) 1 * f.coeff i =
        (HahnSeries.single (-((f.natDegree : Rat) * s)) 1 *
          HahnSeries.single ((i : Rat) * s) 1) * f.coeff i := by
      rw [HahnSeries.single_mul_single, one_mul]
      apply congrArg (fun q : Rat ↦ HahnSeries.single q 1 * f.coeff i)
      ring
    _ = HahnSeries.single (-((f.natDegree : Rat) * s)) 1 *
        (f.coeff i * HahnSeries.single ((i : Rat) * s) 1) := by
      ac_rfl
    _ = HahnSeries.single (-((f.natDegree : Rat) * s)) 1 *
        (f.coeff i * (HahnSeries.single s 1) ^ i) := by
      rw [HahnSeries.single_pow]
      simp [nsmul_eq_mul]

private theorem map_newtonPolynomial {K : Type*} [Field K]
    (f : (HahnSeries Rat K)[X]) (hf : f.Monic)
    (hpow : f ≠ X ^ f.natDegree) :
    (newtonPolynomial f hf hpow).map
        (ValuationSubring.subtype (O K)) =
      C (HahnSeries.single
          (-((f.natDegree : Rat) * newtonSlope f hf hpow)) 1) *
        f.comp (C (HahnSeries.single (newtonSlope f hf hpow) 1) * X) := by
  apply Polynomial.ext
  intro i
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul,
    Polynomial.comp_C_mul_X_coeff]
  by_cases hi : i ≤ f.natDegree
  · change (((newtonPolynomial f hf hpow).coeff i : O K) :
      HahnSeries Rat K) = _
    rw [coe_coeff_newtonPolynomial f hf hpow i hi]
    exact scaledCoeff_eq f (newtonSlope f hf hpow) i
  · have hlt : f.natDegree < i := Nat.lt_of_not_ge hi
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt <|
      (newtonPolynomial_natDegree f hf hpow).symm ▸ hlt]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    simp

private theorem root_of_root_newtonPolynomial {K : Type*} [Field K]
    (f : (HahnSeries Rat K)[X]) (hf : f.Monic)
    (hpow : f ≠ X ^ f.natDegree) {x : HahnSeries Rat K}
    (hx : ((newtonPolynomial f hf hpow).map
      (ValuationSubring.subtype (O K))).IsRoot x) :
    f.IsRoot (HahnSeries.single (newtonSlope f hf hpow) 1 * x) := by
  rw [Polynomial.IsRoot] at hx ⊢
  rw [map_newtonPolynomial f hf hpow, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X] at hx
  rcases mul_eq_zero.mp hx with hscale | hroot
  · exact (HahnSeries.single_ne_zero one_ne_zero hscale).elim
  · exact hroot

private theorem nextCoeff_comp_X_add_C {L : Type*} [Field L]
    (p : L[X]) (hp : p.Monic) (hn : 0 < p.natDegree) (c : L) :
    (p.comp (X + C c)).nextCoeff = p.nextCoeff + p.natDegree • c := by
  let n := p.natDegree
  have hn' : 0 < n := hn
  have hcompdeg : (p.comp (X + C c)).natDegree = n := by
    change (p.taylor c).natDegree = n
    simp [n]
  rw [nextCoeff_of_natDegree_pos (hcompdeg ▸ hn')]
  rw [hcompdeg]
  change (p.taylor c).coeff (n - 1) = _
  rw [Polynomial.taylor_coeff]
  have hhasse : p.hasseDeriv (n - 1) =
      C p.nextCoeff + C (n : L) * X := by
    ext k
    by_cases hk0 : k = 0
    · subst k
      rw [Polynomial.hasseDeriv_coeff]
      simp [n, nextCoeff_of_natDegree_pos hn]
    by_cases hk1 : k = 1
    · subst k
      rw [Polynomial.hasseDeriv_coeff]
      have hsum : 1 + (n - 1) = n := by omega
      rw [hsum, coeff_natDegree, hp.leadingCoeff]
      have hchoose : n.choose (n - 1) = n := by
        rw [Nat.choose_symm (by omega), Nat.choose_one_right]
      simp [hchoose]
    · rw [Polynomial.hasseDeriv_coeff]
      have hk2 : 2 ≤ k := by omega
      have hlt : n < k + (n - 1) := by omega
      rw [coeff_eq_zero_of_natDegree_lt (by simpa [n] using hlt)]
      rw [coeff_add, coeff_C_of_ne_zero hk0, coeff_C_mul_X]
      simp [hk1]
  rw [hhasse]
  simp [nsmul_eq_mul, mul_comm, n]

private theorem split_residue {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] (r : K[X]) (n : ℕ) (hr : r.Monic) (hn : 0 < n)
    (hrdeg : r.natDegree = n) (hrnext : r.nextCoeff = 0)
    (hrpow : r ≠ X ^ n) :
    ∃ g h : K[X], g.Monic ∧ h.Monic ∧ r = g * h ∧ IsCoprime g h ∧
      0 < g.natDegree ∧ g.natDegree < n ∧
      0 < h.natDegree ∧ h.natDegree < n := by
  have hr0 : r ≠ 0 := hr.ne_zero
  have hrnatpos : 0 < r.natDegree := hrdeg.symm ▸ hn
  have hrdegree : r.degree ≠ 0 :=
    (Polynomial.natDegree_pos_iff_degree_pos.mp hrnatpos).ne'
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root r hrdegree
  let m := r.rootMultiplicity a
  let g : K[X] := (X - C a) ^ m
  let h : K[X] := r /ₘ g
  have hmpos : 0 < m := (Polynomial.rootMultiplicity_pos hr0).mpr ha
  have hg : g.Monic := (monic_X_sub_C a).pow m
  have hfac' : g * h = r := by
    exact Polynomial.pow_mul_divByMonic_rootMultiplicity_eq r a
  have hh : h.Monic := hg.of_mul_monic_left (hfac' ▸ hr)
  have hgdeg : g.natDegree = m := by simp [g]
  have hsumdeg : m + h.natDegree = n := by
    rw [← hgdeg, ← (hg.natDegree_mul hh), hfac', hrdeg]
  have hmlt : m < n := by
    have hmle : m ≤ n := by omega
    apply lt_of_le_of_ne hmle
    intro hmn
    have hhdeg : h.natDegree = 0 := by omega
    have hh1 : h = 1 := Polynomial.eq_one_of_monic_natDegree_zero hh hhdeg
    have hr_eq_g : r = g := by simpa [hh1] using hfac'.symm
    have hnextg : g.nextCoeff = 0 := hr_eq_g ▸ hrnext
    have hna : n • (-a) = 0 := by
      rw [show n = m by omega, ← Polynomial.nextCoeff_X_sub_C a,
        ← (monic_X_sub_C a).nextCoeff_pow]
      exact hnextg
    have ha0 : a = 0 := by
      rw [nsmul_eq_mul] at hna
      have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      rcases mul_eq_zero.mp hna with h | h
      · exact (hnK h).elim
      · exact neg_eq_zero.mp h
    apply hrpow
    rw [hr_eq_g]
    change (X - C a) ^ m = X ^ n
    rw [show m = n by omega, ha0]
    simp
  have hhpos : 0 < h.natDegree := by omega
  have hh_lt : h.natDegree < n := by omega
  have hndvd : ¬ (X - C a) ∣ h := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
    exact Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero a hr0
  have hcoplin : IsCoprime (X - C a) h :=
    (Polynomial.prime_X_sub_C a).coprime_iff_not_dvd.mpr hndvd
  have hcop : IsCoprime g h := hcoplin.pow_left
  refine ⟨g, h, hg, hh, hfac'.symm, hcop, ?_, ?_, hhpos, hh_lt⟩
  · rw [hgdeg]
    exact hmpos
  · rw [hgdeg]
    exact hmlt

private def center {L : Type*} [Field L] (f : L[X]) : L :=
  -f.nextCoeff / (f.natDegree : L)

private def depressed {L : Type*} [Field L] (f : L[X]) : L[X] :=
  f.comp (X + C (center f))

private theorem depressed_monic {L : Type*} [Field L]
    (f : L[X]) (hf : f.Monic) : (depressed f).Monic :=
  hf.comp_X_add_C (center f)

private theorem depressed_natDegree {L : Type*} [Field L] (f : L[X]) :
    (depressed f).natDegree = f.natDegree := by
  change (f.taylor (center f)).natDegree = f.natDegree
  simp

private theorem depressed_nextCoeff {L : Type*} [Field L] [CharZero L]
    (f : L[X]) (hf : f.Monic) (hn : 0 < f.natDegree) :
    (depressed f).nextCoeff = 0 := by
  rw [depressed, nextCoeff_comp_X_add_C f hf hn, center]
  rw [nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hn.ne']
  ring

private theorem root_of_root_depressed {L : Type*} [Field L]
    (f : L[X]) {x : L} (hx : (depressed f).IsRoot x) :
    f.IsRoot (x + center f) := by
  rw [depressed, Polynomial.IsRoot, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hx
  exact hx

end puiseux

private theorem puiseux_fractionRing_equiv {K : Type*} [Field K] :
    Nonempty (LaurentSeries K ≃+* FractionRing (PowerSeries K)) :=
  ⟨(FractionRing.algEquiv (PowerSeries K) (LaurentSeries K)).symm.toRingEquiv⟩

private def puiseux_indexHom (n : ℕ) : ℤ →+ Rat where
  toFun m := (m : Rat) / (n : Rat)
  map_zero' := by simp
  map_add' a b := by push_cast; ring

private theorem puiseux_indexHom_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (puiseux_indexHom n) := by
  intro a b hab
  apply Int.cast_injective (α := Rat)
  exact (div_left_inj' (by exact_mod_cast hn.ne')).mp hab

private theorem puiseux_indexHom_le_iff {n : ℕ} (hn : 0 < n) (a b : ℤ) :
    puiseux_indexHom n a ≤ puiseux_indexHom n b ↔ a ≤ b := by
  rw [show puiseux_indexHom n a = (a : Rat) / (n : Rat) from rfl,
    show puiseux_indexHom n b = (b : Rat) / (n : Rat) from rfl,
    div_le_div_iff_of_pos_right (by exact_mod_cast hn)]
  norm_cast

private def puiseux_indexEmbedding (n : ℕ) (hn : 0 < n) : ℤ ↪o Rat where
  toFun := puiseux_indexHom n
  inj' := puiseux_indexHom_injective hn
  map_rel_iff' := by
    intro a b
    change puiseux_indexHom n a ≤ puiseux_indexHom n b ↔ a ≤ b
    exact puiseux_indexHom_le_iff hn a b

private theorem puiseux_indexEmbedding_apply {n : ℕ} (hn : 0 < n) (m : ℤ) :
    puiseux_indexEmbedding n hn m = (m : Rat) / (n : Rat) :=
  rfl

private noncomputable def puiseux_levelHom {K : Type*} [Field K] (n : ℕ) (hn : 0 < n) :
    LaurentSeries K →+* HahnSeries Rat K :=
  HahnSeries.embDomainRingHom (puiseux_indexHom n) (puiseux_indexHom_injective hn)
    (puiseux_indexHom_le_iff hn)

private theorem puiseux_levelHom_injective {K : Type*} [Field K] {n : ℕ} (hn : 0 < n) :
    Function.Injective (puiseux_levelHom (K := K) n hn) :=
  RingHom.injective _

private theorem puiseux_levelHom_apply {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    (x : LaurentSeries K) :
    puiseux_levelHom n hn x = HahnSeries.embDomain (puiseux_indexEmbedding n hn) x :=
  rfl

private def puiseuxAtLevel {K : Type*} [Field K] (n : ℕ) (x : HahnSeries Rat K) : Prop :=
  ∀ r : Rat, HahnSeries.coeff x r ≠ 0 → ∃ m : ℤ, r = (m : Rat) / (n : Rat)

private theorem puiseux_levelHom_atLevel {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    (x : LaurentSeries K) : puiseuxAtLevel n (puiseux_levelHom n hn x) := by
  intro r hr
  have hrange : r ∈ Set.range (puiseux_indexEmbedding n hn) := by
    by_contra h
    rw [puiseux_levelHom_apply hn,
      HahnSeries.embDomain_of_notMem_range (f := puiseux_indexEmbedding n hn) h] at hr
    exact hr rfl
  obtain ⟨m, rfl⟩ := hrange
  exact ⟨m, rfl⟩

private noncomputable def puiseux_pullback {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    (x : HahnSeries Rat K) : LaurentSeries K :=
  HahnSeries.mk (fun m : ℤ ↦ x.coeff (puiseux_indexEmbedding n hn m)) <| by
    apply Set.IsWF.isPWO
    have h := Set.WellFoundedOn.mapsTo (puiseux_indexEmbedding n hn) (s := x.support)
      (t := Function.support fun m : ℤ ↦ x.coeff (puiseux_indexEmbedding n hn m))
      (by
        intro m hm
        exact (HahnSeries.mem_support x _).2 hm)
      x.isWF_support
    exact h.mono' fun a _ b _ hab ↦ (puiseux_indexEmbedding n hn).lt_iff_lt.mpr hab

private theorem puiseux_levelHom_pullback {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    (x : HahnSeries Rat K) (hx : puiseuxAtLevel n x) :
    puiseux_levelHom n hn (puiseux_pullback hn x) = x := by
  ext r
  by_cases hr : r ∈ Set.range (puiseux_indexEmbedding n hn)
  · obtain ⟨m, rfl⟩ := hr
    simp [puiseux_levelHom_apply, puiseux_pullback]
  · rw [puiseux_levelHom_apply,
      HahnSeries.embDomain_of_notMem_range (f := puiseux_indexEmbedding n hn) hr]
    symm
    by_contra hcoeff
    obtain ⟨m, hm⟩ := hx r hcoeff
    apply hr
    exact ⟨m, hm.symm⟩

private theorem puiseux_atLevel_iff {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    (x : HahnSeries Rat K) :
    puiseuxAtLevel n x ↔ ∃ z : LaurentSeries K, puiseux_levelHom n hn z = x := by
  constructor
  · intro hx
    exact ⟨puiseux_pullback hn x, puiseux_levelHom_pullback hn x hx⟩
  · rintro ⟨z, rfl⟩
    exact puiseux_levelHom_atLevel hn z

private def puiseuxBounded {K : Type*} [Field K] (x : HahnSeries Rat K) : Prop :=
  ∃ n : ℕ, 0 < n ∧ puiseuxAtLevel n x

private theorem puiseux_atLevel_mul_denominator {K : Type*} [Field K] {n k : ℕ}
    (hn : 0 < n) (hk : 0 < k) {x : HahnSeries Rat K} (hx : puiseuxAtLevel n x) :
    puiseuxAtLevel (n * k) x := by
  intro r hr
  obtain ⟨m, rfl⟩ := hx r hr
  refine ⟨m * (k : ℤ), ?_⟩
  push_cast
  field_simp [hn.ne', hk.ne']

private theorem puiseux_bounded_zero {K : Type*} [Field K] :
    puiseuxBounded (0 : HahnSeries Rat K) := by
  refine ⟨1, by norm_num, ?_⟩
  simpa using puiseux_levelHom_atLevel (K := K) (n := 1) (by norm_num)
    (0 : LaurentSeries K)

private theorem puiseux_bounded_one {K : Type*} [Field K] :
    puiseuxBounded (1 : HahnSeries Rat K) := by
  refine ⟨1, by norm_num, ?_⟩
  simpa using puiseux_levelHom_atLevel (K := K) (n := 1) (by norm_num)
    (1 : LaurentSeries K)

private theorem puiseux_bounded_neg {K : Type*} [Field K] {x : HahnSeries Rat K}
    (hx : puiseuxBounded x) : puiseuxBounded (-x) := by
  obtain ⟨n, hn, hx⟩ := hx
  refine ⟨n, hn, (puiseux_atLevel_iff hn (-x)).2 ?_⟩
  obtain ⟨z, rfl⟩ := (puiseux_atLevel_iff hn x).1 hx
  exact ⟨-z, map_neg (puiseux_levelHom n hn) z⟩

private theorem puiseux_bounded_inv {K : Type*} [Field K] {x : HahnSeries Rat K}
    (hx : puiseuxBounded x) : puiseuxBounded x⁻¹ := by
  obtain ⟨n, hn, hx⟩ := hx
  refine ⟨n, hn, (puiseux_atLevel_iff hn x⁻¹).2 ?_⟩
  obtain ⟨z, rfl⟩ := (puiseux_atLevel_iff hn x).1 hx
  exact ⟨z⁻¹, map_inv₀ (puiseux_levelHom n hn) z⟩

private theorem puiseux_common_level {K : Type*} [Field K] {x y : HahnSeries Rat K}
    (hx : puiseuxBounded x) (hy : puiseuxBounded y) :
    ∃ n : ℕ, 0 < n ∧ puiseuxAtLevel n x ∧ puiseuxAtLevel n y := by
  obtain ⟨n, hn, hx⟩ := hx
  obtain ⟨m, hm, hy⟩ := hy
  refine ⟨n * m, Nat.mul_pos hn hm, puiseux_atLevel_mul_denominator hn hm hx, ?_⟩
  simpa [Nat.mul_comm] using puiseux_atLevel_mul_denominator hm hn hy

private theorem puiseux_bounded_add {K : Type*} [Field K] {x y : HahnSeries Rat K}
    (hx : puiseuxBounded x) (hy : puiseuxBounded y) : puiseuxBounded (x + y) := by
  obtain ⟨n, hn, hxn, hyn⟩ := puiseux_common_level hx hy
  refine ⟨n, hn, (puiseux_atLevel_iff hn (x + y)).2 ?_⟩
  obtain ⟨zx, hzx⟩ := (puiseux_atLevel_iff hn x).1 hxn
  obtain ⟨zy, hzy⟩ := (puiseux_atLevel_iff hn y).1 hyn
  exact ⟨zx + zy, by rw [map_add, hzx, hzy]⟩

private theorem puiseux_bounded_mul {K : Type*} [Field K] {x y : HahnSeries Rat K}
    (hx : puiseuxBounded x) (hy : puiseuxBounded y) : puiseuxBounded (x * y) := by
  obtain ⟨n, hn, hxn, hyn⟩ := puiseux_common_level hx hy
  refine ⟨n, hn, (puiseux_atLevel_iff hn (x * y)).2 ?_⟩
  obtain ⟨zx, hzx⟩ := (puiseux_atLevel_iff hn x).1 hxn
  obtain ⟨zy, hzy⟩ := (puiseux_atLevel_iff hn y).1 hyn
  exact ⟨zx * zy, by rw [map_mul, hzx, hzy]⟩

private def puiseuxSubfield (K : Type*) [Field K] : Subfield (HahnSeries Rat K) where
  carrier := {x | puiseuxBounded x}
  zero_mem' := puiseux_bounded_zero
  one_mem' := puiseux_bounded_one
  add_mem' := fun hx hy ↦ puiseux_bounded_add hx hy
  mul_mem' := fun hx hy ↦ puiseux_bounded_mul hx hy
  neg_mem' := fun hx ↦ puiseux_bounded_neg hx
  inv_mem' := fun _ hx ↦ puiseux_bounded_inv hx

private theorem puiseux_bounded_single {K : Type*} [Field K]
    (r : Rat) (a : K) : puiseuxBounded (HahnSeries.single r a) := by
  refine ⟨r.den, r.den_pos, ?_⟩
  intro s hs
  have hsr : s = r := by
    by_contra hne
    rw [HahnSeries.coeff_single_of_ne hne] at hs
    exact hs rfl
  subst s
  exact ⟨r.num, (Rat.num_div_den r).symm⟩

private def puiseuxPolynomialBounded {K : Type*} [Field K]
    (f : (HahnSeries Rat K)[X]) : Prop :=
  ∀ i, puiseuxBounded (f.coeff i)

private theorem puiseux_polynomialBounded_of_eq_map {K : Type*} [Field K]
    (q : (↥(puiseuxSubfield K))[X]) (f : (HahnSeries Rat K)[X])
    (h : q.map (puiseuxSubfield K).subtype = f) :
    puiseuxPolynomialBounded f := by
  intro i
  have hi := congrArg (fun p ↦ p.coeff i) h
  simp only [Polynomial.coeff_map] at hi
  rw [← hi]
  exact (q.coeff i).property

private theorem puiseux_bounded_nextCoeff {K : Type*} [Field K]
    (f : (HahnSeries Rat K)[X]) (hf : puiseuxPolynomialBounded f) :
    puiseuxBounded f.nextCoeff := by
  by_cases hn : f.natDegree = 0
  · simp [Polynomial.nextCoeff, hn, puiseux_bounded_zero]
  · simpa [Polynomial.nextCoeff, hn] using hf (f.natDegree - 1)

private theorem puiseux_bounded_center {K : Type*} [Field K]
    (f : (HahnSeries Rat K)[X]) (hf : puiseuxPolynomialBounded f) :
    puiseuxBounded (puiseux.center f) := by
  rw [puiseux.center, div_eq_mul_inv]
  exact puiseux_bounded_mul
    (puiseux_bounded_neg (puiseux_bounded_nextCoeff f hf))
    (puiseux_bounded_inv (natCast_mem (puiseuxSubfield K) f.natDegree))

private theorem puiseux_depressed_bounded {K : Type*} [Field K]
    (f : (HahnSeries Rat K)[X]) (hf : puiseuxPolynomialBounded f) :
    puiseuxPolynomialBounded (puiseux.depressed f) := by
  let c : ↥(puiseuxSubfield K) := ⟨puiseux.center f, puiseux_bounded_center f hf⟩
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts (f := (puiseuxSubfield K).subtype) f).mp <|
    (Polynomial.lifts_iff_coeff_lifts f).mpr fun i ↦ ⟨⟨f.coeff i, hf i⟩, rfl⟩
  apply puiseux_polynomialBounded_of_eq_map (q.comp (X + C c))
  simp [c, puiseux.depressed, Polynomial.map_comp, hq]

private theorem puiseux_newtonPolynomial_bounded {K : Type*} [Field K]
    (f : (HahnSeries Rat K)[X]) (hf : f.Monic)
    (hpow : f ≠ X ^ f.natDegree) (hbounded : puiseuxPolynomialBounded f) :
    ∀ i, puiseuxBounded
      (((puiseux.newtonPolynomial f hf hpow).coeff i :
        puiseuxValuationRing K) : HahnSeries Rat K) := by
  intro i
  by_cases hi : i ≤ f.natDegree
  · rw [puiseux.coe_coeff_newtonPolynomial f hf hpow i hi]
    exact puiseux_bounded_mul
      (puiseux_bounded_single _ 1) (hbounded i)
  · have hlt : f.natDegree < i := Nat.lt_of_not_ge hi
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt <|
      (puiseux.newtonPolynomial_natDegree f hf hpow).symm ▸ hlt]
    exact puiseux_bounded_zero

private noncomputable def puiseux_powerSeriesLevelHom {K : Type*} [Field K]
    (n : ℕ) (hn : 0 < n) : PowerSeries K →+* HahnSeries Rat K :=
  (puiseux_levelHom n hn).comp (HahnSeries.ofPowerSeries ℤ K)

private theorem puiseux_powerSeriesLevelHom_apply {K : Type*} [Field K]
    {n : ℕ} (hn : 0 < n) (x : PowerSeries K) :
    puiseux_powerSeriesLevelHom n hn x =
      puiseux_levelHom n hn (x : LaurentSeries K) :=
  rfl

private theorem puiseux_powerSeriesLevelHom_injective {K : Type*} [Field K]
    {n : ℕ} (hn : 0 < n) :
    Function.Injective (puiseux_powerSeriesLevelHom (K := K) n hn) :=
  (puiseux_levelHom_injective hn).comp HahnSeries.ofPowerSeries_injective

private theorem puiseux_powerSeriesLevelHom_atLevel {K : Type*} [Field K]
    {n : ℕ} (hn : 0 < n) (x : PowerSeries K) :
    puiseuxAtLevel n (puiseux_powerSeriesLevelHom n hn x) := by
  rw [puiseux_powerSeriesLevelHom_apply]
  exact puiseux_levelHom_atLevel hn (x : LaurentSeries K)

private theorem puiseux_powerSeriesLevelHom_orderTop_nonneg
    {K : Type*} [Field K] {n : ℕ} (hn : 0 < n) (x : PowerSeries K) :
    (0 : WithTop Rat) ≤ (puiseux_powerSeriesLevelHom n hn x).orderTop := by
  rw [HahnSeries.le_orderTop_iff_forall]
  intro r hr
  by_cases hrange : r ∈ Set.range (puiseux_indexEmbedding n hn)
  · obtain ⟨m, rfl⟩ := hrange
    rw [puiseux_powerSeriesLevelHom_apply, puiseux_levelHom_apply,
      HahnSeries.embDomain_coeff, PowerSeries.coeff_coe]
    have hq : (puiseux_indexEmbedding n hn m : Rat) < 0 := by
      exact_mod_cast hr
    rw [puiseux_indexEmbedding_apply] at hq
    have hnq : (0 : Rat) < n := by exact_mod_cast hn
    have hm : m < 0 := by
      rcases div_neg_iff.mp hq with h | h
      · exact (not_lt_of_ge hnq.le h.2).elim
      · exact_mod_cast h.1
    simp [hm]
  · rw [puiseux_powerSeriesLevelHom_apply, puiseux_levelHom_apply,
      HahnSeries.embDomain_of_notMem_range (f := puiseux_indexEmbedding n hn) hrange]

private noncomputable def puiseux_powerSeriesToValuationRing
    {K : Type*} [Field K] (n : ℕ) (hn : 0 < n) :
    PowerSeries K →+* puiseuxValuationRing K :=
  (puiseux_powerSeriesLevelHom n hn).codRestrict
    (puiseux_hahnVal K).valuationSubring fun x ↦
      (puiseux_mem_valuationSubring_iff _).mpr
        (puiseux_powerSeriesLevelHom_orderTop_nonneg hn x)

private theorem puiseux_powerSeriesToValuationRing_injective
    {K : Type*} [Field K] {n : ℕ} (hn : 0 < n) :
    Function.Injective (puiseux_powerSeriesToValuationRing (K := K) n hn) := by
  intro x y hxy
  apply puiseux_powerSeriesLevelHom_injective hn
  exact congrArg Subtype.val hxy

private theorem puiseux_residue_powerSeriesToValuationRing
    {K : Type*} [Field K] {n : ℕ} (hn : 0 < n) (x : PowerSeries K) :
    puiseux_residueHom (puiseux_powerSeriesToValuationRing n hn x) =
      PowerSeries.constantCoeff x := by
  change (puiseux_powerSeriesLevelHom n hn x).coeff 0 =
    PowerSeries.constantCoeff x
  rw [puiseux_powerSeriesLevelHom_apply, puiseux_levelHom_apply]
  rw [← show puiseux_indexEmbedding n hn (0 : ℤ) = 0 by
    simp [puiseux_indexEmbedding_apply]]
  rw [HahnSeries.embDomain_coeff]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact HahnSeries.ofPowerSeries_apply_coeff x 0

private theorem puiseux_exists_powerSeries_preimage {K : Type*} [Field K]
    {n : ℕ} (hn : 0 < n) (x : puiseuxValuationRing K)
    (hx : puiseuxAtLevel n (x : HahnSeries Rat K)) :
    ∃ z : PowerSeries K, puiseux_powerSeriesToValuationRing n hn z = x := by
  let l : LaurentSeries K := puiseux_pullback hn (x : HahnSeries Rat K)
  let z : PowerSeries K := PowerSeries.mk fun k ↦ l.coeff (k : ℤ)
  have hz : (z : LaurentSeries K) = l := by
    ext m
    rw [PowerSeries.coeff_coe]
    by_cases hm : m < 0
    · simp only [hm, reduceIte]
      symm
      by_contra hlm
      have hxcoeff : (x : HahnSeries Rat K).coeff
          (puiseux_indexEmbedding n hn m) ≠ 0 := by
        simpa [l, puiseux_pullback] using hlm
      have hnonneg := puiseux_nonneg_of_coeff_ne_zero x hxcoeff
      have hmrat : (m : Rat) < 0 := by exact_mod_cast hm
      have hnrat : (0 : Rat) < n := by exact_mod_cast hn
      have hneg : puiseux_indexEmbedding n hn m < 0 := by
        rw [puiseux_indexEmbedding_apply]
        exact div_neg_of_neg_of_pos hmrat hnrat
      exact (not_le_of_gt hneg) hnonneg
    · simp only [hm, reduceIte]
      rw [show PowerSeries.coeff m.natAbs z = l.coeff (m.natAbs : ℤ) by
        simp [z]]
      congr 1
      exact (Int.eq_natAbs_of_nonneg (le_of_not_gt hm)).symm
  refine ⟨z, ?_⟩
  apply Subtype.ext
  change puiseux_powerSeriesLevelHom n hn z = (x : HahnSeries Rat K)
  rw [puiseux_powerSeriesLevelHom_apply, hz]
  exact puiseux_levelHom_pullback hn (x : HahnSeries Rat K) hx

private theorem puiseux_common_level_finset {K α : Type*} [Field K]
    (s : Finset α) (x : α → HahnSeries Rat K)
    (hx : ∀ i ∈ s, puiseuxBounded (x i)) :
    ∃ n : ℕ, 0 < n ∧ ∀ i ∈ s, puiseuxAtLevel n (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨1, by norm_num, by simp⟩
  | @insert a s ha ih =>
      obtain ⟨n, hn, hsn⟩ := ih fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)
      obtain ⟨m, hm, ham⟩ := hx a (Finset.mem_insert_self a s)
      refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact puiseux_atLevel_mul_denominator hm hn ham
      · simpa [Nat.mul_comm] using
          puiseux_atLevel_mul_denominator hn hm (hsn i hi)

private theorem puiseux_polynomial_common_level {K : Type*} [Field K]
    (p : (HahnSeries Rat K)[X])
    (hp : ∀ i, puiseuxBounded (p.coeff i)) :
    ∃ n : ℕ, 0 < n ∧ ∀ i, puiseuxAtLevel n (p.coeff i) := by
  obtain ⟨n, hn, hs⟩ :=
    puiseux_common_level_finset p.support (fun i ↦ p.coeff i)
      (fun i _ ↦ hp i)
  refine ⟨n, hn, fun i ↦ ?_⟩
  by_cases hi : i ∈ p.support
  · exact hs i hi
  · rw [Polynomial.notMem_support_iff.mp hi]
    intro r hr
    exact (hr rfl).elim

/-- Let $K$ be a field, let $n > 0$, and let $q$ be a polynomial over $K[[t]]$. Applying the
constant-coefficient map to the coefficients of $q$ gives the residue polynomial of the image
of $q$ under the embedding of $K[[t]]$ into the valuation ring that sends $t$ to $t^{1/n}$. -/
private theorem puiseux_map_constantCoeff_eq_residuePolynomial
    {K : Type*} [Field K] {n : ℕ} (hn : 0 < n) (q : (PowerSeries K)[X]) :
    q.map PowerSeries.constantCoeff =
      puiseux_residuePolynomial (q.map (puiseux_powerSeriesToValuationRing n hn)) := by
  rw [puiseux_residuePolynomial, Polynomial.map_map]
  congr 1
  exact RingHom.ext fun x ↦ (puiseux_residue_powerSeriesToValuationRing hn x).symm

private theorem puiseux_bounded_coeff_map_powerSeries
    {K : Type*} [Field K] {n : ℕ} (hn : 0 < n) (q : (PowerSeries K)[X])
    (i : ℕ) :
    puiseuxBounded
      ((((q.map (puiseux_powerSeriesToValuationRing n hn)).coeff i :
        puiseuxValuationRing K) : HahnSeries Rat K)) := by
  rw [Polynomial.coeff_map]
  exact ⟨n, hn, puiseux_powerSeriesLevelHom_atLevel hn (q.coeff i)⟩

private theorem puiseux_map_powerSeries_quotient_eq_map_constantCoeff
    {K : Type*} [Field K] (q : (PowerSeries K)[X]) :
    let I : Ideal (PowerSeries K) := Ideal.span {PowerSeries.X}
    q.map (Ideal.Quotient.mk I) =
      (q.map PowerSeries.constantCoeff).map
        ((Ideal.Quotient.mk I).comp PowerSeries.C) := by
  let I : Ideal (PowerSeries K) := Ideal.span {PowerSeries.X}
  apply Polynomial.ext
  intro i
  simp only [Polynomial.coeff_map, RingHom.comp_apply]
  apply (Ideal.Quotient.eq (I := I)).mpr
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  simp

private theorem puiseux_lift_factorization_bounded {K : Type*} [Field K]
    (p : (puiseuxValuationRing K)[X]) (hp : p.Monic)
    (hpbounded : ∀ i, puiseuxBounded
      (((p.coeff i : puiseuxValuationRing K) : HahnSeries Rat K)))
    (g h : K[X]) (hg : g.Monic) (hh : h.Monic)
    (hfac : puiseux_residuePolynomial p = g * h) (hcop : IsCoprime g h) :
    ∃ G H : (puiseuxValuationRing K)[X],
      G.Monic ∧ H.Monic ∧ p = G * H ∧
        G.natDegree = g.natDegree ∧ H.natDegree = h.natDegree ∧
        (∀ i, puiseuxBounded
          (((G.coeff i : puiseuxValuationRing K) : HahnSeries Rat K))) ∧
        ∀ i, puiseuxBounded
          (((H.coeff i : puiseuxValuationRing K) : HahnSeries Rat K)) := by
  let σ := ValuationSubring.subtype (puiseuxValuationRing K)
  obtain ⟨n, hn, hlevel⟩ := puiseux_polynomial_common_level (p.map σ) (by
    intro i
    rw [Polynomial.coeff_map]
    change puiseuxBounded
      (((p.coeff i : puiseuxValuationRing K) : HahnSeries Rat K))
    exact hpbounded i)
  have hlevel' (i : ℕ) : puiseuxAtLevel n
      (((p.coeff i : puiseuxValuationRing K) : HahnSeries Rat K)) := by
    have hi := hlevel i
    rw [Polynomial.coeff_map] at hi
    exact hi
  let ψ := puiseux_powerSeriesToValuationRing (K := K) n hn
  obtain ⟨q, hqp⟩ := (Polynomial.mem_lifts (f := ψ) p).mp <|
    (Polynomial.lifts_iff_coeff_lifts p).mpr fun i ↦
      puiseux_exists_powerSeries_preimage hn (p.coeff i) (hlevel' i)
  let I : Ideal (PowerSeries K) := Ideal.span {PowerSeries.X}
  let φ : K →+* PowerSeries K ⧸ I :=
    (Ideal.Quotient.mk I).comp PowerSeries.C
  let gbar : (PowerSeries K ⧸ I)[X] := g.map φ
  let hbar : (PowerSeries K ⧸ I)[X] := h.map φ
  let _ : Nontrivial (PowerSeries K ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr <| by
      simpa [I] using (PowerSeries.span_X_isPrime (R := K)).ne_top
  have hqmonic : q.Monic := Polynomial.monic_of_injective
    (puiseux_powerSeriesToValuationRing_injective hn) (hqp.symm ▸ hp)
  have hgbar : gbar.Monic := hg.map φ
  have hhbar : hbar.Monic := hh.map φ
  have hfacbar : q.map (Ideal.Quotient.mk I) = gbar * hbar := by
    rw [show q.map (Ideal.Quotient.mk I) =
        (q.map PowerSeries.constantCoeff).map φ by
      exact puiseux_map_powerSeries_quotient_eq_map_constantCoeff q]
    rw [puiseux_map_constantCoeff_eq_residuePolynomial hn, hqp, hfac]
    simp [gbar, hbar]
  have hcopbar : IsCoprime gbar hbar := by
    rcases hcop with ⟨a, b, hab⟩
    refine ⟨a.map φ, b.map φ, ?_⟩
    simpa [gbar, hbar] using congrArg (Polynomial.map φ) hab
  obtain ⟨A, B, hA, hB, hqAB, _, _, hAdeg, hBdeg⟩ :=
    Polynomial.exists_monic_coprime_factorization_of_isAdicComplete_natDegree
      I q hqmonic gbar hbar hgbar hhbar hfacbar hcopbar
  let G : (puiseuxValuationRing K)[X] := A.map ψ
  let H : (puiseuxValuationRing K)[X] := B.map ψ
  have hG : G.Monic := hA.map ψ
  have hH : H.Monic := hB.map ψ
  have hpGH : p = G * H := by
    rw [← hqp, hqAB, Polynomial.map_mul]
  refine ⟨G, H, hG, hH, hpGH, ?_, ?_, ?_, ?_⟩
  · exact (hA.natDegree_map ψ).trans <|
      hAdeg.trans (hg.natDegree_map φ)
  · exact (hB.natDegree_map ψ).trans <|
      hBdeg.trans (hh.natDegree_map φ)
  · exact fun i ↦ puiseux_bounded_coeff_map_powerSeries hn A i
  · exact fun i ↦ puiseux_bounded_coeff_map_powerSeries hn B i

private theorem puiseux_exists_bounded_root_monic_of_natDegree_le
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] (n : ℕ) :
    ∀ f : (HahnSeries Rat K)[X], f.Monic → 0 < f.natDegree →
      f.natDegree ≤ n → puiseuxPolynomialBounded f →
      ∃ x, f.IsRoot x ∧ puiseuxBounded x := by
  let _ : CharZero (HahnSeries Rat K) :=
    charZero_of_injective_ringHom
      (show Function.Injective (HahnSeries.C : K →+* HahnSeries Rat K) from
        HahnSeries.C_injective)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro f hf hn hfn hfbounded
      let d := puiseux.depressed f
      have hdmonic : d.Monic := puiseux.depressed_monic f hf
      have hddeg : d.natDegree = f.natDegree := puiseux.depressed_natDegree f
      have hdn : 0 < d.natDegree := hddeg.symm ▸ hn
      have hdnext : d.nextCoeff = 0 := puiseux.depressed_nextCoeff f hf hn
      have hdbounded : puiseuxPolynomialBounded d :=
        puiseux_depressed_bounded f hfbounded
      by_cases hdpow : d = X ^ d.natDegree
      · have hdroot : d.IsRoot 0 := by
          rw [hdpow, Polynomial.IsRoot, Polynomial.eval_pow, Polynomial.eval_X]
          exact zero_pow hdn.ne'
        exact
          ⟨puiseux.center f,
            by simpa using puiseux.root_of_root_depressed f hdroot,
            puiseux_bounded_center f hfbounded⟩
      · let p := puiseux.newtonPolynomial d hdmonic hdpow
        let r := puiseux_residuePolynomial p
        have hpmonic : p.Monic := puiseux.newtonPolynomial_monic d hdmonic hdpow
        have hpbounded : ∀ i, puiseuxBounded
            (((p.coeff i : puiseuxValuationRing K) : HahnSeries Rat K)) :=
          puiseux_newtonPolynomial_bounded d hdmonic hdpow hdbounded
        have hrmonic : r.Monic :=
          puiseux.residuePolynomial_monic d hdmonic hdpow
        have hrdeg : r.natDegree = d.natDegree :=
          puiseux.residuePolynomial_natDegree d hdmonic hdpow
        have hrnext : r.nextCoeff = 0 :=
          puiseux.residuePolynomial_nextCoeff_eq_zero
            d hdmonic hdn hdnext hdpow
        have hrpow : r ≠ X ^ d.natDegree :=
          puiseux.residuePolynomial_ne_X_pow d hdmonic hdpow
        obtain ⟨g, q, hg, hq, hrfac, hcop, hgpos, hglt, _, _⟩ :=
          puiseux.split_residue
            r d.natDegree hrmonic hdn hrdeg hrnext hrpow
        obtain ⟨G, Q, hG, hQ, hpGQ, hGdeg, _, hGbounded, _⟩ :=
          puiseux_lift_factorization_bounded
            p hpmonic hpbounded g q hg hq hrfac hcop
        let σ := ValuationSubring.subtype (puiseuxValuationRing K)
        let GF : (HahnSeries Rat K)[X] := G.map σ
        let QF : (HahnSeries Rat K)[X] := Q.map σ
        have hGFmonic : GF.Monic := hG.map σ
        have hGFdeg : GF.natDegree = g.natDegree := by
          exact hG.natDegree_map σ |>.trans hGdeg
        have hGFpos : 0 < GF.natDegree := hGFdeg.symm ▸ hgpos
        have hGFlt : GF.natDegree < n := by
          rw [hGFdeg]
          exact hglt.trans_le (hddeg.trans_le hfn)
        have hGFbounded : puiseuxPolynomialBounded GF := by
          intro i
          rw [Polynomial.coeff_map]
          exact hGbounded i
        obtain ⟨x, hx, hxbounded⟩ :=
          ih GF.natDegree hGFlt GF hGFmonic hGFpos le_rfl hGFbounded
        have hpmap : p.map σ = GF * QF := by
          rw [hpGQ, Polynomial.map_mul]
        have hpx : (p.map σ).IsRoot x := by
          rw [hpmap]
          exact Polynomial.root_mul_right_of_isRoot QF hx
        have hdx :=
          puiseux.root_of_root_newtonPolynomial d hdmonic hdpow hpx
        refine
          ⟨HahnSeries.single (puiseux.newtonSlope d hdmonic hdpow) 1 * x +
              puiseux.center f,
            puiseux.root_of_root_depressed f hdx, ?_⟩
        exact puiseux_bounded_add
          (puiseux_bounded_mul (puiseux_bounded_single _ 1) hxbounded)
          (puiseux_bounded_center f hfbounded)

private theorem puiseux_exists_bounded_root_monic
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (f : (HahnSeries Rat K)[X]) (hf : f.Monic) (hn : 0 < f.natDegree)
    (hbounded : puiseuxPolynomialBounded f) :
    ∃ x, f.IsRoot x ∧ puiseuxBounded x :=
  puiseux_exists_bounded_root_monic_of_natDegree_le
    f.natDegree f hf hn le_rfl hbounded

private theorem puiseux_subfield_isAlgClosed {K : Type*} [Field K]
    [IsAlgClosed K] [CharZero K] : IsAlgClosed ↥(puiseuxSubfield K) := by
  apply IsAlgClosed.of_exists_root
  intro p hp hirr
  let σ := (puiseuxSubfield K).subtype
  let f : (HahnSeries Rat K)[X] := p.map σ
  have hf : f.Monic := hp.map σ
  have hdeg : f.natDegree = p.natDegree := hp.natDegree_map σ
  have hn : 0 < f.natDegree := hdeg.symm ▸
    natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hirr)
  have hbounded : puiseuxPolynomialBounded f := by
    intro i
    rw [Polynomial.coeff_map]
    exact (p.coeff i).property
  obtain ⟨x, hx, hxbounded⟩ :=
    puiseux_exists_bounded_root_monic f hf hn hbounded
  let y : ↥(puiseuxSubfield K) := ⟨x, hxbounded⟩
  refine ⟨y, ?_⟩
  apply Subtype.ext
  change σ (p.eval y) = 0
  rw [← Polynomial.eval_map_apply]
  exact hx

private noncomputable def puiseux_laurentHom {K : Type*} [Field K] :
    LaurentSeries K →+* HahnSeries Rat K :=
  puiseux_levelHom 1 (by norm_num)

private theorem puiseux_laurentHom_injective {K : Type*} [Field K] :
    Function.Injective (puiseux_laurentHom (K := K)) :=
  puiseux_levelHom_injective (by norm_num)

private theorem puiseux_laurentHom_mem {K : Type*} [Field K] (x : LaurentSeries K) :
    puiseux_laurentHom x ∈ puiseuxSubfield K := by
  exact ⟨1, by norm_num, puiseux_levelHom_atLevel (by norm_num) x⟩

private noncomputable def puiseux_laurentToSubfield {K : Type*} [Field K] :
    LaurentSeries K →+* ↥(puiseuxSubfield K) :=
  (puiseux_laurentHom (K := K)).codRestrict (puiseuxSubfield K) puiseux_laurentHom_mem

/-- Let $K$ be a field, let $n > 0$, and let $x \in K((t))$. Replacing $t$ by $t^n$ in $x$ and
then $t$ by $t^{1/n}$ gives the image of $x$ under the embedding of $K((t))$ into the Hahn series
with rational exponents that sends $t$ to $t$. -/
private theorem puiseux_levelHom_expand {K : Type*} [Field K] {n : ℕ} [NeZero n] (hn : 0 < n)
    (x : LaurentSeries K) :
    puiseux_levelHom n hn (LaurentSeries.expand K n x) = puiseux_laurentHom x := by
  have hscale (m : ℤ) : puiseux_indexEmbedding n hn ((n : ℤ) * m) =
      puiseux_indexEmbedding 1 (by norm_num) m := by
    rw [puiseux_indexEmbedding_apply, puiseux_indexEmbedding_apply]
    push_cast
    field_simp [hn.ne']
  rw [show puiseux_laurentHom x = puiseux_levelHom 1 (by norm_num) x from rfl,
    puiseux_levelHom_apply, puiseux_levelHom_apply]
  ext r
  by_cases hr : r ∈ Set.range (puiseux_indexEmbedding 1 (by norm_num))
  · obtain ⟨m, rfl⟩ := hr
    rw [HahnSeries.embDomain_coeff, ← hscale, HahnSeries.embDomain_coeff,
      LaurentSeries.coeff_expand_mul]
  · rw [HahnSeries.embDomain_of_notMem_range hr]
    by_cases hrn : r ∈ Set.range (puiseux_indexEmbedding n hn)
    · obtain ⟨a, rfl⟩ := hrn
      rw [HahnSeries.embDomain_coeff]
      refine LaurentSeries.coeff_expand_of_not_dvd n x ?_
      rintro ⟨m, rfl⟩
      exact hr ⟨m, (hscale m).symm⟩
    · exact HahnSeries.embDomain_of_notMem_range hrn

/-- Let $K$ be a field, let $n$ be a nonzero natural number, let $0 \le r < n$, and let
$x = \sum_m x_m t^m \in K((t))$. This is the Laurent series $\sum_q x_{nq + r} t^q$. -/
private noncomputable def puiseux_residuePart {K : Type*} [Field K] {n : ℕ} [NeZero n]
    (r : Fin n) (x : LaurentSeries K) : LaurentSeries K :=
  LaurentSeries.decimate K n (HahnSeries.single (-((r : ℕ) : ℤ)) 1 * x)

/-- Let $K$ be a field, let $n$ be a nonzero natural number, and let $x \in K((t))$ have
residue parts $x_r(t) = \sum_q x_{nq + r} t^q$ for $0 \le r < n$. Then
$\sum_{r < n} x_r(t^n) t^r = x$. -/
private theorem puiseux_residue_decomposition {K : Type*} [Field K] {n : ℕ} [NeZero n]
    (x : LaurentSeries K) :
    (∑ r : Fin n, LaurentSeries.expand K n (puiseux_residuePart r x) *
      HahnSeries.single ((r : ℕ) : ℤ) 1) = x := by
  ext m
  have hn : (0 : ℤ) < n := by exact_mod_cast NeZero.pos n
  have hnonneg := Int.emod_nonneg m hn.ne'
  have hlt := Int.emod_lt_of_pos m hn
  have hdiv := Int.emod_add_mul_ediv m n
  rw [HahnSeries.coeff_sum, Finset.sum_eq_single ⟨(m % (n : ℤ)).toNat, by omega⟩]
  · rw [HahnSeries.coeff_mul_single, mul_one, Int.toNat_of_nonneg hnonneg,
      show m - m % (n : ℤ) = (n : ℤ) * (m / (n : ℤ)) by linarith,
      LaurentSeries.coeff_expand_mul, puiseux_residuePart, LaurentSeries.coeff_decimate,
      HahnSeries.coeff_single_mul, one_mul]
    congr 1
    simp only [Int.toNat_of_nonneg hnonneg]
    linarith
  · intro r _ hr
    rw [HahnSeries.coeff_mul_single, mul_one]
    refine LaurentSeries.coeff_expand_of_not_dvd n _ fun hdvd ↦ hr (Fin.ext ?_)
    have hmod := Int.modEq_iff_dvd.mpr hdvd
    rw [Int.ModEq, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast r.isLt)] at hmod
    simp only [← hmod, Int.toNat_natCast]
  · simp

private noncomputable def puiseuxLevelField (K : Type*) [Field K] (n : ℕ) (hn : 0 < n) :
    Subfield (HahnSeries Rat K) :=
  (puiseux_levelHom n hn).fieldRange

private noncomputable def puiseux_baseToLevel {K : Type*} [Field K] (n : ℕ) (hn : 0 < n) :
    LaurentSeries K →+* ↥(puiseuxLevelField K n hn) :=
  (puiseux_laurentHom (K := K)).codRestrict (puiseuxLevelField K n hn) fun x ↦ by
    rw [puiseuxLevelField, RingHom.mem_fieldRange]
    have : NeZero n := ⟨hn.ne'⟩
    exact ⟨LaurentSeries.expand K n x, puiseux_levelHom_expand hn x⟩

@[instance_reducible]
private noncomputable def puiseux_levelAlgebra {K : Type*} [Field K] (n : ℕ) (hn : 0 < n) :
    Algebra (LaurentSeries K) ↥(puiseuxLevelField K n hn) :=
  (puiseux_baseToLevel n hn).toAlgebra

private noncomputable def puiseux_levelGenerator {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    (r : Fin n) : ↥(puiseuxLevelField K n hn) :=
  ⟨puiseux_levelHom n hn (HahnSeries.single ((r : ℕ) : ℤ) 1),
    RingHom.mem_fieldRange_self _ _⟩

private theorem puiseux_level_decomposition {K : Type*} [Field K] {n : ℕ} [NeZero n]
    (hn : 0 < n) (y : ↥(puiseuxLevelField K n hn)) :
    let _ : Algebra (LaurentSeries K) ↥(puiseuxLevelField K n hn) :=
      puiseux_levelAlgebra n hn
    ∃ z : LaurentSeries K, puiseux_levelHom n hn z = (y : HahnSeries Rat K) ∧
      y = ∑ r : Fin n, puiseux_residuePart r z • puiseux_levelGenerator hn r := by
  let _ : Algebra (LaurentSeries K) ↥(puiseuxLevelField K n hn) :=
    puiseux_levelAlgebra n hn
  obtain ⟨z, hz⟩ := (RingHom.mem_fieldRange.mp y.property)
  refine ⟨z, hz, ?_⟩
  apply Subtype.ext
  change (puiseuxLevelField K n hn).subtype y =
    (puiseuxLevelField K n hn).subtype
      (∑ r : Fin n, puiseux_residuePart r z • puiseux_levelGenerator hn r)
  rw [map_sum]
  simp only [Algebra.smul_def, map_mul]
  change (y : HahnSeries Rat K) =
    ∑ r : Fin n,
      ((algebraMap (LaurentSeries K) ↥(puiseuxLevelField K n hn)
        (puiseux_residuePart r z) : ↥(puiseuxLevelField K n hn)) : HahnSeries Rat K) *
      ((puiseux_levelGenerator (K := K) hn r : ↥(puiseuxLevelField K n hn)) :
        HahnSeries Rat K)
  have halg (a : LaurentSeries K) :
      ((algebraMap (LaurentSeries K) ↥(puiseuxLevelField K n hn) a :
        ↥(puiseuxLevelField K n hn)) : HahnSeries Rat K) = puiseux_laurentHom a := rfl
  have hgen (r : Fin n) :
      ((puiseux_levelGenerator (K := K) hn r : ↥(puiseuxLevelField K n hn)) :
        HahnSeries Rat K) =
        puiseux_levelHom n hn (HahnSeries.single ((r : ℕ) : ℤ) 1) := rfl
  simp_rw [halg, hgen]
  rw [← hz]
  calc
    puiseux_levelHom n hn z =
        puiseux_levelHom n hn
          (∑ r : Fin n, LaurentSeries.expand K n (puiseux_residuePart r z) *
            HahnSeries.single ((r : ℕ) : ℤ) 1) :=
      congrArg (puiseux_levelHom n hn) (puiseux_residue_decomposition z).symm
    _ = _ := by simp only [map_sum, map_mul, puiseux_levelHom_expand]

private theorem puiseux_level_module_finite {K : Type*} [Field K] {n : ℕ} (hn : 0 < n) :
    @Module.Finite (LaurentSeries K) ↥(puiseuxLevelField K n hn) inferInstance inferInstance
      (puiseux_levelAlgebra n hn).toModule := by
  let _ : Algebra (LaurentSeries K) ↥(puiseuxLevelField K n hn) :=
    puiseux_levelAlgebra n hn
  rw [Module.finite_def, Submodule.fg_def]
  refine ⟨Set.range (puiseux_levelGenerator (K := K) hn), Set.finite_range _, ?_⟩
  apply top_unique
  intro y _
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨z, _, hy⟩ := puiseux_level_decomposition hn y
  rw [hy]
  apply Submodule.sum_mem
  intro r _
  exact Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self r))

@[instance_reducible]
private noncomputable def puiseux_subfieldAlgebra {K : Type*} [Field K] :
    Algebra (LaurentSeries K) ↥(puiseuxSubfield K) :=
  (puiseux_laurentToSubfield (K := K)).toAlgebra

private noncomputable def puiseux_levelToSubfield {K : Type*} [Field K] {n : ℕ}
    (hn : 0 < n) : ↥(puiseuxLevelField K n hn) →+* ↥(puiseuxSubfield K) :=
  (puiseuxLevelField K n hn).subtype.codRestrict (puiseuxSubfield K) fun y ↦ by
    obtain ⟨z, hz⟩ := RingHom.mem_fieldRange.mp y.property
    change (y : HahnSeries Rat K) ∈ puiseuxSubfield K
    rw [← hz]
    exact ⟨n, hn, puiseux_levelHom_atLevel hn z⟩

private noncomputable def puiseux_levelToSubfieldAlgHom {K : Type*} [Field K] {n : ℕ}
    (hn : 0 < n) :
    let _ : Algebra (LaurentSeries K) ↥(puiseuxLevelField K n hn) :=
      puiseux_levelAlgebra n hn
    let _ : Algebra (LaurentSeries K) ↥(puiseuxSubfield K) := puiseux_subfieldAlgebra
    ↥(puiseuxLevelField K n hn) →ₐ[LaurentSeries K] ↥(puiseuxSubfield K) := by
  let _ : Algebra (LaurentSeries K) ↥(puiseuxLevelField K n hn) :=
    puiseux_levelAlgebra n hn
  let _ : Algebra (LaurentSeries K) ↥(puiseuxSubfield K) := puiseux_subfieldAlgebra
  exact
    { puiseux_levelToSubfield hn with
      commutes' := fun _ ↦ rfl }

private theorem puiseux_subfield_isAlgebraic {K : Type*} [Field K] :
    let _ : Algebra (LaurentSeries K) ↥(puiseuxSubfield K) := puiseux_subfieldAlgebra
    Algebra.IsAlgebraic (LaurentSeries K) ↥(puiseuxSubfield K) := by
  let _ : Algebra (LaurentSeries K) ↥(puiseuxSubfield K) := puiseux_subfieldAlgebra
  constructor
  intro x
  obtain ⟨n, hn, hx⟩ := x.property
  obtain ⟨z, hz⟩ := (puiseux_atLevel_iff hn (x : HahnSeries Rat K)).1 hx
  let y : ↥(puiseuxLevelField K n hn) :=
    ⟨x, by
      rw [puiseuxLevelField, RingHom.mem_fieldRange]
      exact ⟨z, hz⟩⟩
  let _ : Algebra (LaurentSeries K) ↥(puiseuxLevelField K n hn) :=
    puiseux_levelAlgebra n hn
  let _ : Module.Finite (LaurentSeries K) ↥(puiseuxLevelField K n hn) :=
    puiseux_level_module_finite hn
  have hy : IsIntegral (LaurentSeries K) y :=
    (IsAlgebraic.of_finite (LaurentSeries K) y).isIntegral
  have hmap := hy.map (puiseux_levelToSubfieldAlgHom hn)
  have heq : puiseux_levelToSubfieldAlgHom hn y = x := by
    apply Subtype.ext
    rfl
  rw [heq] at hmap
  exact hmap.isAlgebraic

/-- **Puiseux's theorem.** Let $K$ be an algebraically closed field of characteristic zero, let
$K((t))$ be the field of formal Laurent series over $K$, and let $K((t^{\mathbb{Q}}))$ be the field
of Hahn series over $K$ with exponents in $\mathbb{Q}$ (formal sums $\sum_r a_r t^r$ with
$a_r \in K$ whose support $\{r \in \mathbb{Q} : a_r \neq 0\}$ is well-ordered). Then:
(i) $K((t^{\mathbb{Q}}))$ is algebraically closed;
(ii) there are an injective ring homomorphism $\iota : K((t)) \to K((t^{\mathbb{Q}}))$, a subfield
$P$ of $K((t^{\mathbb{Q}}))$ containing $\iota(K((t)))$, and a ring isomorphism $e$ from $P$ onto
the algebraic closure $\overline{K((t))}$ of $K((t))$, such that $P$ consists exactly of the
series $y$ for which there is an integer $n > 0$ with every exponent in the support of $y$ of the
form $m/n$ with $m \in \mathbb{Z}$ (the Puiseux series), and $e(\iota(y))$ is the image of $y$
under the canonical embedding $K((t)) \to \overline{K((t))}$ for every $y \in K((t))$;
(iii) $K((t))$ is isomorphic as a ring to the field of fractions of the power series ring
$K[[t]]$.

Proves `Wanted` entry `puiseux_theorem`.

Proof: Newton polygon plus Hensel lifting, first in the rational Hahn field and
then with the ramification bounded inside a power-series level.

Source: https://en.wikipedia.org/wiki/Puiseux_series
-/
theorem puiseux_theorem {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] :
    IsAlgClosed (HahnSeries Rat K) ∧
      (∃ (ι : LaurentSeries K →+* HahnSeries Rat K)
          (P : Subfield (HahnSeries Rat K))
          (hmem : ∀ y, ι y ∈ P)
          (e : ↥P ≃+* AlgebraicClosure (LaurentSeries K)),
          Function.Injective ι ∧
            (∀ x : ↥P, ∃ n : ℕ, 0 < n ∧
              ∀ r : Rat, HahnSeries.coeff (x : HahnSeries Rat K) r ≠ 0 →
                ∃ m : ℤ, r = (m : Rat) / (n : Rat)) ∧
            (∀ y : HahnSeries Rat K,
              (∃ n : ℕ, 0 < n ∧
                ∀ r : Rat, HahnSeries.coeff y r ≠ 0 →
                  ∃ m : ℤ, r = (m : Rat) / (n : Rat)) → y ∈ P) ∧
            (∀ y, e ⟨ι y, hmem y⟩ =
              algebraMap (LaurentSeries K)
                (AlgebraicClosure (LaurentSeries K)) y)) ∧
      Nonempty (LaurentSeries K ≃+* FractionRing (PowerSeries K)) := by
  refine ⟨HahnSeries.isAlgClosed_rat, ?_, puiseux_fractionRing_equiv⟩
  let ι : LaurentSeries K →+* HahnSeries Rat K := puiseux_laurentHom
  let P : Subfield (HahnSeries Rat K) := puiseuxSubfield K
  have hmem (y : LaurentSeries K) : ι y ∈ P := puiseux_laurentHom_mem y
  let _ : Algebra (LaurentSeries K) ↥P := puiseux_subfieldAlgebra
  let _ : IsAlgClosed ↥P := puiseux_subfield_isAlgClosed
  let _ : Algebra.IsAlgebraic (LaurentSeries K) ↥P :=
    puiseux_subfield_isAlgebraic
  let _ : IsAlgClosure (LaurentSeries K) ↥P :=
    { isAlgClosed := puiseux_subfield_isAlgClosed
      isAlgebraic := puiseux_subfield_isAlgebraic }
  let ea : ↥P ≃ₐ[LaurentSeries K] AlgebraicClosure (LaurentSeries K) :=
    IsAlgClosure.equiv (LaurentSeries K) ↥P
      (AlgebraicClosure (LaurentSeries K))
  let e : ↥P ≃+* AlgebraicClosure (LaurentSeries K) := ea.toRingEquiv
  refine ⟨ι, P, hmem, e, puiseux_laurentHom_injective, ?_, ?_, ?_⟩
  · intro x
    exact x.property
  · intro y hy
    exact hy
  · intro y
    change ea ⟨ι y, hmem y⟩ =
      algebraMap (LaurentSeries K) (AlgebraicClosure (LaurentSeries K)) y
    exact ea.commutes y

end

end MetaMathlibExt
