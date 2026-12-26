/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralizedFibonacciZeta
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Rational values of the generalized Fibonacci zeta function

This module concerns `MetaMathlibExt.lGeneralizedFibonacciZeta_negInt_rational`.
-/

namespace MetaMathlibExt

@[expose] public section

open Filter
open scoped BigOperators Topology

section Helpers

open Polynomial

private theorem normalized_geometric_sum (ℓ : ℕ) {x : ℝ} (hx : x ≠ 0) :
    x ^ ℓ * (∑ i ∈ Finset.range ℓ, (x⁻¹) ^ (i + 1)) =
      ∑ i ∈ Finset.range ℓ, x ^ i := by
  rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun i => x ^ i)]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have he : ℓ - 1 - i + (i + 1) = ℓ := by omega
  rw [inv_pow]
  calc
    x ^ ℓ * (x ^ (i + 1))⁻¹ = (x ^ (ℓ - 1 - i) * x ^ (i + 1)) * (x ^ (i + 1))⁻¹ := by
      rw [← pow_add, he]
    _ = x ^ (ℓ - 1 - i) := mul_inv_cancel_right₀ (pow_ne_zero _ hx) _

private theorem normalized_sum_strictAnti {ℓ : ℕ} (hℓ : 0 < ℓ) {x y : ℝ}
    (hx : 0 < x) (hxy : x < y) :
    (∑ i ∈ Finset.range ℓ, (y⁻¹) ^ (i + 1)) <
      ∑ i ∈ Finset.range ℓ, (x⁻¹) ^ (i + 1) := by
  have hy : 0 < y := hx.trans hxy
  have hinv := inv_strictAnti₀ hx hxy
  exact Finset.sum_lt_sum
    (fun _ _ => (pow_lt_pow_left₀ hinv (inv_nonneg.mpr hy.le) (by omega)).le)
    ⟨0, Finset.mem_range.mpr hℓ, by simpa using hinv⟩

private theorem characteristic_eqn {ℓ : ℕ} {z : ℂ}
    (hz : (lGeneralizedFibonacciCharacteristic ℓ).IsRoot z) :
    z ^ ℓ = ∑ i ∈ Finset.range ℓ, z ^ i := by
  simpa [IsRoot.def, lGeneralizedFibonacciCharacteristic, sub_eq_zero] using hz

private theorem characteristic_ne_one {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {z : ℂ}
    (hz : (lGeneralizedFibonacciCharacteristic ℓ).IsRoot z) : z ≠ 1 := by
  rintro rfl
  have h : (1 : ℂ) = (ℓ : ℂ) := by simpa using characteristic_eqn hz
  have : 1 = ℓ := by exact_mod_cast h
  omega

private theorem characteristic_ne_zero {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {z : ℂ}
    (hz : (lGeneralizedFibonacciCharacteristic ℓ).IsRoot z) : z ≠ 0 := by
  rintro rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
  have h := characteristic_eqn hz
  rw [Finset.sum_range_succ'] at h
  simp at h

private theorem characteristic_mul_two_sub {ℓ : ℕ} {z : ℂ}
    (hz : (lGeneralizedFibonacciCharacteristic ℓ).IsRoot z) :
    z ^ ℓ * (2 - z) = 1 := by
  have h := geom_sum_mul z ℓ
  rw [← characteristic_eqn hz] at h
  linear_combination -h

-- The recurrence and the identity `z ^ ℓ * (2 - z) = 1` bound the modulus from both sides.
private theorem norm_root_lt_one {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {α : ℝ} (hα : 1 < α)
    (hαroot : α ^ ℓ = ∑ i ∈ Finset.range ℓ, α ^ i) {z : ℂ}
    (hz : (lGeneralizedFibonacciCharacteristic ℓ).IsRoot z) (hzα : z ≠ (α : ℂ)) :
    ‖z‖ < 1 := by
  by_contra! hzr
  set r := ‖z‖ with hr
  have hrpos : 0 < r := by linarith
  have hαpos : 0 < α := by linarith
  have hnorm : r ^ ℓ ≤ ∑ i ∈ Finset.range ℓ, r ^ i := by
    rw [hr, ← norm_pow, characteristic_eqn hz]
    simpa only [norm_pow] using norm_sum_le (Finset.range ℓ) (fun i => z ^ i)
  have hαnormalized : ∑ i ∈ Finset.range ℓ, (α⁻¹) ^ (i + 1) = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero ℓ hαpos.ne')
    rw [normalized_geometric_sum _ hαpos.ne', hαroot, mul_one]
  have hrα : r ≤ α := by
    by_contra! h
    have hlt := normalized_sum_strictAnti (by omega : 0 < ℓ) hαpos h
    rw [hαnormalized] at hlt
    rw [← normalized_geometric_sum _ hrpos.ne'] at hnorm
    have := mul_lt_mul_of_pos_left hlt (pow_pos hrpos ℓ)
    rw [mul_one] at this
    exact (not_lt_of_ge hnorm) this
  have hrstrict : 1 < r → r < α → False := by
    intro hr₁ hr₂
    have hlt := normalized_sum_strictAnti (by omega : 0 < ℓ) hrpos hr₂
    rw [hαnormalized] at hlt
    have hsum := mul_lt_mul_of_pos_left hlt (pow_pos hrpos ℓ)
    rw [mul_one, normalized_geometric_sum _ hrpos.ne'] at hsum
    have hg := geom_sum_mul r ℓ
    have hgt := mul_lt_mul_of_pos_right hsum (sub_pos.mpr hr₁)
    rw [hg] at hgt
    have htriangle := norm_le_norm_sub_add (2 : ℂ) z
    norm_num at htriangle
    have heq := congrArg norm (characteristic_mul_two_sub hz)
    rw [norm_mul, norm_pow, norm_one, ← hr] at heq
    have hle := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr htriangle) (pow_pos hrpos ℓ).le
    rw [heq] at hle
    nlinarith only [hgt, hle]
  have hendpoint : r = 1 ∨ r = α := by
    rcases hzr.eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr (hrα.eq_or_lt.resolve_right (hrstrict h))
  have hαeq : α ^ ℓ * (2 - α) = 1 := by
    have h := geom_sum_mul α ℓ
    rw [← hαroot] at h
    linear_combination -h
  have hreq : r ^ ℓ * (2 - r) = 1 := by
    rcases hendpoint with h | h
    · norm_num [h]
    · simpa only [h] using hαeq
  have hnormEq : ‖(2 : ℂ) - z‖ = 2 - r := by
    apply mul_left_cancel₀ (pow_ne_zero ℓ hrpos.ne')
    have heq := congrArg norm (characteristic_mul_two_sub hz)
    simpa only [norm_mul, norm_pow, norm_one, ← hr, hreq] using heq
  have hre : z.re = r := by
    have h₁ := Complex.sq_norm z
    have h₂ := Complex.sq_norm ((2 : ℂ) - z)
    rw [← hr, Complex.normSq_apply] at h₁
    rw [hnormEq, Complex.normSq_apply] at h₂
    norm_num [Complex.sub_re, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat] at h₂
    nlinarith only [h₁, h₂]
  have him : z.im = 0 := by
    have h := Complex.sq_norm z
    rw [← hr, Complex.normSq_apply, hre] at h
    nlinarith only [h]
  have hzreal : z = (r : ℂ) := Complex.ext (by simpa using hre) (by simpa using him)
  rcases hendpoint with h | h
  · exact characteristic_ne_one hℓ hz (by simpa [h] using hzreal)
  · exact hzα (h ▸ hzreal)

private noncomputable def characteristicInt (ℓ : ℕ) : ℤ[X] :=
  X ^ ℓ - ∑ i ∈ Finset.range ℓ, X ^ i

private theorem characteristicInt_map (ℓ : ℕ) :
    (characteristicInt ℓ).map (algebraMap ℤ ℂ) = lGeneralizedFibonacciCharacteristic ℓ := by
  simp [characteristicInt, lGeneralizedFibonacciCharacteristic, Polynomial.map_sum]

private theorem characteristicInt_degreeSum (ℓ : ℕ) :
    (∑ i ∈ Finset.range ℓ, (X : ℤ[X]) ^ i).degree < ℓ := by
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_natCast ℓ)).mpr ?_)
  intro i hi
  rw [degree_X_pow]
  exact_mod_cast Finset.mem_range.mp hi

private theorem characteristicInt_monic (ℓ : ℕ) : (characteristicInt ℓ).Monic :=
  monic_X_pow_sub (characteristicInt_degreeSum ℓ)

private theorem characteristicInt_natDegree (ℓ : ℕ) : (characteristicInt ℓ).natDegree = ℓ := by
  apply natDegree_eq_of_degree_eq_some
  have h : (∑ i ∈ Finset.range ℓ, (X : ℤ[X]) ^ i).degree < ((X : ℤ[X]) ^ ℓ).degree := by
    simpa only [degree_X_pow] using characteristicInt_degreeSum ℓ
  rw [characteristicInt, degree_sub_eq_left_of_degree_lt h, degree_X_pow]

private theorem ofReal_isRoot {ℓ : ℕ} {α : ℝ}
    (hαroot : α ^ ℓ = ∑ i ∈ Finset.range ℓ, α ^ i) :
    (lGeneralizedFibonacciCharacteristic ℓ).IsRoot (α : ℂ) := by
  simp only [IsRoot.def, lGeneralizedFibonacciCharacteristic, eval_sub, eval_pow, eval_X,
    eval_finsetSum, sub_eq_zero]
  exact_mod_cast hαroot

private theorem norm_prod_lt_one {s : Multiset ℂ} (hs : s ≠ 0)
    (h : ∀ z ∈ s, ‖z‖ < 1) : ‖s.prod‖ < 1 := by
  induction s using Multiset.induction_on with
  | empty => exact (hs rfl).elim
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul]
    have ha := h a (by simp)
    have ht : ‖s.prod‖ ≤ 1 := by
      by_cases hzero : s = 0
      · simp [hzero]
      · exact (ih hzero fun z hz => h z (Multiset.mem_cons_of_mem hz)).le
    exact (mul_le_of_le_one_right (norm_nonneg _) ht).trans_lt ha

-- A monic integer factor with all roots in the open unit disk has zero constant term.
private theorem factor_natDegree_eq_zero {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {α : ℝ} (hα : 1 < α)
    (hαroot : α ^ ℓ = ∑ i ∈ Finset.range ℓ, α ^ i) {p q : ℤ[X]}
    (hp : p.Monic) (hpq : p * q = characteristicInt ℓ)
    (hαp : ¬ (p.map (algebraMap ℤ ℂ)).IsRoot (α : ℂ)) : p.natDegree = 0 := by
  by_contra hdeg
  let P := p.map (algebraMap ℤ ℂ)
  have hPm : P.Monic := hp.map _
  have hPdiv : P * q.map (algebraMap ℤ ℂ) = lGeneralizedFibonacciCharacteristic ℓ := by
    dsimp [P]
    rw [← Polynomial.map_mul, hpq]
    exact characteristicInt_map ℓ
  have hroot (z : ℂ) (hz : P.IsRoot z) :
      (lGeneralizedFibonacciCharacteristic ℓ).IsRoot z := by
    rw [← hPdiv]
    exact root_mul_right_of_isRoot _ hz
  have hPdeg : P.natDegree = p.natDegree := hp.natDegree_map _
  have hsplit := IsAlgClosed.splits P
  have hroots : P.roots ≠ 0 := by
    intro h
    have hcard := splits_iff_card_roots.mp hsplit
    rw [h, Multiset.card_zero, hPdeg] at hcard
    exact hdeg hcard.symm
  have hprod := norm_prod_lt_one hroots fun z hz =>
    norm_root_lt_one hℓ hα hαroot (hroot z ((mem_roots hPm.ne_zero).mp hz))
      (fun he => hαp (he ▸ (mem_roots hPm.ne_zero).mp hz))
  have hconst := congrArg norm (hsplit.coeff_zero_eq_prod_roots_of_monic hPm)
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at hconst
  have hcoefflt : ‖((p.coeff 0 : ℤ) : ℂ)‖ < 1 := by
    rw [← hconst] at hprod
    simpa [P, coeff_map] using hprod
  have hcoeff : p.coeff 0 = 0 := by
    rw [Complex.norm_intCast] at hcoefflt
    have hlt : |p.coeff 0| < (1 : ℤ) := by exact_mod_cast hcoefflt
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hlt
    omega
  apply characteristic_ne_zero hℓ (hroot 0 ?_) rfl
  change (p.map (algebraMap ℤ ℂ)).eval 0 = 0
  rw [← coeff_zero_eq_eval_zero, coeff_map, hcoeff, map_zero]

private theorem dominant_derivative_positive {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {α : ℝ}
    (hα : 1 < α) (hαroot : α ^ ℓ = ∑ i ∈ Finset.range ℓ, α ^ i) :
    ∃ d : ℝ, 0 < d ∧ (lGeneralizedFibonacciCharacteristic ℓ).derivative.eval (α : ℂ) = d := by
  let d := (ℓ : ℝ) * α ^ (ℓ - 1) - ∑ i ∈ Finset.range ℓ, (i : ℝ) * α ^ (i - 1)
  have hαpos : 0 < α := by linarith
  have hshift (i : ℕ) : α * ((i : ℝ) * α ^ (i - 1)) = (i : ℝ) * α ^ i := by
    cases i with
    | zero => simp
    | succ i => simp only [Nat.add_one_sub_one, pow_succ]; ring
  have hlt : ∑ i ∈ Finset.range ℓ, (i : ℝ) * α ^ i <
      ∑ i ∈ Finset.range ℓ, (ℓ : ℝ) * α ^ i := by
    refine Finset.sum_lt_sum (fun i hi => ?_) ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    · exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Finset.mem_range.mp hi).le) (by positivity)
    · simp
      omega
  have hpos : 0 < α * d := by
    dsimp [d]
    rw [mul_sub, Finset.mul_sum, hshift, hαroot, Finset.mul_sum, Finset.sum_congr rfl
      (fun i _ => hshift i)]
    exact sub_pos.mpr hlt
  refine ⟨d, pos_of_mul_pos_right hpos hαpos.le, ?_⟩
  simp [d, lGeneralizedFibonacciCharacteristic, derivative_sub,
    derivative_X_pow, eval_sub, eval_finsetSum, eval_mul, eval_pow, eval_X]

private theorem characteristicInt_irreducible {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {α : ℝ} (hα : 1 < α)
    (hαroot : α ^ ℓ = ∑ i ∈ Finset.range ℓ, α ^ i) :
    Irreducible (characteristicInt ℓ) := by
  refine (characteristicInt_monic ℓ).irreducible_iff_natDegree.mpr ⟨?_, ?_⟩
  · intro he
    have hd := characteristicInt_natDegree ℓ
    rw [he, natDegree_one] at hd
    omega
  · intro p q hp hq hpq
    by_cases hαp : (p.map (algebraMap ℤ ℂ)).IsRoot (α : ℂ)
    · right
      have hn : ¬ (q.map (algebraMap ℤ ℂ)).IsRoot (α : ℂ) := by
        intro hαq
        obtain ⟨d, hd, he⟩ := dominant_derivative_positive hℓ hα hαroot
        have hαdq : ¬ (lGeneralizedFibonacciCharacteristic ℓ).derivative.IsRoot (α : ℂ) := by
          rw [IsRoot.def, he]
          exact Complex.ofReal_ne_zero.mpr hd.ne'
        apply hαdq
        rw [← characteristicInt_map, ← hpq, Polynomial.map_mul, derivative_mul, IsRoot.def,
          eval_add, eval_mul, eval_mul, IsRoot.def.mp hαp, IsRoot.def.mp hαq, zero_mul, mul_zero,
          add_zero]
      exact factor_natDegree_eq_zero hℓ hα hαroot hq (mul_comm q p ▸ hpq) hn
    · exact Or.inl (factor_natDegree_eq_zero hℓ hα hαroot hp hpq hαp)

private theorem characteristic_separable {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {α : ℝ} (hα : 1 < α)
    (hαroot : α ^ ℓ = ∑ i ∈ Finset.range ℓ, α ^ i) :
    (lGeneralizedFibonacciCharacteristic ℓ).Separable := by
  have hQ := (characteristicInt_monic ℓ).irreducible_iff_irreducible_map_fraction_map
    (K := ℚ) |>.mp (characteristicInt_irreducible hℓ hα hαroot)
  rw [← characteristicInt_map]
  have h := hQ.separable.map (f := algebraMap ℚ ℂ)
  simpa only [Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℤ ℚ ℂ] using h

private noncomputable def rootWeight (R : Finset ℂ) (z : ℂ) : ℂ :=
  z ^ (R.card - 1) / ∏ w ∈ R.erase z, (z - w)

private theorem rootWeight_ne_zero {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {R : Finset ℂ} {z : ℂ}
    (hz : (lGeneralizedFibonacciCharacteristic ℓ).IsRoot z) :
    rootWeight R z ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (characteristic_ne_zero hℓ hz))
    (Finset.prod_ne_zero_iff.mpr fun _ hw =>
      sub_ne_zero.mpr (Finset.ne_of_mem_erase hw).symm)

private noncomputable def moment (R : Finset ℂ) (n : ℕ) : ℂ :=
  ∑ z ∈ R, z ^ n / ∏ w ∈ R.erase z, (z - w)

-- Lagrange interpolation gives the initial conditions for the Binet expansion.
private theorem moment_initial {R : Finset ℂ} {n : ℕ} (hn : n < R.card) :
    moment R n = if n = R.card - 1 then 1 else 0 := by
  have h := Lagrange.coeff_eq_sum (s := R) (v := id) (Set.injOn_id _)
    (P := (X : ℂ[X]) ^ n) (by simpa [degree_X_pow] using hn)
  simpa [moment, coeff_X_pow, eq_comm] using h.symm

private theorem moment_recurrence {R : Finset ℂ} {ℓ : ℕ}
    (hR : ∀ z ∈ R, (lGeneralizedFibonacciCharacteristic ℓ).IsRoot z)
    (n : ℕ) : moment R (n + ℓ) = ∑ i ∈ Finset.range ℓ, moment R (n + i) := by
  unfold moment
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  simp only [pow_add, ← Finset.sum_div, ← Finset.mul_sum, characteristic_eqn (hR z hz)]

private theorem recurrence_eq_moment {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {F : ℤ → ℤ}
    (hF : IsLGeneralizedFibonacci ℓ F) {R : Finset ℂ} (hcard : R.card = ℓ)
    (hR : ∀ z ∈ R, (lGeneralizedFibonacciCharacteristic ℓ).IsRoot z)
    (n : ℕ) : (F ((n : ℤ) + 2 - ℓ) : ℂ) = moment R n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < ℓ
    · rw [moment_initial (hcard ▸ hn), hcard]
      split_ifs with he
      · have hindex : (n : ℤ) + 2 - ℓ = 1 := by omega
        rw [hindex, hF.2.1, Int.cast_one]
      · rw [hF.1 _ (by omega) (by omega), Int.cast_zero]
    · have hindex : (n : ℤ) + 2 - ℓ = (n - ℓ : ℕ) + 2 := by omega
      rw [hF.2.2 _ (by omega), Int.cast_sum, ← Nat.sub_add_cancel (by omega : ℓ ≤ n),
        moment_recurrence hR]
      rw [← Finset.sum_range_reflect (fun i => (F _ : ℂ))]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [← ih (n - ℓ + i) (by omega)]
      congr 2
      omega

private theorem recurrence_eq_sum_roots {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {F : ℤ → ℤ}
    (hF : IsLGeneralizedFibonacci ℓ F) {R : Finset ℂ} (hcard : R.card = ℓ)
    (hR : ∀ z ∈ R, (lGeneralizedFibonacciCharacteristic ℓ).IsRoot z)
    (j : ℕ) : (F ((j : ℤ) + 1) : ℂ) = ∑ z ∈ R, rootWeight R z * z ^ j := by
  have h := recurrence_eq_moment hℓ hF hcard hR (j + (ℓ - 1))
  have he : ((j + (ℓ - 1) : ℕ) : ℤ) + 2 - ℓ = (j : ℤ) + 1 := by omega
  rw [he] at h
  rw [h, moment]
  apply Finset.sum_congr rfl
  intro z _
  rw [rootWeight, hcard, pow_add]
  ring

private theorem one_add_mem_slitPlane {u : ℂ} (hu : ‖u‖ < 1) :
    1 + u ∈ Complex.slitPlane := by
  apply Or.inl
  rw [Complex.add_re, Complex.one_re]
  have h := (neg_le_abs u.re).trans (Complex.abs_re_le_norm u)
  linarith

private theorem choose_eq_eval (s : ℂ) (k : ℕ) :
    Ring.choose s k = (descPochhammer ℂ k).eval s / k.factorial := by
  rw [Ring.choose_eq_smul, smul_eq_mul, div_eq_inv_mul,
    ← descPochhammer_map (RingHom.smulOneHom : ℤ →+* ℂ), eval_map]
  congr 1
  exact (Polynomial.eval₂_smulOneHom_eq_smeval ℤ (descPochhammer ℤ k) s).symm

private theorem iteratedDeriv_one_add_cpow (s : ℂ) (k : ℕ) {u : ℂ} (hu : ‖u‖ < 1) :
    iteratedDeriv k (fun x : ℂ => (1 + x) ^ s) u =
      (descPochhammer ℂ k).eval s * (1 + u) ^ (s - k) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, descPochhammer_succ_eval]
    have hu' : ∀ᶠ x : ℂ in 𝓝 u, ‖x‖ < 1 :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds hu
    have heq : iteratedDeriv k (fun x : ℂ => (1 + x) ^ s) =ᶠ[𝓝 u]
        fun x : ℂ => (descPochhammer ℂ k).eval s * (1 + x) ^ (s - k) :=
      hu'.mono fun x hx => ih hx
    rw [heq.deriv_eq]
    have h := (((hasDerivAt_id u).const_add 1).cpow_const
      (c := s - k) (one_add_mem_slitPlane hu)).const_mul ((descPochhammer ℂ k).eval s)
    have he := h.deriv
    simp only [id_eq, mul_one] at he
    rw [he, Nat.cast_succ, ← sub_sub, mul_assoc]

private theorem hasSum_one_add_cpow (s : ℂ) {u : ℂ} (hu : ‖u‖ < 1) :
    HasSum (fun j : ℕ => Ring.choose s j * u ^ j) ((1 + u) ^ s) := by
  have hd : DifferentiableOn ℂ (fun x : ℂ => (1 + x) ^ s) (Metric.ball 0 1) := by
    intro x hx
    apply DifferentiableAt.differentiableWithinAt
    exact ((differentiableAt_id (𝕜 := ℂ) (x := x)).const_add _).cpow_const
      (one_add_mem_slitPlane (by simpa [Metric.mem_ball, dist_zero_right] using hx))
  have h := Complex.hasSum_taylorSeries_on_ball hd
    (z := u) (by simpa [Metric.mem_ball, dist_zero_right] using hu)
  refine h.congr_fun fun j => ?_
  simp only [iteratedDeriv_one_add_cpow s j (by simp : ‖(0 : ℂ)‖ < 1), choose_eq_eval,
    smul_eq_mul, div_eq_inv_mul, sub_zero, add_zero, Complex.one_cpow, mul_one]
  ring

private theorem norm_choose_le_pow {s : ℂ} {B : ℝ} (hB : 1 ≤ B) (hs : ‖s‖ ≤ B) (k : ℕ) :
    ‖Ring.choose s k‖ ≤ B ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hfac : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
    have heq : Ring.choose s (k + 1) = Ring.choose s k * ((s - k) / (k + 1)) := by
      simp only [choose_eq_eval, descPochhammer_succ_eval, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_succ]
      field_simp
    have hdiv : ‖(s - k) / (k + 1)‖ ≤ B := by
      rw [norm_div, ← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
      apply (div_le_iff₀ (by positivity : 0 < (k : ℝ) + 1)).mpr
      calc
        ‖s - k‖ ≤ ‖s‖ + k := by simpa using norm_sub_le s (k : ℂ)
        _ ≤ B + k := by gcongr
        _ ≤ B * (k + 1) := by
          have hk' : (0 : ℝ) ≤ k := by positivity
          nlinarith only [mul_nonneg hk' (sub_nonneg.mpr hB)]
    rw [heq, norm_mul, pow_succ]
    exact mul_le_mul ih hdiv (norm_nonneg _) (by positivity)

private noncomputable def powerRemainder (k : ℕ) (s u : ℂ) : ℂ :=
  (1 + u) ^ s - ∑ i ∈ Finset.range k, Ring.choose s i * u ^ i

private theorem norm_powerRemainder_le {B : ℝ} (hB : 1 ≤ B) {s u : ℂ} (hs : ‖s‖ ≤ B)
    (hu : B * ‖u‖ ≤ 1 / 2) (k : ℕ) : ‖powerRemainder k s u‖ ≤ 2 * (B * ‖u‖) ^ k := by
  have hu' : ‖u‖ < 1 := by
    have h := mul_le_mul_of_nonneg_right hB (norm_nonneg u)
    linarith
  have h := norm_sub_le_of_geometric_bound_of_hasSum
    (r := B * ‖u‖) (C := 1) (by linarith)
    (fun i => by
      rw [one_mul, norm_mul, norm_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right (norm_choose_le_pow hB hs i) (by positivity))
    (hasSum_one_add_cpow s hu') k
  rw [norm_sub_rev, one_mul] at h
  apply h.trans
  apply (div_le_iff₀ (by linarith : 0 < 1 - B * ‖u‖)).mpr
  have hB' : 0 ≤ B := by linarith
  have hpow := pow_nonneg (mul_nonneg hB' (norm_nonneg u)) k
  nlinarith only [mul_nonneg (sub_nonneg.mpr hu) hpow]

private theorem powerRemainder_natCast (m : ℕ) (u : ℂ) :
    powerRemainder (m + 1) (m : ℂ) u = 0 := by
  unfold powerRemainder
  rw [Complex.cpow_natCast, sub_eq_zero, add_comm (1 : ℂ), add_pow]
  simp [Ring.choose_natCast, mul_comm]

private theorem poleSet_countable (ℓ : ℕ) (α : ℝ) :
    (lGeneralizedFibonacciZetaPoleSet ℓ α).Countable := by
  classical
  let R := lGeneralizedFibonacciOtherRoots ℓ α
  let pole : (R → ℕ) × ℤ → ℂ := fun p =>
    lGeneralizedFibonacciZetaPole ℓ α (fun z => if hz : z ∈ R then p.1 ⟨z, hz⟩ else 0) p.2
  refine (Set.countable_range pole).mono ?_
  rintro z ⟨κ, n, rfl⟩
  refine ⟨(fun w => κ w, n), ?_⟩
  unfold pole lGeneralizedFibonacciZetaPole
  congr 2
  · exact_mod_cast Finset.sum_congr rfl fun β hβ => dite_eq_left (show β ∈ R from hβ)
  · congr 1
    apply Finset.sum_congr rfl
    intro β hβ
    simp only [dite_eq_left (show β ∈ R from hβ)]

private noncomputable def geometricBase (α : ℝ) (R : Finset ℂ) (κ : ℂ → ℕ) (s : ℂ) : ℂ :=
  (α : ℂ) ^ (-s) * ∏ β ∈ R, (β / (α : ℂ)) ^ κ β

private theorem geometricBase_eq_exp {α : ℝ} (hα : 1 < α) {R : Finset ℂ}
    (hR : ∀ β ∈ R, β ≠ 0) (κ : ℂ → ℕ) (s : ℂ) :
    geometricBase α R κ s =
      Complex.exp ((-(s + (∑ β ∈ R, κ β : ℕ)) * Complex.log (α : ℂ)) +
        ∑ β ∈ R, (κ β : ℂ) * Complex.log β) := by
  have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hβ (β : ℂ) (hβ : β ∈ R) :
      (β / (α : ℂ)) ^ κ β =
        Complex.exp ((κ β : ℂ) * (Complex.log β - Complex.log (α : ℂ))) := by
    rw [Complex.exp_nat_mul, Complex.exp_sub, Complex.exp_log (hR β hβ), Complex.exp_log hα0]
  rw [geometricBase, Complex.cpow_def_of_ne_zero hα0, Finset.prod_congr rfl hβ,
    ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Nat.cast_sum]
  ring

private theorem geometricBase_eq_one_iff {ℓ : ℕ} {α : ℝ} (hα : 1 < α)
    (hR : ∀ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, β ≠ 0) (κ : ℂ → ℕ) (s : ℂ) :
    geometricBase α (lGeneralizedFibonacciOtherRoots ℓ α) κ s = 1 ↔
      ∃ n : ℤ, s = lGeneralizedFibonacciZetaPole ℓ α κ n := by
  have hlog : Complex.log (α : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_log (by linarith)]
    exact Complex.ofReal_ne_zero.mpr (Real.log_pos hα).ne'
  rw [geometricBase_eq_exp hα hR, ← Complex.exp_zero, Complex.exp_eq_exp_iff_exists_int]
  simp only [zero_add, lGeneralizedFibonacciZetaPole]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    rw [Int.cast_neg, add_comm, ← sub_eq_iff_eq_add, eq_div_iff hlog]
    linear_combination -hn
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    have he := (eq_div_iff hlog).mp (sub_eq_iff_eq_add.mpr (by
      simpa only [add_comm] using hn))
    rw [Int.cast_neg]
    linear_combination -he

private theorem re_pole_le {ℓ : ℕ} {α : ℝ} (hα : 1 < α)
    (hR : ∀ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, ‖β‖ < 1)
    (κ : ℂ → ℕ) (n : ℤ) :
    (lGeneralizedFibonacciZetaPole ℓ α κ n).re ≤
      -(∑ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, κ β : ℕ) := by
  have hαpos : 0 < α := by linarith
  have hnum : (∑ β ∈ lGeneralizedFibonacciOtherRoots ℓ α,
      (κ β : ℂ) * Complex.log β).re ≤ 0 := by
    rw [Complex.re_sum]
    apply Finset.sum_nonpos
    intro β hβ
    rw [Complex.mul_re, Complex.natCast_im, zero_mul, sub_zero, Complex.natCast_re, Complex.log_re]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (Real.log_nonpos (norm_nonneg _) (hR β hβ).le)
  have him : (2 * (n : ℂ) * (Real.pi : ℂ) * Complex.I).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im, Complex.im_ofNat]
  simp only [lGeneralizedFibonacciZetaPole, ← Complex.ofReal_log hαpos.le, Complex.add_re,
    Complex.neg_re, Complex.natCast_re, Complex.div_ofReal_re, him, zero_add]
  have hdiv := div_nonpos_of_nonpos_of_nonneg hnum (Real.log_pos hα).le
  linarith

private theorem isPathConnected_ball_sdiff_countable {S : Set ℂ} (hS : S.Countable)
    (c : ℂ) {r : ℝ} (hr : 0 < r) : IsPathConnected (Metric.ball c r \ S) := by
  let e : ℂ ≃ₜ ↑(Metric.ball (0 : ℂ) 1) := Homeomorph.unitBall
  let g : ℂ → ℂ := fun x => c + (r : ℂ) * (e x : ℂ)
  have hg : Continuous g := continuous_const.add (continuous_const.mul
    (continuous_subtype_val.comp e.continuous))
  have hgi : Function.Injective g := by
    intro x y hxy
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    apply e.injective
    exact Subtype.ext (mul_left_cancel₀ hr' (add_left_cancel hxy))
  have hg_range : Set.range g = Metric.ball c r := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      rw [Metric.mem_ball, dist_eq_norm]
      have hx : ‖(e x : ℂ)‖ < 1 := by
        simpa only [Metric.mem_ball, dist_zero_right] using (e x).property
      simpa [g, add_comm c, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
        using mul_lt_mul_of_pos_left hx hr
    · intro hz
      have hz' : (z - c) / (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
        simpa [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_lt_iff₀ hr]
          using hz
      obtain ⟨x, hx⟩ := e.surjective ⟨(z - c) / (r : ℂ), hz'⟩
      refine ⟨x, ?_⟩
      have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      simp [g, hx, mul_div_cancel₀ _ hr']
  have hconn := (hS.preimage hgi).isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num : 1 < Module.rank ℝ ℂ)
  have heq : g '' (g ⁻¹' S)ᶜ = Metric.ball c r \ S := by
    rw [← hg_range]
    ext z
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_preimage, Set.mem_sdiff, Set.mem_range]
    aesop
  rw [← heq]
  exact hconn.image hg

private theorem differentiableAt_neg_cpow {a : ℂ} (ha : a ≠ 0) (s : ℂ) :
    DifferentiableAt ℂ (fun z : ℂ => a ^ (-z)) s :=
  differentiableAt_id.neg.const_cpow (Or.inl ha)

private theorem differentiable_geometricBase {α : ℝ} (hα : 1 < α) (R : Finset ℂ)
    (κ : ℂ → ℕ) : Differentiable ℂ (geometricBase α R κ) := by
  intro s
  exact (differentiableAt_neg_cpow (Complex.ofReal_ne_zero.mpr (by linarith)) s).mul_const _

private noncomputable def truncatedPoles (α : ℝ) (R : Finset ℂ) (M : ℕ) : Set ℂ :=
  ⋃ k ∈ (↑(Finset.range M) : Set ℕ), ⋃ κ ∈ (↑(R.piAntidiag k) : Set (ℂ → ℕ)),
    {s | geometricBase α R κ s = 1}

private theorem mem_truncatedPoles {α : ℝ} {R : Finset ℂ} {M : ℕ} {s : ℂ} :
    s ∈ truncatedPoles α R M ↔
      ∃ k ∈ Finset.range M, ∃ κ ∈ R.piAntidiag k, geometricBase α R κ s = 1 := by
  simp [truncatedPoles, and_left_comm]

private theorem isClosed_truncatedPoles {α : ℝ} (hα : 1 < α) (R : Finset ℂ) (M : ℕ) :
    IsClosed (truncatedPoles α R M) := by
  apply (Finset.finite_toSet (Finset.range M)).isClosed_biUnion
  intro k _
  apply (Finset.finite_toSet (R.piAntidiag k)).isClosed_biUnion
  intro κ _
  exact isClosed_eq (differentiable_geometricBase hα R κ).continuous continuous_const

private theorem mem_poleSet_iff_mem_truncatedPoles {ℓ M : ℕ} {α : ℝ} (hα : 1 < α)
    (hR : ∀ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, ‖β‖ < 1)
    (hR₀ : ∀ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, β ≠ 0)
    {s : ℂ} (hs : -(M : ℝ) < s.re) :
    s ∈ lGeneralizedFibonacciZetaPoleSet ℓ α ↔
      s ∈ truncatedPoles α (lGeneralizedFibonacciOtherRoots ℓ α) M := by
  classical
  let R := lGeneralizedFibonacciOtherRoots ℓ α
  rw [mem_truncatedPoles]
  constructor
  · rintro ⟨κ, n, rfl⟩
    let κ' : ℂ → ℕ := fun β => if β ∈ R then κ β else 0
    have hκ (β : ℂ) (hβ : β ∈ R) : κ' β = κ β := ite_eq_left hβ
    refine ⟨∑ β ∈ R, κ β, Finset.mem_range.mpr ?_, κ', Finset.mem_piAntidiag.mpr ⟨?_, ?_⟩, ?_⟩
    · exact_mod_cast (show ((∑ β ∈ R, κ β : ℕ) : ℝ) < M by
        linarith only [hs, re_pole_le hα hR κ n])
    · exact Finset.sum_congr rfl hκ
    · intro β hβ
      by_contra h
      exact hβ (ite_eq_right h)
    · have he : geometricBase α R κ' (lGeneralizedFibonacciZetaPole ℓ α κ n) =
          geometricBase α R κ (lGeneralizedFibonacciZetaPole ℓ α κ n) := by
        unfold geometricBase
        congr 1
        exact Finset.prod_congr rfl fun β hβ => by rw [hκ β hβ]
      rw [he, geometricBase_eq_one_iff hα hR₀]
      exact ⟨n, rfl⟩
  · rintro ⟨_, _, κ, _, hκ⟩
    exact ⟨κ, (geometricBase_eq_one_iff hα hR₀ κ s).mp hκ⟩

private theorem norm_geometricBase_le {α : ℝ} (hα : 1 < α) {R : Finset ℂ}
    (hR : ∀ β ∈ R, ‖β‖ ≤ 1) {κ : ℂ → ℕ} {k : ℕ} (hκ : ∑ β ∈ R, κ β = k) (s : ℂ) :
    ‖geometricBase α R κ s‖ ≤ α ^ (-s.re) * (α⁻¹) ^ k := by
  have hαpos : 0 < α := by linarith
  rw [geometricBase, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hαpos, Complex.neg_re,
    Complex.norm_prod, ← hκ, ← Finset.prod_pow_eq_pow_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.prod_le_prod₀
  · exact fun _ _ => norm_nonneg _
  · intro β hβ
    rw [norm_pow, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hαpos]
    apply pow_le_pow_left₀ (by positivity)
    rw [div_eq_mul_inv]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hR β hβ) (by positivity)

private theorem recurrence_nonnegative_pos {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {F : ℤ → ℤ}
    (hF : IsLGeneralizedFibonacci ℓ F) (n : ℤ) (hn : 2 - (ℓ : ℤ) ≤ n) :
    0 ≤ F n ∧ (1 ≤ n → 0 < F n) := by
  rcases lt_trichotomy n 1 with h | rfl | h
  · rw [hF.1 _ hn h]
    omega
  · simp [hF.2.1]
  · have hnon (i : ℕ) (hi : i ∈ Finset.range ℓ) : 0 ≤ F (n - 1 - (i : ℤ)) := by
      have hi' := Finset.mem_range.mp hi
      exact (recurrence_nonnegative_pos hℓ hF _ (by omega)).1
    have hp := (recurrence_nonnegative_pos hℓ hF (n - 1) (by omega)).2 (by omega)
    rw [hF.2.2 n h]
    refine ⟨Finset.sum_nonneg hnon, fun _ => ?_⟩
    exact Finset.sum_pos' hnon ⟨0, Finset.mem_range.mpr (by omega), by simpa using hp⟩
termination_by n.toNat
decreasing_by all_goals omega

private noncomputable def relativeError (α d : ℝ) (R : Finset ℂ) (w : ℂ → ℂ) (j : ℕ) : ℂ :=
  ∑ β ∈ R, (w β / (d : ℂ)) * (β / (α : ℂ)) ^ j

private theorem norm_relativeError_le {α : ℝ} (hα : 1 < α) (d : ℝ) {R : Finset ℂ}
    (hR : ∀ β ∈ R, ‖β‖ ≤ 1) (w : ℂ → ℂ) (j : ℕ) :
    ‖relativeError α d R w j‖ ≤
      (∑ β ∈ R, ‖w β / (d : ℂ)‖) * (α⁻¹) ^ j := by
  have hαpos : 0 < α := by linarith
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro β hβ
  simp only [norm_mul, norm_pow]
  gcongr
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hαpos]
  rw [div_eq_mul_inv]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (hR β hβ) (by positivity)

private theorem cpow_scaled {a : ℝ} (ha : 0 < a) {u : ℂ} (hu : u ≠ 0) (s : ℂ) :
    ((a : ℂ) * u) ^ s = (a : ℂ) ^ s * u ^ s := by
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ha' hu), Complex.log_ofReal_mul ha hu,
    add_mul, Complex.exp_add, Complex.cpow_def_of_ne_zero ha',
    Complex.cpow_def_of_ne_zero hu, ← Complex.ofReal_log ha.le]

private theorem tail_cpow_eq {α d : ℝ} (hα : 1 < α) (hd : 0 < d) (R : Finset ℂ)
    (w : ℂ → ℂ) {A : ℂ} (ha : A ≠ 0) {j : ℕ}
    (hA : A = (d : ℂ) * (α : ℂ) ^ j + ∑ β ∈ R, w β * β ^ j) (s : ℂ) :
    A ^ (-s) = (d : ℂ) ^ (-s) * ((α : ℂ) ^ (-s)) ^ j *
      (1 + relativeError α d R w j) ^ (-s) := by
  have hαpos : 0 < α := by linarith
  have he : A = ((d * α ^ j : ℝ) : ℂ) * (1 + relativeError α d R w j) := by
    rw [hA, relativeError]
    push_cast
    rw [mul_add, mul_one, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro β _
    have hα' : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hαpos.ne'
    have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
    rw [div_pow]
    field_simp
  have hu : 1 + relativeError α d R w j ≠ 0 := by
    intro h
    exact ha (by rw [he, h, mul_zero])
  rw [he, cpow_scaled (by positivity) hu, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hd.le (by positivity), Complex.ofReal_pow,
    ← Complex.cpow_nat_mul' (by
      rw [Complex.arg_ofReal_of_nonneg hαpos.le, mul_zero]
      exact neg_lt_zero.mpr Real.pi_pos) (by
      rw [Complex.arg_ofReal_of_nonneg hαpos.le, mul_zero]
      exact Real.pi_pos.le), Complex.cpow_nat_mul]

private theorem differentiableAt_choose_neg (k : ℕ) (s : ℂ) :
    DifferentiableAt ℂ (fun z : ℂ => Ring.choose (-z) k) s := by
  simp only [choose_eq_eval]
  exact (((descPochhammer ℂ k).differentiableAt).comp s differentiableAt_id.neg).div_const _

private theorem differentiableAt_powerRemainder (M : ℕ) {u : ℂ} (hu : ‖u‖ < 1) (s : ℂ) :
    DifferentiableAt ℂ (fun z => powerRemainder M (-z) u) s := by
  apply (differentiableAt_neg_cpow (Complex.slitPlane_ne_zero (one_add_mem_slitPlane hu)) s).sub
  exact DifferentiableAt.fun_sum fun k _ => (differentiableAt_choose_neg k s).mul_const _

private theorem powerRemainder_natCast_succ (m : ℕ) (u : ℂ) :
    powerRemainder (m + 2) (m : ℂ) u = 0 := by
  simp only [powerRemainder, Finset.sum_range_succ (n := m + 1),
    Ring.choose_natCast, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m), Nat.cast_zero, zero_mul,
    add_zero]
  simpa only [powerRemainder, Ring.choose_natCast] using powerRemainder_natCast m u

private noncomputable def residualTerm (α : ℝ) (u : ℕ → ℂ) (M j : ℕ) (s : ℂ) : ℂ :=
  ((α : ℂ) ^ (-s)) ^ j * powerRemainder M (-s) (u j)

-- Truncating after degree `m + 1` makes the residual series converge uniformly on the ball.
private theorem exists_summableResidual {α : ℝ} (hα : 1 < α) {u : ℕ → ℂ} {C : ℝ}
    (hu : ∀ j, ‖u j‖ ≤ C * (α⁻¹) ^ j) (m : ℕ) {U : Set ℂ} (hU : IsOpen U)
    {B : ℝ} (hB : 1 ≤ B) (hUB : ∀ s ∈ U, ‖s‖ ≤ B)
    (hUre : ∀ s ∈ U, -((m : ℝ) + 1) ≤ s.re) :
    ∃ N, (∀ s ∈ U, Summable (fun j => residualTerm α u (m + 2) (j + N) s)) ∧
      DifferentiableOn ℂ (fun s => ∑' j : ℕ, residualTerm α u (m + 2) (j + N) s) U := by
  have hαpos : 0 < α := by linarith
  have hαinv := inv_lt_one_of_one_lt₀ hα
  have hlim : Tendsto (fun j : ℕ => (B * C) * (α⁻¹) ^ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hαpos.le) hαinv).const_mul (B * C)
  have he : ∀ᶠ j : ℕ in atTop, (B * C) * (α⁻¹) ^ j < 1 / 2 :=
    (tendsto_order.mp hlim).2 _ (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  have hB0 : 0 ≤ B := by linarith
  have hsmall (j : ℕ) : B * ‖u (j + N)‖ ≤ 1 / 2 := by
    calc
      _ ≤ (B * C) * (α⁻¹) ^ (j + N) := by rw [mul_assoc]; gcongr; exact hu _
      _ ≤ _ := (hN _ (by omega)).le
  have hsmall' (j : ℕ) : ‖u (j + N)‖ < 1 := by
    have h := mul_le_mul_of_nonneg_right hB (norm_nonneg (u (j + N)))
    linarith [hsmall j]
  have hbound (j : ℕ) (s : ℂ) (hs : s ∈ U) :
      ‖residualTerm α u (m + 2) (j + N) s‖ ≤
        (2 * (B * C) ^ (m + 2)) * (α⁻¹) ^ (j + N) := by
    have hpow : α ^ (-s.re) ≤ α ^ (m + 1) := by
      rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
      exact Real.rpow_le_rpow_of_exponent_le hα.le (by linarith [hUre s hs])
    rw [residualTerm, norm_mul, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hαpos,
      Complex.neg_re]
    calc
      _ ≤ (α ^ (m + 1)) ^ (j + N) * (2 * (B * ‖u (j + N)‖) ^ (m + 2)) := by
        have hs' : ‖-s‖ ≤ B := by simpa only [norm_neg] using hUB s hs
        gcongr
        exact norm_powerRemainder_le hB hs' (hsmall j) _
      _ ≤ (α ^ (m + 1)) ^ (j + N) * (2 * ((B * C) * (α⁻¹) ^ (j + N)) ^ (m + 2)) := by
        rw [mul_assoc B C]
        gcongr
        exact hu _
      _ = _ := by
        have heq : α ^ (m + 1) * (α⁻¹) ^ (m + 2) = α⁻¹ := by
          calc
            α ^ (m + 1) * (α⁻¹) ^ (m + 2) =
                α ^ (m + 1) * ((α ^ (m + 1))⁻¹ * α⁻¹) := by
              rw [show m + 2 = (m + 1) + 1 by omega, pow_succ (α⁻¹), inv_pow]
            _ = _ := by
              rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hαpos.ne'), one_mul]
        rw [mul_pow, pow_right_comm (α⁻¹) (j + N)]
        rw [show ∀ a b c : ℝ, a * (2 * (b * c)) = 2 * b * (a * c) by intros; ring,
          ← mul_pow, heq]
  have hsum : Summable (fun j : ℕ =>
      (2 * (B * C) ^ (m + 2)) * (α⁻¹) ^ (j + N)) := by
    have hgeom := (summable_geometric_of_lt_one (inv_nonneg.mpr hαpos.le) hαinv).mul_left
      ((2 * (B * C) ^ (m + 2)) * (α⁻¹) ^ N)
    refine hgeom.congr fun j => ?_
    rw [pow_add]
    ring
  refine ⟨N, fun s hs => .of_norm_bounded hsum (fun j => hbound j s hs), ?_⟩
  refine Complex.differentiableOn_tsum_of_summable_norm hsum (fun j s _ => ?_) hU hbound
  exact (((differentiableAt_neg_cpow (Complex.ofReal_ne_zero.mpr hαpos.ne') s).pow _).mul
    (differentiableAt_powerRemainder _ (hsmall' j) s)).differentiableWithinAt

private noncomputable def expansionCoefficient (d : ℝ) (R : Finset ℂ) (w : ℂ → ℂ)
    (k : ℕ) (κ : ℂ → ℕ) (s : ℂ) : ℂ :=
  Ring.choose (-s) k * (Nat.multinomial R κ : ℂ) * ∏ β ∈ R, (w β / (d : ℂ)) ^ κ β

private noncomputable def geometricExpansion (α d : ℝ) (R : Finset ℂ) (w : ℂ → ℂ)
    (M N : ℕ) (s : ℂ) : ℂ :=
  ∑ k ∈ Finset.range M, ∑ κ ∈ R.piAntidiag k,
    expansionCoefficient d R w k κ s * geometricBase α R κ s ^ N /
      (1 - geometricBase α R κ s)

private theorem residual_add_finite_expansion (α d : ℝ) (R : Finset ℂ) (w : ℂ → ℂ)
    (M j : ℕ) (s : ℂ) :
    ((α : ℂ) ^ (-s)) ^ j * (1 + relativeError α d R w j) ^ (-s) =
      residualTerm α (relativeError α d R w) M j s +
        ∑ k ∈ Finset.range M, ∑ κ ∈ R.piAntidiag k,
          expansionCoefficient d R w k κ s * geometricBase α R κ s ^ j := by
  classical
  suffices he : ((α : ℂ) ^ (-s)) ^ j *
      (∑ k ∈ Finset.range M, Ring.choose (-s) k * relativeError α d R w j ^ k) =
        ∑ k ∈ Finset.range M, ∑ κ ∈ R.piAntidiag k,
          expansionCoefficient d R w k κ s * geometricBase α R κ s ^ j by
    rw [residualTerm, powerRemainder, ← he]
    ring
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [relativeError, Finset.sum_pow_eq_sum_piAntidiag, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro κ _
  simp only [expansionCoefficient, geometricBase, mul_pow, ← Finset.prod_pow,
    ← pow_mul, mul_comm j (κ _)]
  simp only [Finset.prod_mul_distrib]
  ring

private theorem hasSum_geometricExpansion {α : ℝ} (hα : 1 < α) (d : ℝ) {R : Finset ℂ}
    (hR : ∀ β ∈ R, ‖β‖ ≤ 1) (w : ℂ → ℂ) (M N : ℕ) (s : ℂ) (hs : 0 < s.re) :
    HasSum (fun j : ℕ => ∑ k ∈ Finset.range M, ∑ κ ∈ R.piAntidiag k,
      expansionCoefficient d R w k κ s * geometricBase α R κ s ^ (j + N))
      (geometricExpansion α d R w M N s) := by
  refine hasSum_sum fun k _ => hasSum_sum fun κ hκ => ?_
  have hle := norm_geometricBase_le hα hR (Finset.mem_piAntidiag.mp hκ).1 s
  have hp : α ^ (-s.re) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hα (by linarith)
  have hα0 : 0 < α := by linarith
  have hi : 0 ≤ α⁻¹ := inv_nonneg.mpr hα0.le
  have hilt : α⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ hα).le
  have hlt : ‖geometricBase α R κ s‖ < 1 :=
    (hle.trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hi hilt))).trans_lt hp
  simpa only [pow_add, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
    (hasSum_geometric_of_norm_lt_one hlt).mul_left
      (expansionCoefficient d R w k κ s * geometricBase α R κ s ^ N)

private theorem differentiableAt_geometricExpansion {α : ℝ} (hα : 1 < α) (d : ℝ)
    (R : Finset ℂ) (w : ℂ → ℂ) (M N : ℕ) (s : ℂ) (hs : s ∉ truncatedPoles α R M) :
    DifferentiableAt ℂ (geometricExpansion α d R w M N) s := by
  apply DifferentiableAt.fun_sum
  intro k hk
  apply DifferentiableAt.fun_sum
  intro κ hκ
  have hbase := differentiable_geometricBase hα R κ s
  have hcoef : DifferentiableAt ℂ (expansionCoefficient d R w k κ) s :=
    ((differentiableAt_choose_neg k s).mul_const _).mul_const _
  apply (hcoef.mul (hbase.pow _)).div ((differentiableAt_const (c := (1 : ℂ))).sub hbase)
  exact sub_ne_zero.mpr fun he => hs (mem_truncatedPoles.mpr ⟨k, hk, κ, hκ, he.symm⟩)

private noncomputable def continuationBall (m : ℕ) : Set ℂ :=
  Metric.ball (1 : ℂ) ((m : ℝ) + 3 / 2)

private theorem continuationBall_re {m : ℕ} {s : ℂ} (hs : s ∈ continuationBall m) :
    -((m : ℝ) + 1) < s.re := by
  have ht : ‖s - 1‖ < (m : ℝ) + 3 / 2 := by
    simpa only [continuationBall, Metric.mem_ball, dist_eq_norm] using hs
  have hb := (neg_le_abs (s - 1).re).trans (Complex.abs_re_le_norm (s - 1))
  rw [Complex.sub_re, Complex.one_re] at hb
  linarith

private theorem neg_natCast_mem_continuationBall (m : ℕ) :
    -(m : ℂ) ∈ continuationBall m := by
  rw [continuationBall, Metric.mem_ball, dist_eq_norm,
    show -(m : ℂ) - 1 = -((m + 1 : ℕ) : ℂ) by push_cast; ring,
    norm_neg, Complex.norm_natCast, Nat.cast_succ]
  linarith

private theorem exists_continuation_formula {ℓ : ℕ} {α d : ℝ} (hα : 1 < α) (hd : 0 < d)
    (w : ℂ → ℂ) (A : ℕ → ℂ) (hA₀ : ∀ j, A j ≠ 0)
    (hA : ∀ j, A j = (d : ℂ) * (α : ℂ) ^ j +
      ∑ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, w β * β ^ j)
    (hR : ∀ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, ‖β‖ < 1)
    (hR₀ : ∀ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, β ≠ 0)
    (m : ℕ) (hm : 0 < m) (f : ℂ → ℂ)
    (hseries : ∀ s : ℂ, 0 < s.re → HasSum (fun j => A j ^ (-s)) (f s))
    (hregular : ∀ s : ℂ, s ∉ lGeneralizedFibonacciZetaPoleSet ℓ α → DifferentiableAt ℂ f s) :
    ∃ (N : ℕ) (g : ℂ → ℂ), ContinuousAt g (-(m : ℂ)) ∧
      g (-(m : ℂ)) = ∑ j ∈ Finset.range N, A j ^ m ∧
      Set.EqOn f (fun s => g s + (d : ℂ) ^ (-s) *
        geometricExpansion α d (lGeneralizedFibonacciOtherRoots ℓ α) w (m + 2) N s)
        (continuationBall m \ lGeneralizedFibonacciZetaPoleSet ℓ α) := by
  let R := lGeneralizedFibonacciOtherRoots ℓ α
  let U := continuationBall m
  let u := relativeError α d R w
  let V := U \ lGeneralizedFibonacciZetaPoleSet ℓ α
  let B : ℝ := (m : ℝ) + 3
  have hU : IsOpen U := Metric.isOpen_ball
  have hB : 1 ≤ B := by dsimp [B]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hUB (s : ℂ) (hs : s ∈ U) : ‖s‖ ≤ B := by
    have hs' : ‖s - 1‖ < (m : ℝ) + 3 / 2 := by
      simpa only [U, continuationBall, Metric.mem_ball, dist_eq_norm] using hs
    have h := norm_le_norm_sub_add s (1 : ℂ)
    rw [norm_one] at h
    dsimp [B]
    linarith
  obtain ⟨N, hNsum, hNdiff⟩ := exists_summableResidual hα
    (norm_relativeError_le hα d (fun β hβ => (hR β hβ).le) w)
    m hU hB hUB (fun _ hs => (continuationBall_re hs).le)
  let g : ℂ → ℂ := fun s => (∑ j ∈ Finset.range N, A j ^ (-s)) +
    (d : ℂ) ^ (-s) * ∑' j : ℕ, residualTerm α u (m + 2) (j + N) s
  let H : ℂ → ℂ := fun s => g s + (d : ℂ) ^ (-s) * geometricExpansion α d R w (m + 2) N s
  have hd₀ : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hg (s : ℂ) (hs : s ∈ U) : DifferentiableAt ℂ g s := by
    apply (DifferentiableAt.fun_sum fun j _ => differentiableAt_neg_cpow (hA₀ j) s).add
    exact (differentiableAt_neg_cpow hd₀ s).mul (hNdiff.differentiableAt (hU.mem_nhds hs))
  have hVeq : V = U \ truncatedPoles α R (m + 2) := by
    ext s
    refine and_congr_right fun hs => not_congr ?_
    apply mem_poleSet_iff_mem_truncatedPoles hα hR hR₀
    have ht := continuationBall_re hs
    push_cast
    linarith
  have hVo : IsOpen V := by rw [hVeq]; exact hU.sdiff (isClosed_truncatedPoles hα _ _)
  have hVconn : IsPreconnected V :=
    (isPathConnected_ball_sdiff_countable (poleSet_countable ℓ α) _
      (by positivity : 0 < (m : ℝ) + 3 / 2)).isConnected.isPreconnected
  have hVpos (s : ℂ) (hs : s ∈ U) (hsre : 0 < s.re) : s ∈ V := by
    refine ⟨hs, ?_⟩
    rintro ⟨κ, n, rfl⟩
    have he := re_pole_le hα hR κ n
    have hn : (0 : ℝ) ≤ ↑(∑ β ∈ R, κ β : ℕ) := by positivity
    linarith
  have hH (s : ℂ) (hs : s ∈ V) : DifferentiableAt ℂ H s := by
    have hst := (show s ∈ U \ truncatedPoles α R (m + 2) from hVeq ▸ hs).2
    exact (hg s hs.1).add ((differentiableAt_neg_cpow hd₀ s).mul
      (differentiableAt_geometricExpansion hα d R w (m + 2) N s hst))
  have hright (s : ℂ) (hs : s ∈ U) (hsre : 0 < s.re) : f s = H s := by
    have hsumGeom := hasSum_geometricExpansion hα d (fun β hβ => (hR β hβ).le)
      w (m + 2) N s hsre
    have hsum := ((hNsum s hs).hasSum.add hsumGeom).mul_left ((d : ℂ) ^ (-s))
    have hsum' := hsum.congr_fun (g := fun j : ℕ => A (j + N) ^ (-s)) (fun j => by
      rw [tail_cpow_eq hα hd R w (hA₀ (j + N)) (hA (j + N)), mul_assoc,
        residual_add_finite_expansion α d R w (m + 2) (j + N) s])
    rw [← (hseries s hsre).tsum_eq, ← (hseries s hsre).summable.sum_add_tsum_nat_add N,
      hsum'.tsum_eq]
    dsimp only [H, g]
    rw [mul_add, add_assoc]
  have hmU : (m : ℂ) ∈ U := by
    change (m : ℂ) ∈ Metric.ball (1 : ℂ) ((m : ℝ) + 3 / 2)
    rw [Metric.mem_ball, dist_eq_norm,
      show (m : ℂ) - 1 = ((m - 1 : ℕ) : ℂ) by
        rw [Nat.cast_sub (Nat.succ_le_of_lt hm), Nat.cast_one],
      Complex.norm_natCast]
    have hsub : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
    linarith
  have hmre : 0 < (m : ℂ).re := by
    rw [Complex.natCast_re]
    exact_mod_cast hm
  have hmV : (m : ℂ) ∈ V := hVpos m hmU hmre
  have he : f =ᶠ[𝓝 (m : ℂ)] H := by
    have h₁ : ∀ᶠ s : ℂ in 𝓝 (m : ℂ), s ∈ U := hU.mem_nhds hmU
    have h₂ : ∀ᶠ s : ℂ in 𝓝 (m : ℂ), 0 < s.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hmre
    exact (h₁.and h₂).mono fun s hs => hright s hs.1 hs.2
  have hfAn : AnalyticOnNhd ℂ f V := DifferentiableOn.analyticOnNhd
    (fun s hs => (hregular s hs.2).differentiableWithinAt) hVo
  have hHAn : AnalyticOnNhd ℂ H V := DifferentiableOn.analyticOnNhd
    (fun s hs => (hH s hs).differentiableWithinAt) hVo
  exact ⟨N, g, (hg _ (neg_natCast_mem_continuationBall m)).continuousAt, by
    simp [g, residualTerm, Complex.cpow_natCast, powerRemainder_natCast_succ],
    hfAn.eqOn_of_preconnected_of_eventuallyEq hHAn hVconn hmV he⟩

private noncomputable def characteristicRat (ℓ : ℕ) : ℚ[X] :=
  (characteristicInt ℓ).map (algebraMap ℤ ℚ)

private theorem characteristicRat_monic (ℓ : ℕ) : (characteristicRat ℓ).Monic :=
  (characteristicInt_monic ℓ).map _

private theorem characteristicRat_map (ℓ : ℕ) :
    (characteristicRat ℓ).map (algebraMap ℚ ℂ) = lGeneralizedFibonacciCharacteristic ℓ := by
  rw [characteristicRat, Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℤ ℚ ℂ,
    characteristicInt_map]

private theorem characteristicRat_irreducible {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {α : ℝ} (hα : 1 < α)
    (hαroot : α ^ ℓ = ∑ i ∈ Finset.range ℓ, α ^ i) : Irreducible (characteristicRat ℓ) :=
  ((characteristicInt_monic ℓ).irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
    (characteristicInt_irreducible hℓ hα hαroot)

private noncomputable def rootField (ℓ : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ((characteristicRat ℓ).rootSet ℂ)

private theorem rootField_splitting (ℓ : ℕ) :
    IsSplittingField ℚ (rootField ℓ) (characteristicRat ℓ) :=
  IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

private theorem mem_rootField_of_root {ℓ : ℕ} {z : ℂ}
    (hz : (lGeneralizedFibonacciCharacteristic ℓ).IsRoot z) : z ∈ rootField ℓ := by
  apply IntermediateField.subset_adjoin
  refine mem_rootSet.mpr ⟨(characteristicRat_monic ℓ).ne_zero, ?_⟩
  simpa only [IsRoot.def, ← eval_map_algebraMap, characteristicRat_map] using hz

private theorem characteristic_monic (ℓ : ℕ) :
    (lGeneralizedFibonacciCharacteristic ℓ).Monic :=
  characteristicInt_map ℓ ▸ (characteristicInt_monic ℓ).map (algebraMap ℤ ℂ)

private theorem root_product {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hsep : (lGeneralizedFibonacciCharacteristic ℓ).Separable) :
    (∏ z ∈ (lGeneralizedFibonacciCharacteristic ℓ).roots.toFinset, z) = (-1 : ℂ) ^ (ℓ + 1) := by
  let P := lGeneralizedFibonacciCharacteristic ℓ
  have hdeg : P.natDegree = ℓ := by
    rw [show P = _ from (characteristicInt_map ℓ).symm,
      (characteristicInt_monic ℓ).natDegree_map, characteristicInt_natDegree]
  have hcoeff : P.coeff 0 = -1 := by
    simp [P, lGeneralizedFibonacciCharacteristic, coeff_X_pow, hℓ, Ne.symm hℓ.ne']
  have hp := (IsAlgClosed.splits P).coeff_zero_eq_prod_roots_of_monic (characteristic_monic ℓ)
  rw [hcoeff, hdeg] at hp
  have hprod :
      (∏ z ∈ P.roots.toFinset, z) = P.roots.prod := by
    rw [Finset.prod_multiset_count]
    refine Finset.prod_congr rfl fun z hz => ?_
    have hz' := Multiset.mem_toFinset.mp hz
    rw [Multiset.count_eq_one_of_mem (nodup_roots hsep) hz', pow_one]
  rw [hprod]
  calc
    P.roots.prod = ((-1 : ℂ) ^ ℓ * (-1) ^ ℓ) * P.roots.prod := by
      rw [← pow_add, ← two_mul, pow_mul]
      simp
    _ = (-1) ^ (ℓ + 1) := by rw [mul_assoc, ← hp, pow_succ]

private theorem rootWeight_eq_derivative {ℓ : ℕ}
    (hsep : (lGeneralizedFibonacciCharacteristic ℓ).Separable)
    {z : ℂ} (hz : z ∈ (lGeneralizedFibonacciCharacteristic ℓ).roots.toFinset) :
    rootWeight (lGeneralizedFibonacciCharacteristic ℓ).roots.toFinset z =
      z ^ ((lGeneralizedFibonacciCharacteristic ℓ).roots.toFinset.card - 1) /
        (lGeneralizedFibonacciCharacteristic ℓ).derivative.eval z := by
  let P := lGeneralizedFibonacciCharacteristic ℓ
  have hP : P = Lagrange.nodal P.roots.toFinset id := by
    calc
      P = (P.roots.map (fun z => X - C z)).prod := by
        conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots,
          (characteristic_monic ℓ).leadingCoeff, C_1, one_mul]
      _ = Lagrange.nodal P.roots.toFinset id := by
        rw [Lagrange.nodal_eq]
        change _ = (P.roots.toFinset.val.map fun z => X - C z).prod
        rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (nodup_roots hsep)]
  have h := Lagrange.eval_nodal_derivative_eval_node_eq (v := id) hz
  rw [← hP, Lagrange.eval_nodal] at h
  change (lGeneralizedFibonacciCharacteristic ℓ).derivative.eval z = _ at h
  rw [rootWeight, h]
  rfl

private theorem rootWeight_mem_rootField {ℓ : ℕ} {z : ℂ}
    (hz : z ∈ (lGeneralizedFibonacciCharacteristic ℓ).roots.toFinset) :
    rootWeight (lGeneralizedFibonacciCharacteristic ℓ).roots.toFinset z ∈ rootField ℓ := by
  let T := (lGeneralizedFibonacciCharacteristic ℓ).roots.toFinset
  have hK (w : ℂ) (hw : w ∈ T) : w ∈ rootField ℓ :=
    mem_rootField_of_root ((mem_roots (characteristic_monic ℓ).ne_zero).mp
      (Multiset.mem_toFinset.mp hw))
  rw [rootWeight]
  apply (rootField ℓ).div_mem (pow_mem (hK z hz) _)
  exact (rootField ℓ).prod_mem fun w hw =>
    (rootField ℓ).sub_mem (hK z hz) (hK w (Finset.mem_of_mem_erase hw))

-- Conjugate a root of least exponent to the dominant root and divide by a power of the
-- product of all roots. Any positive exponent left on a smaller root forces modulus less than one.
private theorem exponents_constant_of_prod_eq_one {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {α : ℝ} (hα : 1 < α)
    (hαroot : α ^ ℓ = ∑ i ∈ Finset.range ℓ, α ^ i) (e : ℂ → ℕ)
    (hprod : ∏ z ∈ (lGeneralizedFibonacciCharacteristic ℓ).roots.toFinset, z ^ e z = 1) :
    ∃ r : ℕ, ∀ z ∈ (lGeneralizedFibonacciCharacteristic ℓ).roots.toFinset, e z = r := by
  classical
  let R := (lGeneralizedFibonacciCharacteristic ℓ).roots.toFinset
  let K := rootField ℓ
  let Q := characteristicRat ℓ
  let : IsSplittingField ℚ K Q := rootField_splitting ℓ
  have hQirr : Irreducible Q := characteristicRat_irreducible hℓ hα hαroot
  let : IsGalois ℚ K := IsGalois.of_separable_splitting_field hQirr.separable
  have hmem (z : ℂ) : z ∈ R ↔ (lGeneralizedFibonacciCharacteristic ℓ).IsRoot z :=
    Multiset.mem_toFinset.trans (mem_roots (characteristic_monic ℓ).ne_zero)
  have ha : (α : ℂ) ∈ R := (hmem _).mpr (ofReal_isRoot hαroot)
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image R e ⟨_, ha⟩
  let v : R → K := fun z => ⟨z, mem_rootField_of_root ((hmem z).mp z.property)⟩
  let a : K := v ⟨(α : ℂ), ha⟩
  let bK : K := v ⟨b, hb⟩
  have hv_inj : Function.Injective v := fun _ _ h => Subtype.ext (congrArg (fun x : K => (x : ℂ)) h)
  have hvroot (z : R) : aeval (v z) Q = 0 := by
    apply K.val.injective
    change K.val (aeval (v z) Q) = K.val 0
    rw [map_zero, ← aeval_algHom_apply K.val]
    change aeval (z : ℂ) (characteristicRat ℓ) = 0
    rw [← eval_map_algebraMap, characteristicRat_map]
    exact (hmem z).mp z.property
  have hminpoly : minpoly ℚ a = Q := by
    have h := minpoly.eq_of_irreducible hQirr (hvroot ⟨_, ha⟩)
    have hlead : Q.leadingCoeff = 1 := (characteristicRat_monic ℓ).leadingCoeff
    simpa only [hlead, inv_one, C_1, mul_one] using h.symm
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root (x := bK) (y := a)
    (Algebra.IsAlgebraic.isAlgebraic a) (by rw [hminpoly]; exact hvroot ⟨b, hb⟩)
  let u : R → ℂ := fun z => (σ (v z) : K)
  have hu_root (z : R) : (lGeneralizedFibonacciCharacteristic ℓ).IsRoot (u z) := by
    have he : aeval (σ (v z)) Q = 0 := by
      rw [aeval_algHom_apply σ, hvroot, map_zero]
    have he' := congrArg K.val he
    rw [← aeval_algHom_apply, map_zero] at he'
    change aeval (u z) (characteristicRat ℓ) = 0 at he'
    simpa only [IsRoot.def, ← eval_map_algebraMap, characteristicRat_map] using he'
  have hu0 (z : R) : 0 < ‖u z‖ := norm_pos_iff.mpr (characteristic_ne_zero hℓ (hu_root z))
  have hu_lt (z : R) (hz : (z : ℂ) ≠ b) : ‖u z‖ < 1 := by
    apply norm_root_lt_one hℓ hα hαroot (hu_root z)
    intro he
    apply hz
    have h' : σ (v z) = a := Subtype.ext he
    exact congrArg Subtype.val (hv_inj (σ.injective (h'.trans hσ.symm)))
  have hP : ∏ z : R, v z = (-1 : K) ^ (ℓ + 1) := by
    apply (algebraMap K ℂ).injective
    rw [map_prod, map_pow, map_neg, map_one, Finset.univ_eq_attach]
    change (∏ z ∈ R.attach, (z : ℂ)) = _
    exact (Finset.prod_attach R id).trans
      (root_product (by omega) (characteristic_separable hℓ hα hαroot))
  have hP' : ∏ z : R, v z ^ e z = 1 := by
    apply (algebraMap K ℂ).injective
    rw [map_prod, map_one, Finset.univ_eq_attach]
    simp only [map_pow]
    change (∏ z ∈ R.attach, (z : ℂ) ^ e z) = 1
    exact (Finset.prod_attach R (fun z => z ^ e z)).trans hprod
  have hup : ∏ z : R, u z = (-1 : ℂ) ^ (ℓ + 1) := by
    simpa only [u, map_prod, map_pow, map_neg, map_one, IntermediateField.coe_val] using
      congrArg (fun x => K.val (σ x)) hP
  have hup' : ∏ z : R, u z ^ e z = 1 := by
    simpa only [u, map_prod, map_pow, map_one, IntermediateField.coe_val] using
      congrArg (fun x => K.val (σ x)) hP'
  have hnorm := congrArg norm hup
  rw [Complex.norm_prod, norm_pow, norm_neg, norm_one, one_pow] at hnorm
  have hpowers := congrArg norm hup'
  rw [Complex.norm_prod, norm_one] at hpowers
  simp only [norm_pow] at hpowers
  have hpowers' : ∏ z : R, ‖u z‖ ^ (e z - e b) = 1 := by
    calc
      _ = (∏ z : R, ‖u z‖ ^ (e z - e b)) * (∏ z : R, ‖u z‖) ^ e b := by
        rw [hnorm, one_pow, mul_one]
      _ = ∏ z : R, ‖u z‖ ^ e z := by
        rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun z _ => by
          rw [← pow_add, Nat.sub_add_cancel (hmin z z.property)]
      _ = _ := hpowers
  refine ⟨e b, fun z hz => le_antisymm ?_ (hmin z hz)⟩
  by_contra! hgt
  have hle (x : R) : ‖u x‖ ^ (e x - e b) ≤ 1 := by
    by_cases hx : (x : ℂ) = b
    · simp [hx]
    · exact pow_le_one₀ (hu0 x).le (hu_lt x hx).le
  have hlt : (∏ x : R, ‖u x‖ ^ (e x - e b)) < ∏ _x : R, (1 : ℝ) := by
    refine Finset.prod_lt_prod₀ (fun x _ => pow_pos (hu0 x) _) (fun x _ => hle x)
      ⟨⟨z, hz⟩, Finset.mem_univ _, ?_⟩
    have hzb : z ≠ b := fun he => by rw [he] at hgt; exact lt_irrefl _ hgt
    exact pow_lt_one₀ (hu0 _).le (hu_lt _ hzb) (Nat.sub_ne_zero_of_lt hgt)
  rw [hpowers', Finset.prod_const_one] at hlt
  exact (lt_irrefl _ hlt)

private noncomputable def expansionIndices (R : Finset ℂ) (M : ℕ) :
    Finset (Σ _ : ℕ, ℂ → ℕ) :=
  (Finset.range M).sigma (fun k => R.piAntidiag k)

private theorem mem_expansionIndices {R : Finset ℂ} {M : ℕ} {i : Σ _ : ℕ, ℂ → ℕ} :
    i ∈ expansionIndices R M ↔ i.1 < M ∧ i.2 ∈ R.piAntidiag i.1 := by
  simp [expansionIndices, Finset.mem_piAntidiag]

private theorem resonance_uniform {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {α : ℝ} (hα : 1 < α)
    (hαroot : α ^ ℓ = ∑ i ∈ Finset.range ℓ, α ^ i) {m k : ℕ} {κ : ℂ → ℕ}
    (hκ : κ ∈ (lGeneralizedFibonacciOtherRoots ℓ α).piAntidiag k)
    (hres : geometricBase α (lGeneralizedFibonacciOtherRoots ℓ α) κ (-(m : ℂ)) = 1) :
    k ≤ m ∧ ∃ q : ℕ, ℓ * q = m ∧ ∀ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, κ β = q := by
  classical
  let R := lGeneralizedFibonacciOtherRoots ℓ α
  let P := lGeneralizedFibonacciCharacteristic ℓ
  let T := P.roots.toFinset
  have hR : T.erase (α : ℂ) = R := rfl
  have hαT : (α : ℂ) ∈ T :=
    Multiset.mem_toFinset.mpr ((mem_roots (characteristic_monic ℓ).ne_zero).mpr
      (ofReal_isRoot hαroot))
  have hκsum : ∑ β ∈ R, κ β = k := (Finset.mem_piAntidiag.mp hκ).1
  have hαp : 0 < α := by linarith
  have hα₀ : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hαp.ne'
  have hnorm (β : ℂ) (hβ : β ∈ R) : ‖β‖ < 1 := by
    have hb := Finset.mem_erase.mp (show β ∈ T.erase (α : ℂ) from hβ)
    exact norm_root_lt_one hℓ hα hαroot
      ((mem_roots (characteristic_monic ℓ).ne_zero).mp (Multiset.mem_toFinset.mp hb.2)) hb.1
  have hkm : k ≤ m := by
    by_contra! hmk
    have hn := norm_geometricBase_le hα (fun β hβ => (hnorm β hβ).le) hκsum (-(m : ℂ))
    rw [hres, norm_one, Complex.neg_re, neg_neg, Complex.natCast_re, Real.rpow_natCast] at hn
    have heq : α ^ m * (α⁻¹) ^ k = (α⁻¹) ^ (k - m) := by
      calc
        _ = α ^ m * ((α⁻¹) ^ m * (α⁻¹) ^ (k - m)) := by
          rw [← pow_add, Nat.add_sub_cancel' hmk.le]
        _ = _ := by
          rw [← mul_assoc, inv_pow (n := m), mul_inv_cancel₀ (pow_ne_zero _ hαp.ne'), one_mul]
    rw [heq] at hn
    exact (not_lt_of_ge hn) (pow_lt_one₀ (inv_nonneg.mpr hαp.le)
      (inv_lt_one_of_one_lt₀ hα) (by omega))
  have hA : (α : ℂ) ^ (m - k) * ∏ β ∈ R, β ^ κ β = 1 := by
    change geometricBase α R κ (-(m : ℂ)) = 1 at hres
    rw [geometricBase, neg_neg, Complex.cpow_natCast] at hres
    simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hκsum] at hres
    have he := (div_eq_iff (pow_ne_zero k hα₀)).mp (by
      simpa only [mul_div_assoc] using hres :
        (α : ℂ) ^ m * (∏ β ∈ R, β ^ κ β) / (α : ℂ) ^ k = 1)
    apply mul_right_cancel₀ (pow_ne_zero k hα₀)
    rw [show (α : ℂ) ^ (m - k) * (∏ β ∈ R, β ^ κ β) * (α : ℂ) ^ k =
      (α : ℂ) ^ (m - k + k) * (∏ β ∈ R, β ^ κ β) by rw [pow_add]; ring,
      Nat.sub_add_cancel hkm, he]
  let e : ℂ → ℕ := fun β => if β = (α : ℂ) then m - k else κ β
  have heR (β : ℂ) (hβ : β ∈ T.erase (α : ℂ)) : e β = κ β :=
    ite_eq_right (Finset.ne_of_mem_erase hβ)
  have hep : ∏ β ∈ T, β ^ e β = 1 := by
    rw [← Finset.mul_prod_erase T (fun β => β ^ e β) hαT]
    have hA' : e (α : ℂ) = m - k := ite_eq_left rfl
    rw [hA', Finset.prod_congr rfl (fun β hβ => by rw [heR β hβ]), hR]
    exact hA
  obtain ⟨q, hq⟩ := exponents_constant_of_prod_eq_one hℓ hα hαroot e hep
  have hTcard : T.card = ℓ := by
    have hnd := nodup_roots (characteristic_separable hℓ hα hαroot)
    rw [show T = P.roots.toFinset from rfl, Multiset.toFinset_card_of_nodup hnd,
      splits_iff_card_roots.mp (IsAlgClosed.splits P),
      show P = _ from (characteristicInt_map ℓ).symm, (characteristicInt_monic ℓ).natDegree_map,
      characteristicInt_natDegree]
  have hsum : ∑ β ∈ T, e β = m := by
    rw [← Finset.add_sum_erase T e hαT]
    have hA' : e (α : ℂ) = m - k := ite_eq_left rfl
    rw [hA', Finset.sum_congr rfl heR, hR, hκsum, Nat.sub_add_cancel hkm]
  rw [Finset.sum_congr rfl hq, Finset.sum_const, hTcard, nsmul_eq_mul] at hsum
  refine ⟨hkm, q, hsum, fun β hβ => ?_⟩
  change β ∈ R at hβ
  rw [← hR] at hβ
  exact (heR β hβ).symm.trans (hq β (Finset.mem_of_mem_erase hβ))

private theorem resonance_unique {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {α : ℝ} (hα : 1 < α)
    (hαroot : α ^ ℓ = ∑ i ∈ Finset.range ℓ, α ^ i) {m : ℕ}
    {i j : Σ _ : ℕ, ℂ → ℕ}
    (hi : i ∈ expansionIndices (lGeneralizedFibonacciOtherRoots ℓ α) (m + 2))
    (hj : j ∈ expansionIndices (lGeneralizedFibonacciOtherRoots ℓ α) (m + 2))
    (hi' : geometricBase α (lGeneralizedFibonacciOtherRoots ℓ α) i.2 (-(m : ℂ)) = 1)
    (hj' : geometricBase α (lGeneralizedFibonacciOtherRoots ℓ α) j.2 (-(m : ℂ)) = 1) :
    i = j := by
  obtain ⟨_, q, hq, hqi⟩ := resonance_uniform hℓ hα hαroot (mem_expansionIndices.mp hi).2 hi'
  obtain ⟨_, r, hr, hrj⟩ := resonance_uniform hℓ hα hαroot (mem_expansionIndices.mp hj).2 hj'
  have hqr : q = r := Nat.eq_of_mul_eq_mul_left (by omega) (hq.trans hr.symm)
  let R := lGeneralizedFibonacciOtherRoots ℓ α
  have hiκ := Finset.mem_piAntidiag.mp (mem_expansionIndices.mp hi).2
  have hjκ := Finset.mem_piAntidiag.mp (mem_expansionIndices.mp hj).2
  have hκ : i.2 = j.2 := by
    funext β
    by_cases hβ : β ∈ R
    · exact (hqi β hβ).trans (hqr.trans (hrj β hβ).symm)
    · have hi0 : i.2 β = 0 := by by_contra h; exact hβ (hiκ.2 _ h)
      have hj0 : j.2 β = 0 := by by_contra h; exact hβ (hjκ.2 _ h)
      exact hi0.trans hj0.symm
  have hk : i.1 = j.1 := by rw [← hiκ.1, ← hjκ.1, hκ]
  exact Sigma.ext hk (heq_of_eq hκ)

private theorem eq_of_eqOn_closure {v : Set ℂ} {s : ℂ} {f g : ℂ → ℂ} (hs : s ∈ closure v)
    (hf : ContinuousAt f s) (hg : ContinuousAt g s) (he : Set.EqOn f g v) : f s = g s := by
  let := mem_closure_iff_nhdsWithin_neBot.mp hs
  exact tendsto_nhds_unique_of_eventuallyEq hf.continuousWithinAt hg.continuousWithinAt
    he.eventuallyEq_nhdsWithin

private theorem continuousAt_sum {ι : Type*} (I : Finset ι) {s : ℂ} {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ I, ContinuousAt (f i) s) :
    ContinuousAt (fun z => ∑ i ∈ I, f i z) s := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuousAt_const (y := (0 : ℂ))
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem finite_sum_regular {ι : Type*} {I : Finset ι} {s₀ : ℂ} {v : Set ℂ}
    (hs₀ : s₀ ∈ closure v) {f g : ℂ → ℂ} (hf : ContinuousAt f s₀) (hg : ContinuousAt g s₀)
    {c b : ι → ℂ → ℂ} (hc : ∀ i ∈ I, ContinuousAt (c i) s₀)
    (hb : ∀ i ∈ I, ContinuousAt (b i) s₀)
    (hv : ∀ s ∈ v, ∀ i ∈ I, b i s ≠ 1)
    (hunique : ∀ i ∈ I, ∀ j ∈ I, b i s₀ = 1 → b j s₀ = 1 → i = j)
    (hnz : ∀ i ∈ I, b i s₀ = 1 → c i s₀ ≠ 0)
    (he : Set.EqOn f (fun s => g s + ∑ i ∈ I, c i s / (1 - b i s)) v) :
    (∀ i ∈ I, b i s₀ ≠ 1) ∧ f s₀ = g s₀ + ∑ i ∈ I, c i s₀ / (1 - b i s₀) := by
  classical
  have hdiv (i : ι) (hi : i ∈ I) (hne : b i s₀ ≠ 1) :
      ContinuousAt (fun s => c i s / (1 - b i s)) s₀ :=
    (hc i hi).div (continuousAt_const.sub (hb i hi)) (sub_ne_zero.mpr (Ne.symm hne))
  have hnone (i : ι) (hi : i ∈ I) (hbi : b i s₀ = 1) : False := by
    let rest : ℂ → ℂ := fun s => ∑ j ∈ I.erase i, c j s / (1 - b j s)
    have hr : ContinuousAt rest s₀ := continuousAt_sum _ fun j hj =>
      hdiv j (Finset.mem_of_mem_erase hj) (fun hb' =>
        (Finset.ne_of_mem_erase hj) (hunique j (Finset.mem_of_mem_erase hj) i hi hb' hbi))
    have hfactor : ContinuousAt (fun s => 1 - b i s) s₀ :=
      continuousAt_const.sub (hb i hi)
    have hlim : (1 - b i s₀) * (f s₀ - g s₀) =
        c i s₀ + (1 - b i s₀) * rest s₀ := by
      apply eq_of_eqOn_closure hs₀ (hfactor.mul (hf.sub hg)) ((hc i hi).add (hfactor.mul hr))
      intro s hs
      have h := he hs
      change f s = g s + ∑ j ∈ I, c j s / (1 - b j s) at h
      rw [← Finset.add_sum_erase I (fun j => c j s / (1 - b j s)) hi] at h
      change f s = g s + (c i s / (1 - b i s) + rest s) at h
      change (1 - b i s) * (f s - g s) = c i s + (1 - b i s) * rest s
      have hn := sub_ne_zero.mpr (Ne.symm (hv s hs i hi))
      rw [h, add_sub_cancel_left, mul_add, mul_comm (1 - b i s) (c i s / (1 - b i s)),
        div_mul_cancel₀ _ hn]
    simp only [hbi, sub_self, zero_mul, add_zero] at hlim
    exact hnz i hi hbi hlim.symm
  exact ⟨hnone, eq_of_eqOn_closure hs₀ hf
    (hg.add (continuousAt_sum _ fun i hi => hdiv i hi (hnone i hi))) he⟩

-- Each automorphism preserves the moments. Interpolate `(1 - z)⁻¹` on the two finite sets of
-- bases to conclude that it also preserves the geometric sum.
private theorem rational_geometric_sum {K : Type*} [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] [IsGalois ℚ K] {ι : Type*} (I : Finset ι) (c b : ι → K)
    (hmoments : ∀ n : ℕ, ∃ q : ℚ, (∑ i ∈ I, c i * b i ^ n) = algebraMap ℚ K q) :
    ∃ q : ℚ, (∑ i ∈ I, c i / (1 - b i)) = algebraMap ℚ K q := by
  classical
  let x := ∑ i ∈ I, c i / (1 - b i)
  have hx : x ∈ IntermediateField.fixedField (⊤ : Subgroup (K ≃ₐ[ℚ] K)) := by
    apply (IntermediateField.mem_fixedField_iff _ _).mpr
    intro σ _
    have hpow (n : ℕ) : ∑ i ∈ I, σ (c i) * σ (b i) ^ n = ∑ i ∈ I, c i * b i ^ n := by
      obtain ⟨q, hq⟩ := hmoments n
      calc
        _ = σ (∑ i ∈ I, c i * b i ^ n) := by simp only [map_sum, map_mul, map_pow]
        _ = _ := by rw [hq, AlgEquiv.commutes]
    have hpoly (p : K[X]) :
        (∑ i ∈ I, σ (c i) * p.eval (σ (b i))) = ∑ i ∈ I, c i * p.eval (b i) := by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp only [eval_add, mul_add, Finset.sum_add_distrib, hp, hq]
      | monomial n a =>
        have h := congrArg (a * ·) (hpow n)
        simpa only [Finset.mul_sum, eval_monomial, mul_left_comm] using h
    let T := I.image b ∪ I.image (fun i => σ (b i))
    let p := Lagrange.interpolate T id (fun z => (1 - z)⁻¹)
    have hp (z : K) (hz : z ∈ T) : p.eval z = (1 - z)⁻¹ :=
      Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) hz
    have hb (i : ι) (hi : i ∈ I) : b i ∈ T := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)
    have hb' (i : ι) (hi : i ∈ I) : σ (b i) ∈ T :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
    calc
      σ x = ∑ i ∈ I, σ (c i) * p.eval (σ (b i)) := by
        dsimp only [x]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i hi => by
          rw [hp _ (hb' i hi), map_div₀, map_sub, map_one, div_eq_mul_inv]
      _ = ∑ i ∈ I, c i * p.eval (b i) := hpoly p
      _ = x := Finset.sum_congr rfl fun i hi => by rw [hp _ (hb i hi), div_eq_mul_inv]
  rw [IsGalois.fixedField_top] at hx
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hx
  exact ⟨q, hq.symm⟩

end Helpers

open Polynomial

/-- **Rational values of the ℓ-generalized Fibonacci zeta function at negative integers.** Let
$\ell \ge 2$, let $F$ be an $\ell$-generalized Fibonacci sequence, let $\alpha > 1$ be a real
number with $\alpha^\ell = \sum_{i=0}^{\ell-1} \alpha^i$, and let $S$ be the set of possible
poles determined by $\ell$ and $\alpha$. Let $m$ be a positive integer and let
$f : \mathbb{C} \to \mathbb{C}$ be a function that satisfies $f(s) = \sum_{n \ge 1} F(n)^{-s}$
whenever $\operatorname{Re} s > 0$ and is complex differentiable at every point outside $S$. If
$f$ is complex differentiable at $-m$, then $f(-m)$ is a rational number.

Source: Nabin Kumar Meher and Dilip Kumar Sahoo, *Analytic Continuation of the
ℓ-Generalized Fibonacci Zeta Function*, INTEGERS 24 (2024), Article A85, Theorem 2. -/
public theorem lGeneralizedFibonacciZeta_negInt_rational
    (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (F : ℤ → ℤ)
    (hF : IsLGeneralizedFibonacci ℓ F) (α : ℝ) (hα : 1 < α)
    (hαroot : α ^ ℓ = ∑ i ∈ Finset.range ℓ, α ^ i)
    (m : ℕ) (hm : 0 < m) (f : ℂ → ℂ)
    (hseries : ∀ s : ℂ, 0 < s.re →
      f s = ∑' j : ℕ, ((F ((j : ℤ) + 1) : ℂ) ^ (-s)))
    (hregular : ∀ s : ℂ, s ∉ lGeneralizedFibonacciZetaPoleSet ℓ α →
      DifferentiableAt ℂ f s)
    (hmregular : DifferentiableAt ℂ f (-(m : ℂ))) :
    ∃ q : ℚ, f (-(m : ℂ)) = (q : ℂ)
    := by
  classical
  let P := lGeneralizedFibonacciCharacteristic ℓ
  let T := P.roots.toFinset
  let R := lGeneralizedFibonacciOtherRoots ℓ α
  let w := rootWeight T
  let A : ℕ → ℂ := fun j => (F ((j : ℤ) + 1) : ℂ)
  let s₀ : ℂ := -(m : ℂ)
  let K := rootField ℓ
  let V := continuationBall m \ lGeneralizedFibonacciZetaPoleSet ℓ α
  have hsep := characteristic_separable hℓ hα hαroot
  have hTroot (β : ℂ) : β ∈ T ↔ P.IsRoot β :=
    Multiset.mem_toFinset.trans (mem_roots (characteristic_monic ℓ).ne_zero)
  have hαT : (α : ℂ) ∈ T := (hTroot _).mpr (ofReal_isRoot hαroot)
  have hR : T.erase (α : ℂ) = R := rfl
  have hRT (β : ℂ) (hβ : β ∈ R) : β ∈ T :=
    Finset.mem_of_mem_erase (show β ∈ T.erase (α : ℂ) from hβ)
  have hTcard : T.card = ℓ := by
    rw [show T = P.roots.toFinset from rfl, Multiset.toFinset_card_of_nodup (nodup_roots hsep),
      splits_iff_card_roots.mp (IsAlgClosed.splits P),
      show P = _ from (characteristicInt_map ℓ).symm, (characteristicInt_monic ℓ).natDegree_map,
      characteristicInt_natDegree]
  obtain ⟨D, hD, hDeq⟩ := dominant_derivative_positive hℓ hα hαroot
  let d : ℝ := α ^ (ℓ - 1) / D
  have hd : 0 < d := by dsimp [d]; positivity
  have hwα : w (α : ℂ) = (d : ℂ) := by
    change rootWeight T (α : ℂ) = (d : ℂ)
    rw [rootWeight_eq_derivative hsep hαT, hDeq]
    change (α : ℂ) ^ (T.card - 1) / (D : ℂ) = (d : ℂ)
    rw [hTcard]
    dsimp [d]
    push_cast
    rfl
  have hRsmall (β : ℂ) (hβ : β ∈ R) : ‖β‖ < 1 :=
    norm_root_lt_one hℓ hα hαroot ((hTroot β).mp (hRT β hβ))
      (Finset.ne_of_mem_erase (show β ∈ T.erase (α : ℂ) from hβ))
  have hR₀ (β : ℂ) (hβ : β ∈ R) : β ≠ 0 :=
    characteristic_ne_zero hℓ ((hTroot β).mp (hRT β hβ))
  have hA₀ (j : ℕ) : A j ≠ 0 := by
    have hp := (recurrence_nonnegative_pos hℓ hF ((j : ℤ) + 1) (by omega)).2 (by omega)
    change (F ((j : ℤ) + 1) : ℂ) ≠ 0
    exact_mod_cast hp.ne'
  have hA (j : ℕ) : A j = (d : ℂ) * (α : ℂ) ^ j + ∑ β ∈ R, w β * β ^ j := by
    change (F ((j : ℤ) + 1) : ℂ) = _
    rw [recurrence_eq_sum_roots hℓ hF hTcard (fun β hβ => (hTroot β).mp hβ),
      ← Finset.add_sum_erase T (fun β => w β * β ^ j) hαT, hwα, hR]
  have hsums (s : ℂ) (hs : 0 < s.re) : HasSum (fun j => A j ^ (-s)) (f s) := by
    rw [hseries s hs]
    exact (lGeneralizedFibonacciZeta_summable ℓ hℓ F hF s hs).of_norm.hasSum
  obtain ⟨N, g, hg, hgval, hfg⟩ :=
    exists_continuation_formula hα hd w A hA₀ hA hRsmall hR₀ m hm f hsums hregular
  let I := expansionIndices R (m + 2)
  let b (i : Σ _ : ℕ, ℂ → ℕ) : ℂ → ℂ := geometricBase α R i.2
  let c (i : Σ _ : ℕ, ℂ → ℕ) (s : ℂ) : ℂ :=
    (d : ℂ) ^ (-s) * expansionCoefficient d R w i.1 i.2 s
  have hc (i : Σ _ : ℕ, ℂ → ℕ) : DifferentiableAt ℂ (c i) s₀ :=
    (differentiableAt_neg_cpow (Complex.ofReal_ne_zero.mpr hd.ne') s₀).mul
      (((differentiableAt_choose_neg i.1 s₀).mul_const _).mul_const _)
  have hb (i : Σ _ : ℕ, ℂ → ℕ) : DifferentiableAt ℂ (b i) s₀ :=
    differentiable_geometricBase hα R i.2 s₀
  have hVclosure : s₀ ∈ closure V :=
    ((poleSet_countable ℓ α).dense_compl ℝ).open_subset_closure_inter
      Metric.isOpen_ball (neg_natCast_mem_continuationBall m)
  have hbase (s : ℂ) (hs : s ∈ V) (i : Σ _ : ℕ, ℂ → ℕ) (hi : i ∈ I) : b i s ≠ 1 := by
    intro he
    exact hs.2 ⟨i.2, (geometricBase_eq_one_iff hα hR₀ i.2 s).mp he⟩
  have hceq : Set.EqOn f (fun s => g s + ∑ i ∈ I, c i s * b i s ^ N / (1 - b i s)) V := by
    intro s hs
    rw [hfg hs]
    simp only [I, expansionIndices, Finset.sum_sigma, c, b, geometricExpansion, Finset.mul_sum,
      mul_div_assoc, mul_assoc, R]
  have hcoeff (i : Σ _ : ℕ, ℂ → ℕ) (hi : i ∈ I) (hbi : b i s₀ = 1) :
      c i s₀ * b i s₀ ^ N ≠ 0 := by
    have hik := (resonance_uniform hℓ hα hαroot (mem_expansionIndices.mp hi).2 hbi).1
    rw [hbi, one_pow, mul_one]
    simp only [c, s₀, expansionCoefficient, neg_neg, Complex.cpow_natCast, Ring.choose_natCast]
    apply mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hd.ne'))
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (Finset.prod_ne_zero_iff.mpr fun β hβ => ?_)
    · exact_mod_cast (Nat.choose_pos hik).ne'
    · exact_mod_cast (Nat.multinomial_pos R i.2).ne'
    · exact pow_ne_zero _ (div_ne_zero
        (rootWeight_ne_zero hℓ ((hTroot β).mp (hRT β hβ))) (Complex.ofReal_ne_zero.mpr hd.ne'))
  obtain ⟨_, hfvalue⟩ := finite_sum_regular hVclosure hmregular.continuousAt hg
    (fun i _ => ((hc i).mul ((hb i).pow N)).continuousAt)
    (fun i _ => (hb i).continuousAt) hbase
    (fun i hi j hj => resonance_unique hℓ hα hαroot hi hj)
    hcoeff hceq
  have hαK : (α : ℂ) ∈ K := mem_rootField_of_root (ofReal_isRoot hαroot)
  have hdK : (d : ℂ) ∈ K := hwα ▸ rootWeight_mem_rootField hαT
  have hβK (β : ℂ) (hβ : β ∈ R) : β ∈ K :=
    mem_rootField_of_root ((hTroot β).mp (hRT β hβ))
  have hbK (i : Σ _ : ℕ, ℂ → ℕ) : b i s₀ ∈ K := by
    simp only [b, geometricBase, s₀, neg_neg, Complex.cpow_natCast]
    exact K.mul_mem (pow_mem hαK m) (K.prod_mem fun β hβ =>
      pow_mem (K.div_mem (hβK β hβ) hαK) (i.2 β))
  have hcK (i : Σ _ : ℕ, ℂ → ℕ) : c i s₀ ∈ K := by
    simp only [c, expansionCoefficient, s₀, neg_neg, Complex.cpow_natCast, Ring.choose_natCast]
    refine K.mul_mem (pow_mem hdK m) (K.mul_mem (K.mul_mem (K.natCast_mem _)
      (K.natCast_mem _)) (K.prod_mem fun β hβ => ?_))
    exact pow_mem (K.div_mem (rootWeight_mem_rootField (hRT β hβ)) hdK) (i.2 β)
  let bK (i : Σ _ : ℕ, ℂ → ℕ) : K := ⟨b i s₀, hbK i⟩
  let cK (i : Σ _ : ℕ, ℂ → ℕ) : K := ⟨c i s₀ * b i s₀ ^ N,
    K.mul_mem (hcK i) (pow_mem (hbK i) N)⟩
  let : IsSplittingField ℚ K (characteristicRat ℓ) := rootField_splitting ℓ
  let : FiniteDimensional ℚ K := IsSplittingField.finiteDimensional K (characteristicRat ℓ)
  let : IsGalois ℚ K :=
    IsGalois.of_separable_splitting_field (characteristicRat_irreducible hℓ hα hαroot).separable
  have hmoments (n : ℕ) : ∃ q : ℚ, (∑ i ∈ I, cK i * bK i ^ n) = algebraMap ℚ K q := by
    refine ⟨(F (((n + N : ℕ) : ℤ) + 1) : ℚ) ^ m, K.val.injective ?_⟩
    have hA' := tail_cpow_eq hα hd R w (hA₀ (n + N)) (hA (n + N)) s₀
    rw [mul_assoc, residual_add_finite_expansion α d R w (m + 2) (n + N) s₀] at hA'
    simp only [residualTerm, s₀, neg_neg, powerRemainder_natCast_succ, mul_zero, zero_add,
      Complex.cpow_natCast] at hA'
    change K.val (∑ i ∈ I, cK i * bK i ^ n) =
      K.val (algebraMap ℚ K ((F (((n + N : ℕ) : ℤ) + 1) : ℚ) ^ m))
    rw [K.val.commutes, map_sum]
    simp only [map_mul, map_pow]
    change (∑ i ∈ I, (c i s₀ * b i s₀ ^ N) * b i s₀ ^ n) =
      (algebraMap ℚ ℂ (F (((n + N : ℕ) : ℤ) + 1) : ℚ)) ^ m
    have hcast : (algebraMap ℚ ℂ (F (((n + N : ℕ) : ℤ) + 1) : ℚ)) ^ m =
        A (n + N) ^ m := by simp [A]
    rw [hcast, hA']
    simp only [I, expansionIndices, Finset.sum_sigma, c, b, s₀, neg_neg, Complex.cpow_natCast,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro κ _
    rw [pow_add]
    ring
  obtain ⟨q, hq⟩ := rational_geometric_sum I cK bK hmoments
  have hq' : (∑ i ∈ I, c i s₀ * b i s₀ ^ N / (1 - b i s₀)) = (q : ℂ) := by
    have h := congrArg K.val hq
    simp only [map_sum, map_div₀, map_sub, map_one, AlgHom.commutes] at h
    exact h
  refine ⟨(∑ j ∈ Finset.range N, (F ((j : ℤ) + 1) : ℚ) ^ m) + q, ?_⟩
  change f s₀ = g s₀ + ∑ i ∈ I, c i s₀ * b i s₀ ^ N / (1 - b i s₀) at hfvalue
  rw [hfvalue, hgval, hq']
  simp [A]

end

end MetaMathlibExt
