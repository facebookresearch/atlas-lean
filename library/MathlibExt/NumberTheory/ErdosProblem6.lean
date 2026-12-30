/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/6.lean` (google-deepmind/formal-conjectures, commit
2ed479d7768af6498677e0a169946ae1529e5a89):
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# Erdős Problem 6
-/
module

public import Mathlib.Data.Finset.Range
public import MathlibExt.NumberTheory.PrimeGap
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Nth
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Int.CardIntervalMod
import MathlibExt.NumberTheory.DirichletPolynomial.DivisorMoments
import MathlibExt.NumberTheory.GPYMaynardSieveReduction
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Fintype.Pi
import MathlibExt.Analysis.PerronKernel
import MathlibExt.NumberTheory.LSeries.RiemannZetaLogDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import MathlibExt.NumberTheory.PrimeNumberTheorem
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.PSeriesComplex
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Liouville
import MathlibExt.NumberTheory.TotientLogLowerBound

@[expose] public section

namespace MathlibExt.NumberTheory.ErdosProblem6Wanted

/-! Source record `FC-ErdosProblem6`, ported from FormalConjectures
`ErdosProblems/6.lean` (`theorem erdos_6`) and checked against
erdosproblems.com/6. -/

def conjecture : Prop :=
  {n | primeGap n < primeGap (n + 1) ∧ primeGap (n + 1) < primeGap (n + 2)}.Infinite

open Filter GPYMaynard

-- The analytic estimate `prime_dispersion` and the finite construction `sieve_packet`
-- are independent. Their error and size bounds have reciprocal weights q and 1/q.
-- `many_forms` pairs them at a common scale; the last step uses only powers of two.
private def cutoff (N : ℕ) := N.sqrt.sqrt.sqrt.sqrt

private def moduli (N : ℕ) := Finset.Icc 1 (cutoff N)

private def block (N : ℕ) := (Finset.Ioc N (2 * N)).filter Nat.Prime

private noncomputable def density (q b : ℕ) : ℝ :=
  if b.Coprime q then (q.totient : ℝ)⁻¹ else 0

private noncomputable def weight (N : ℕ) (c : ℕ → ℕ → ℝ) (n : ℕ) :=
  ∑ q ∈ moduli N, c q (n % q)

private noncomputable def mass (c : ℕ → ℕ → ℝ) (q : ℕ) :=
  ∑ a ∈ Finset.range q, |c q a|

private noncomputable def response (N : ℕ) (c : ℕ → ℕ → ℝ) (h : ℕ) :=
  ∑ q ∈ moduli N, ∑ a ∈ Finset.range q, c q a * density q (a + h)

-- A normalised nonnegative linear combination of periodic functions. The coefficients
-- themselves may have either sign. The last condition concerns only local densities.
private structure Packet (N g : ℕ) (H : Finset ℕ) (C : ℕ) (G : ℝ) (c : ℕ → ℕ → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ weight N c n
  support : ∀ n, weight N c n ≠ 0 → g ∣ n
  mean : (∑ q ∈ moduli N, ∑ a ∈ Finset.range q, c q a / q) = 1
  size : (∑ q ∈ moduli N, mass c q ^ 2 / q) ≤ (Real.log N ^ C) ^ 2
  gain : G * Real.log N ≤ ∑ h ∈ H, response N c h

private def Dispersion (N A : ℕ) : Prop :=
  ∃ e : ℕ → ℝ, (∀ q ∈ moduli N, ∀ b : ℕ,
    |(((block N).filter fun p => p ≡ b [MOD q]).card : ℝ) - (block N).card * density q b| ≤ e q) ∧
    ∑ q ∈ moduli N, (q : ℝ) * e q ^ 2 ≤ ((N : ℝ) / Real.log N ^ A) ^ 2

-- Orthogonality over a common period gives an X + Q⁴ bound. We only need Q¹⁶ ≤ N.
section CharacterSums

open DirichletCharacter
open scoped ComplexConjugate

private abbrev Index := Σ q : ℕ, DirichletCharacter ℂ q

open Classical in
private noncomputable def primitiveSet (q : ℕ) :=
  (Finset.univ.erase (1 : DirichletCharacter ℂ q)).filter (·.IsPrimitive)

private noncomputable def family (Q : ℕ) : Finset Index :=
  (Finset.Icc 1 Q).sigma primitiveSet

private theorem family_card (Q : ℕ) : (family Q).card ≤ Q ^ 2 := by
  rw [family, Finset.card_sigma]
  calc
    _ ≤ ∑ _q ∈ Finset.Icc 1 Q, Q := by
      refine Finset.sum_le_sum fun q hq => ?_
      obtain ⟨hq0, hq1⟩ := Finset.mem_Icc.mp hq
      let : NeZero q := ⟨Nat.ne_of_gt hq0⟩
      refine (Finset.card_le_univ _).trans ?_
      rw [← Nat.card_eq_fintype_card, card_eq_totient_of_hasEnoughRootsOfUnity]
      exact (Nat.totient_le q).trans hq1
    _ = _ := by simp [Nat.card_Icc, sq]

private theorem sum_nonprincipal {q : ℕ} (hq : 0 < q) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (X : ℕ) : ‖∑ n ∈ Finset.range X, χ n‖ ≤ q := by
  let : NeZero q := ⟨hq.ne'⟩
  have hfull : ∑ n ∈ Finset.range q, χ n = 0 := by
    refine Eq.trans ?_ (MulChar.sum_eq_zero_of_ne_one hχ)
    exact Finset.sum_nbij' (fun n : ℕ => (n : ZMod q)) ZMod.val
      (fun _ _ => Finset.mem_univ _) (fun x _ => Finset.mem_range.mpr x.val_lt)
      (fun _ hn => ZMod.val_natCast_of_lt (Finset.mem_range.mp hn))
      (fun _ _ => ZMod.natCast_zmod_val _) (fun _ _ => rfl)
  have hperiod : ∀ k r : ℕ, ∑ n ∈ Finset.range (k * q + r), χ n =
      ∑ n ∈ Finset.range r, χ n := by
    intro k r
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, add_right_comm, add_comm _ q, Finset.sum_range_add, hfull, zero_add]
      simpa only [Nat.cast_add, ZMod.natCast_self, zero_add] using ih
  rw [← Nat.div_add_mod X q, Nat.mul_comm q, hperiod]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ Finset.range (X % q), (1 : ℝ) := Finset.sum_le_sum fun _ _ => χ.norm_le_one _
    _ ≤ q := by simpa using (show (↑(X % q) : ℝ) ≤ q by exact_mod_cast (Nat.mod_lt X hq).le)

private theorem cross_character {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (n : ℕ) :
    (changeLevel (dvd_mul_right q r) χ * (changeLevel (dvd_mul_left r q) ψ)⁻¹) n =
      χ n * conj (ψ n) := by
  let : NeZero (q * r) := ⟨(Nat.mul_pos hq hr).ne'⟩
  rw [MulChar.mul_apply, ← MulChar.star_apply', ← starRingEnd_apply]
  by_cases hc : n.Coprime (q * r)
  · have hc' := Nat.isCoprime_iff_coprime.mpr hc
    have he (d : ℕ) (hd : d ∣ q * r) (ρ : DirichletCharacter ℂ d) :
        (changeLevel hd ρ) n = ρ n := by
      simpa only [Int.cast_natCast] using changeLevel_eq_cast_of_dvd' ρ hd hc'
    rw [he, he]
  · have hnu := (ZMod.isUnit_iff_coprime n (q * r)).not.mpr hc
    rw [MulChar.map_nonunit _ hnu, zero_mul]
    rcases not_and_or.mp (mt Nat.coprime_mul_iff_right.mpr hc) with h | h
    · rw [MulChar.map_nonunit _ ((ZMod.isUnit_iff_coprime n q).not.mpr h), zero_mul]
    · rw [MulChar.map_nonunit _ ((ZMod.isUnit_iff_coprime n r).not.mpr h), map_zero, mul_zero]

private noncomputable def productChar {q r : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) : DirichletCharacter ℂ (q * r) :=
  changeLevel (dvd_mul_right q r) χ * (changeLevel (dvd_mul_left r q) ψ)⁻¹

private theorem productChar_ne_one {q r : ℕ} [NeZero q] [NeZero r]
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hc : χ.IsPrimitive) (hp : ψ.IsPrimitive) (hne : (⟨q, χ⟩ : Index) ≠ ⟨r, ψ⟩) :
    productChar χ ψ ≠ 1 := by
  rw [productChar, Ne, mul_inv_eq_one]
  intro h
  have he := congrArg DirichletCharacter.conductor h
  rw [conductor_changeLevel, conductor_changeLevel, show χ.conductor = q from hc,
    show ψ.conductor = r from hp] at he
  subst r
  have he' := changeLevel_injective (dvd_mul_right q q) h
  exact hne (by cases he'; rfl)

private noncomputable def row (x : Index) (n : ℕ) : ℂ := x.2 n

private theorem cross_bound {Q : ℕ} {x y : Index} (hx : x ∈ family Q) (hy : y ∈ family Q)
    (hne : x ≠ y) (X : ℕ) :
    ‖∑ n ∈ Finset.range X, row x n * conj (row y n)‖ ≤ (Q : ℝ) ^ 2 := by
  classical
  obtain ⟨q, χ⟩ := x
  obtain ⟨r, ψ⟩ := y
  obtain ⟨hqx, hχ⟩ := Finset.mem_sigma.mp hx
  obtain ⟨hry, hψ⟩ := Finset.mem_sigma.mp hy
  obtain ⟨hq, hqQ⟩ := Finset.mem_Icc.mp hqx
  obtain ⟨hr, hrQ⟩ := Finset.mem_Icc.mp hry
  have hc : χ.conductor = q := (Finset.mem_filter.mp hχ).2
  have hp : ψ.conductor = r := (Finset.mem_filter.mp hψ).2
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  let : NeZero r := ⟨Nat.ne_of_gt hr⟩
  have hnon := productChar_ne_one (χ := χ) (ψ := ψ) hc hp hne
  have hb := sum_nonprincipal (Nat.mul_pos hq hr) hnon X
  simp_rw [productChar, cross_character hq hr] at hb
  exact hb.trans (by exact_mod_cast (show q * r ≤ Q ^ 2 by rw [sq]; exact Nat.mul_le_mul hqQ hrQ))

open Classical in
private theorem gram_bound {Q : ℕ} {x y : Index} (hx : x ∈ family Q) (hy : y ∈ family Q)
    (X : ℕ) : ‖∑ n ∈ Finset.range X, row x n * conj (row y n)‖ ≤
      (if x = y then (X : ℝ) else 0) + (Q : ℝ) ^ 2 := by
  by_cases h : x = y
  · subst y
    rw [ite_eq_left rfl]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _n ∈ Finset.range X, (1 : ℝ) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [norm_mul, Complex.norm_conj]
        exact (mul_le_of_le_one_left (norm_nonneg _) (x.2.norm_le_one _)).trans (x.2.norm_le_one _)
      _ ≤ _ := by simp
  · rw [ite_eq_right h, zero_add]
    exact cross_bound hx hy h X

private noncomputable def dual (Q : ℕ) (z : Index → ℂ) (n : ℕ) :=
  ∑ x ∈ family Q, z x * row x n

private theorem dual_identity (Q X : ℕ) (z : Index → ℂ) :
    ((∑ n ∈ Finset.range X, ‖dual Q z n‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ family Q, ∑ y ∈ family Q, z x * conj (z y) *
        ∑ n ∈ Finset.range X, row x n * conj (row y n) := by
  rw [Complex.ofReal_sum]
  simp_rw [Complex.sq_norm, ← Complex.mul_conj, dual, map_sum, map_mul, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem dual_bound (Q X : ℕ) (z : Index → ℂ) :
    ∑ n ∈ Finset.range X, ‖dual Q z n‖ ^ 2 ≤
      (X + (Q : ℝ) ^ 4) * ∑ x ∈ family Q, ‖z x‖ ^ 2 := by
  classical
  let S := ∑ x ∈ family Q, ‖z x‖ ^ 2
  have hS : 0 ≤ S := by unfold S; positivity
  have hcs : (∑ x ∈ family Q, ‖z x‖) ^ 2 ≤ (Q : ℝ) ^ 2 * S := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (family Q) (fun _ => (1 : ℝ)) (fun x => ‖z x‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast family_card Q) hS)
  have hnorm : (∑ n ∈ Finset.range X, ‖dual Q z n‖ ^ 2) =
      ‖((∑ n ∈ Finset.range X, ‖dual Q z n‖ ^ 2 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [hnorm, dual_identity]
  calc
    _ ≤ ∑ x ∈ family Q, ∑ y ∈ family Q,
        ((if x = y then (X : ℝ) * ‖z x‖ ^ 2 else 0) + (Q : ℝ) ^ 2 * (‖z x‖ * ‖z y‖)) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun y hy => ?_))
      rw [norm_mul, norm_mul, Complex.norm_conj]
      refine (mul_le_mul_of_nonneg_left (gram_bound hx hy X) (by positivity)).trans_eq ?_
      by_cases h : x = y
      · subst y; rw [ite_eq_left rfl, ite_eq_left rfl]; ring
      · rw [ite_eq_right h, ite_eq_right h]; ring
    _ = (X : ℝ) * S + (Q : ℝ) ^ 2 * (∑ x ∈ family Q, ‖z x‖) ^ 2 := by
      simp_rw [Finset.sum_add_distrib]
      congr 1
      · unfold S
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x hx => by simp [hx]
      · rw [sq (∑ x ∈ family Q, ‖z x‖), Finset.sum_mul_sum]
        simp_rw [Finset.mul_sum]
    _ ≤ (X : ℝ) * S + (Q : ℝ) ^ 2 * (Q ^ 2 * S) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hcs (by positivity)) _
    _ = _ := by unfold S; ring

private noncomputable def poly (X : ℕ) (a : ℕ → ℂ) (x : Index) :=
  ∑ n ∈ Finset.range X, a n * row x n

private noncomputable def energy (Q X : ℕ) (a : ℕ → ℂ) :=
  (X + (Q : ℝ) ^ 4) * ∑ n ∈ Finset.range X, ‖a n‖ ^ 2

private theorem poly_bound (Q X : ℕ) (a : ℕ → ℂ) :
    ∑ x ∈ family Q, ‖poly X a x‖ ^ 2 ≤ energy Q X a := by
  let z : Index → ℂ := fun x => conj (poly X a x)
  let S := ∑ x ∈ family Q, ‖poly X a x‖ ^ 2
  have hS : 0 ≤ S := by unfold S; positivity
  have heq : (S : ℂ) = ∑ n ∈ Finset.range X, a n * dual Q z n := by
    unfold S dual z
    rw [Complex.ofReal_sum]
    simp_rw [Complex.sq_norm, ← Complex.mul_conj, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show poly X a x * conj (poly X a x) =
      (∑ n ∈ Finset.range X, a n * row x n) * conj (poly X a x) from rfl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hd : ∑ n ∈ Finset.range X, ‖dual Q z n‖ ^ 2 ≤ (X + (Q : ℝ) ^ 4) * S := by
    simpa only [z, S, Complex.norm_conj] using dual_bound Q X z
  have hle : S ≤ ∑ n ∈ Finset.range X, ‖a n‖ * ‖dual Q z n‖ := by
    calc
      _ = ‖(S : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS]
      _ ≤ _ := by
        rw [heq]
        simpa only [norm_mul] using norm_sum_le (Finset.range X) (fun n => a n * dual Q z n)
  have hsq : S ^ 2 ≤ energy Q X a * S := by
    calc
      _ ≤ _ := pow_le_pow_left₀ hS hle 2
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range X) (fun n => ‖a n‖)
        (fun n => ‖dual Q z n‖)
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = _ := by unfold energy; ring
  change S ≤ energy Q X a
  by_cases hz : S = 0
  · rw [hz]; unfold energy; positivity
  · rw [sq] at hsq
    exact le_of_mul_le_mul_right hsq (hS.lt_of_ne (Ne.symm hz))

private theorem bilinear_bound (Q X Y : ℕ) (a b : ℕ → ℂ) :
    ∑ x ∈ family Q, ‖poly X a x * poly Y b x‖ ≤
      Real.sqrt (energy Q X a * energy Q Y b) := by
  simp_rw [norm_mul]
  apply Real.le_sqrt_of_sq_le
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul (poly_bound Q X a)
    (poly_bound Q Y b) (by positivity) (by unfold energy; positivity))

private noncomputable def staircase (X Y : ℕ) (a b : ℕ → ℂ) (u v : ℕ → ℕ) (x : Index) :=
  ∑ m ∈ Finset.range X, ∑ n ∈ Finset.range Y,
    if u m < v n then a m * row x m * (b n * row x n) else 0

private noncomputable def low (a : ℕ → ℂ) (u : ℕ → ℕ) (t m : ℕ) :=
  if u m < t then a m else 0

private noncomputable def high (a : ℕ → ℂ) (u : ℕ → ℕ) (t m : ℕ) :=
  if u m < t then 0 else a m

private theorem split_energy (Q X : ℕ) (a : ℕ → ℂ) (u : ℕ → ℕ) (t : ℕ) :
    energy Q X (low a u t) + energy Q X (high a u t) = energy Q X a := by
  unfold energy
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : u m < t <;> simp [low, high, h]

private theorem split_staircase (X Y : ℕ) (a b : ℕ → ℂ) (u v : ℕ → ℕ) (x : Index) (t : ℕ) :
    staircase X Y a b u v x =
      staircase X Y (low a u t) (low b v t) u v x +
      staircase X Y (high a u t) (high b v t) u v x +
      poly X (low a u t) x * poly Y (high b v t) x := by
  unfold staircase poly
  rw [Finset.sum_mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold low high
  split_ifs <;> first | omega | simp

private theorem sqrt_product_sum {x y z w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hw : 0 ≤ w) : Real.sqrt (x * y) + Real.sqrt (z * w) ≤ Real.sqrt ((x + z) * (y + w)) := by
  apply Real.le_sqrt_of_sq_le
  rw [Real.sqrt_mul hx, Real.sqrt_mul hz]
  have h := sq_nonneg (Real.sqrt x * Real.sqrt w - Real.sqrt z * Real.sqrt y)
  calc
    _ ≤ (Real.sqrt x ^ 2 + Real.sqrt z ^ 2) * (Real.sqrt y ^ 2 + Real.sqrt w ^ 2) := by
      linarith only [h]
    _ = _ := by rw [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sq_sqrt hz, Real.sq_sqrt hw]

private theorem staircase_bound (Q X Y : ℕ) (u v : ℕ → ℕ) (d lo : ℕ) (a b : ℕ → ℂ)
    (ha : ∀ m < X, a m ≠ 0 → lo ≤ u m ∧ u m < lo + 2 ^ d)
    (hb : ∀ n < Y, b n ≠ 0 → lo ≤ v n ∧ v n < lo + 2 ^ d) :
    (∑ x ∈ family Q, ‖staircase X Y a b u v x‖) ≤
      d * Real.sqrt (energy Q X a * energy Q Y b) := by
  induction d generalizing lo a b with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    apply le_of_eq
    refine Finset.sum_eq_zero fun x _ => norm_eq_zero.mpr ?_
    refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun n hn => ?_
    by_cases ha0 : a m = 0
    · simp [ha0]
    by_cases hb0 : b n = 0
    · simp [hb0]
    obtain ⟨hl, _⟩ := ha m (Finset.mem_range.mp hm) ha0
    obtain ⟨_, hu⟩ := hb n (Finset.mem_range.mp hn) hb0
    exact ite_eq_right (by simp only [pow_zero] at hu; omega)
  | succ d ih =>
    let t := lo + 2 ^ d
    have hlow (M : ℕ) (c : ℕ → ℂ) (w : ℕ → ℕ)
        (h : ∀ m < M, c m ≠ 0 → lo ≤ w m ∧ w m < lo + 2 ^ (d + 1)) :
        ∀ m < M, low c w t m ≠ 0 → lo ≤ w m ∧ w m < lo + 2 ^ d := by
      intro m hm hn
      unfold low at hn
      split at hn
      · exact ⟨(h m hm hn).1, by assumption⟩
      · contradiction
    have hhigh (M : ℕ) (c : ℕ → ℂ) (w : ℕ → ℕ)
        (h : ∀ m < M, c m ≠ 0 → lo ≤ w m ∧ w m < lo + 2 ^ (d + 1)) :
        ∀ m < M, high c w t m ≠ 0 → t ≤ w m ∧ w m < t + 2 ^ d := by
      intro m hm hn
      unfold high at hn
      split at hn
      · contradiction
      · have hu := (h m hm hn).2
        rw [pow_succ] at hu
        unfold t at *
        omega
    have hlo := ih lo _ _ (hlow X a u ha) (hlow Y b v hb)
    have hhi := ih t _ _ (hhigh X a u ha) (hhigh Y b v hb)
    have hcross := bilinear_bound Q X Y (low a u t) (high b v t)
    have hsum := sqrt_product_sum (x := energy Q X (low a u t)) (y := energy Q Y (low b v t))
      (z := energy Q X (high a u t)) (w := energy Q Y (high b v t))
      (by unfold energy; positivity) (by unfold energy; positivity)
      (by unfold energy; positivity) (by unfold energy; positivity)
    rw [split_energy, split_energy] at hsum
    have hla : energy Q X (low a u t) ≤ energy Q X a :=
      (le_add_of_nonneg_right (by unfold energy; positivity : 0 ≤ energy Q X (high a u t))).trans_eq
        (split_energy Q X a u t)
    have hhb : energy Q Y (high b v t) ≤ energy Q Y b :=
      (le_add_of_nonneg_left (by unfold energy; positivity : 0 ≤ energy Q Y (low b v t))).trans_eq
        (split_energy Q Y b v t)
    have hxy := hcross.trans (Real.sqrt_le_sqrt (mul_le_mul hla hhb
      (by unfold energy; positivity) (by unfold energy; positivity)))
    rw [Nat.cast_succ, add_mul, one_mul]
    have hsides := add_le_add hlo hhi
    rw [← mul_add] at hsides
    have hboth := hsides.trans (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg d))
    refine le_trans ?_ (add_le_add hboth hxy)
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [split_staircase X Y a b u v x t]
    exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)

private def depth (T : ℕ) := Nat.log 2 (T + 1) + 1

private noncomputable def slice (a : ℕ → ℂ) (j m : ℕ) := if Nat.log 2 m = j then a m else 0

private noncomputable def hyperbola (T : ℕ) (a b : ℕ → ℂ) (x : Index) : ℂ :=
  ∑ m ∈ Finset.range (T + 1), ∑ n ∈ Finset.range (T + 1),
    if m * n ≤ T then a m * row x m * (b n * row x n) else 0

private theorem hyperbola_split (T : ℕ) (a b : ℕ → ℂ) (x : Index) :
    hyperbola T a b x = ∑ j ∈ Finset.range (depth T), hyperbola T (slice a j) b x := by
  unfold hyperbola
  rw [Finset.sum_comm (s := Finset.range (depth T))]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hj : Nat.log 2 m ∈ Finset.range (depth T) := Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Nat.log_mono_right (Finset.mem_range.mp hm).le))
  rw [Finset.sum_eq_single_of_mem (Nat.log 2 m) hj]
  · simp [slice]
  · intro j _ hne
    simp [slice, Ne.symm hne]

private theorem hyperbola_slice (T j : ℕ) (a b : ℕ → ℂ) (ha : a 0 = 0) (hb : b 0 = 0)
    (x : Index) : hyperbola T (slice a j) b x =
      staircase (min (T + 1) (2 ^ (j + 1))) (T / 2 ^ j + 1) (slice a j) b id
        (fun n => T / n + 1) x := by
  unfold hyperbola staircase
  let X := min (T + 1) (2 ^ (j + 1))
  let Y := T / 2 ^ j + 1
  have hX : Finset.range X ⊆ Finset.range (T + 1) := Finset.range_mono (min_le_left _ _)
  have hY : Finset.range Y ⊆ Finset.range (T + 1) :=
    Finset.range_mono (Nat.add_le_add_right (Nat.div_le_self _ _) _)
  rw [← Finset.sum_subset hX]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_subset hY]
    · refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hn : n = 0
      · simp [hn, hb]
      simp only [id, Nat.lt_succ_iff, Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hn)]
    · intro n _ hn
      by_cases hm : m = 0
      · simp [hm, slice, ha]
      by_cases hj : Nat.log 2 m = j
      · have hmj := Nat.pow_le_of_le_log hm hj.ge
        have hmn : ¬ m * n ≤ T := by
          intro hmn
          apply hn
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le
            ((Nat.le_div_iff_mul_le (Nat.two_pow_pos j)).mpr (by
              rw [mul_comm n]; exact (Nat.mul_le_mul_right _ hmj).trans hmn)))
        simp [hmn]
      · simp [slice, hj]
  · intro m hm hmX
    have hj : Nat.log 2 m ≠ j := by
      intro heq
      apply hmX
      exact Finset.mem_range.mpr (lt_min (Finset.mem_range.mp hm)
        (by rw [← heq]; exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) m))
    simp [slice, hj]

private theorem energy_le {Q X : ℕ} {a : ℕ → ℂ} {L : ℝ}
    (hs : ∀ m < Q ^ 4, a m = 0) (ha : ∀ m < X, ‖a m‖ ≤ L) :
    energy Q X a ≤ 2 * (X : ℝ) ^ 2 * L ^ 2 := by
  unfold energy
  rcases le_total X (Q ^ 4) with h | h
  · rw [Finset.sum_eq_zero (fun i hi => by rw [hs i ((Finset.mem_range.mp hi).trans_le h)]; simp),
      mul_zero]
    positivity
  · have h' : (Q : ℝ) ^ 4 ≤ X := by exact_mod_cast h
    calc
      _ ≤ (2 * X : ℝ) * ∑ _m ∈ Finset.range X, L ^ 2 := by
        exact mul_le_mul (by linarith) (Finset.sum_le_sum fun m hm =>
          pow_le_pow_left₀ (norm_nonneg _) (ha m (Finset.mem_range.mp hm)) 2)
          (by positivity) (by positivity)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

private theorem rectangle_size {T j : ℕ} (hj : j ∈ Finset.range (depth T)) :
    min (T + 1) (2 ^ (j + 1)) * (T / 2 ^ j + 1) ≤ 4 * (T + 1) := by
  have hpow : 2 ^ j ≤ T + 1 := Nat.pow_le_of_le_log (Nat.succ_ne_zero T)
    (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  refine (Nat.mul_le_mul_right _ (min_le_right _ _)).trans ?_
  rw [pow_succ', mul_assoc, mul_add, mul_one]
  have h := Nat.mul_div_le T (2 ^ j)
  omega

private theorem slice_bound {Q T j : ℕ} {L : ℝ} {a b : ℕ → ℂ} (hL : 0 ≤ L)
    (ha : ∀ m < T + 1, ‖a m‖ ≤ L) (hb : ∀ n < T + 1, ‖b n‖ ≤ L)
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) (has : ∀ m < Q ^ 4, a m = 0) (hbs : ∀ n < Q ^ 4, b n = 0)
    (hj : j ∈ Finset.range (depth T)) :
    (∑ x ∈ family Q, ‖hyperbola T (slice a j) b x‖) ≤
      depth T * (8 * ((T : ℝ) + 1) * L ^ 2) := by
  let X := min (T + 1) (2 ^ (j + 1))
  let Y := T / 2 ^ j + 1
  have hX : X ≤ T + 1 := min_le_left _ _
  have hY : Y ≤ T + 1 := Nat.add_le_add_right (Nat.div_le_self _ _) _
  have hd : T + 1 < 2 ^ depth T := Nat.lt_pow_succ_log_self (by decide) _
  have hx := energy_le (Q := Q) (X := X) (a := slice a j) (L := L)
    (fun m hm => by simp [slice, has m hm]) (fun m hm => by
      unfold slice
      split
      · exact ha _ (hm.trans_le hX)
      · simpa using hL)
  have hy := energy_le (X := Y) hbs (fun n hn => hb _ (hn.trans_le hY))
  simp_rw [hyperbola_slice T j a b ha0 hb0]
  refine (staircase_bound Q X Y id (fun n => T / n + 1) (depth T) 0 (slice a j) b
    (fun m hm _ => ⟨Nat.zero_le _, by simpa using (hm.trans_le hX).trans hd⟩)
    (fun n _ _ => ⟨Nat.zero_le _, by simpa using (Nat.add_le_add_right
      (Nat.div_le_self T n) 1).trans_lt hd⟩)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hxy : (X : ℝ) * Y ≤ 4 * ((T : ℝ) + 1) := by exact_mod_cast rectangle_size hj
  calc
    _ ≤ Real.sqrt ((2 * (X : ℝ) ^ 2 * L ^ 2) * (2 * (Y : ℝ) ^ 2 * L ^ 2)) :=
      Real.sqrt_le_sqrt (mul_le_mul hx hy (by unfold energy; positivity) (by positivity))
    _ = 2 * ((X : ℝ) * Y) * L ^ 2 := by
      rw [show (2 * (X : ℝ) ^ 2 * L ^ 2) * (2 * (Y : ℝ) ^ 2 * L ^ 2) =
        (2 * ((X : ℝ) * Y) * L ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

private theorem hyperbola_bound {Q T : ℕ} {L : ℝ} {a b : ℕ → ℂ} (hL : 0 ≤ L)
    (ha : ∀ m < T + 1, ‖a m‖ ≤ L) (hb : ∀ n < T + 1, ‖b n‖ ≤ L)
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) (has : ∀ m < Q ^ 4, a m = 0) (hbs : ∀ n < Q ^ 4, b n = 0) :
    (∑ x ∈ family Q, ‖hyperbola T a b x‖) ≤
      (depth T : ℝ) ^ 2 * (8 * ((T : ℝ) + 1) * L ^ 2) := by
  simp_rw [hyperbola_split T a b]
  refine (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _)).trans ?_
  rw [Finset.sum_comm, sq, mul_assoc]
  have hc := Finset.sum_le_card_nsmul (Finset.range (depth T)) _ _
    (fun _ hj => slice_bound hL ha hb ha0 hb0 has hbs hj)
  rwa [Finset.card_range, nsmul_eq_mul] at hc

private noncomputable def twist (N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ p ∈ block N, χ p

open Classical in
private noncomputable def allMass (N q : ℕ) : ℝ :=
  ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), ‖twist N χ‖

private noncomputable def primMass (N q : ℕ) : ℝ :=
  ∑ χ ∈ primitiveSet q, ‖twist N χ‖

private theorem block_unit {N q p : ℕ} (hp : p ∈ block N) (hq : 0 < q) (hqN : q ≤ N) :
    IsUnit (p : ZMod q) := by
  obtain ⟨hpN, hp'⟩ := Finset.mem_filter.mp hp
  rw [ZMod.isUnit_iff_coprime, hp'.coprime_iff_not_dvd]
  exact fun hd => (not_lt_of_ge (Nat.le_of_dvd hq hd)) (hqN.trans_lt (Finset.mem_Ioc.mp hpN).1)

open Classical in
private theorem twist_orthogonality {N q b : ℕ} (hq : 0 < q) (hqN : q ≤ N)
    (hb : IsUnit (b : ZMod q)) :
    (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), χ (b : ZMod q)⁻¹ * twist N χ) =
      ((q.totient : ℂ) * ((block N).filter fun p => p ≡ b [MOD q]).card - (block N).card) := by
  let : NeZero q := ⟨hq.ne'⟩
  have ht : twist N (1 : DirichletCharacter ℂ q) = (block N).card := by
    unfold twist
    exact (Finset.sum_congr rfl fun p hp => MulChar.one_apply (block_unit hp hq hqN)).trans
      (by simp)
  have hb' : IsUnit (b : ZMod q)⁻¹ := by
    rw [← hb.unit_spec, ZMod.inv_coe_unit]
    exact Units.isUnit _
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), MulChar.one_apply hb', one_mul, ht]
  congr 1
  unfold twist
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_boole, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hb]
  simp only [ZMod.natCast_eq_natCast_iff, Nat.ModEq, eq_comm, mul_ite, mul_one, mul_zero]

private theorem residue_error_le {N q : ℕ} (hq : 0 < q) (hqN : q ≤ N) (b : ℕ) :
    |(((block N).filter fun p => p ≡ b [MOD q]).card : ℝ) - (block N).card * density q b| ≤
      allMass N q / q.totient := by
  let : NeZero q := ⟨hq.ne'⟩
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  by_cases hb : b.Coprime q
  · have hbu := (ZMod.isUnit_iff_coprime b q).mpr hb
    have hm : ‖(q.totient : ℂ) * ((block N).filter fun p => p ≡ b [MOD q]).card -
        (block N).card‖ ≤ allMass N q := by
      rw [← twist_orthogonality hq hqN hbu]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
    have hcast : |(q.totient : ℝ) * ((block N).filter fun p => p ≡ b [MOD q]).card -
        (block N).card| ≤ allMass N q := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      push_cast
      exact hm
    rw [density, ite_eq_left hb, le_div_iff₀ hφ, ← abs_of_pos hφ, ← abs_mul]
    convert hcast using 2
    rw [abs_of_pos hφ]
    field_simp
  · have hzero : ((block N).filter fun p => p ≡ b [MOD q]) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨hpp, hpb⟩ := Finset.mem_filter.mp hp
      apply hb
      rw [← ZMod.isUnit_iff_coprime, ← (ZMod.natCast_eq_natCast_iff _ _ _).mpr hpb]
      exact block_unit hpp hq hqN
    rw [hzero, density, ite_eq_right hb]
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero, abs_zero]
    unfold allMass
    positivity

private theorem primMass_nonneg (N q : ℕ) : 0 ≤ primMass N q := by unfold primMass; positivity

private theorem allMass_le_divisor_sum {N q : ℕ} (hq : 0 < q) (hqN : q ≤ N) :
    allMass N q ≤ ∑ d ∈ q.divisors, primMass N d := by
  let : NeZero q := ⟨hq.ne'⟩
  classical
  let lift : DirichletCharacter ℂ q → (Σ d, DirichletCharacter ℂ d) :=
    fun χ => ⟨χ.conductor, χ.primitiveCharacter⟩
  have hχ : ∀ χ : DirichletCharacter ℂ q, twist N χ = twist N χ.primitiveCharacter := by
    intro χ
    refine Finset.sum_congr rfl fun p hp => ?_
    have hc := (ZMod.isUnit_iff_coprime p q).mp (block_unit hp hq hqN)
    simpa only [Int.cast_natCast] using
      (χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hc)).symm
  unfold allMass primMass primitiveSet
  rw [Finset.sum_sigma']
  refine Finset.sum_le_sum_of_injOn lift ?_ ?_ ?_ (fun _ _ _ => norm_nonneg _)
  · intro χ hχ ψ hψ heq
    let recover : (Σ d, DirichletCharacter ℂ d) → DirichletCharacter ℂ q := fun x =>
      if h : x.1 ∣ q then changeLevel h x.2 else 1
    have hr : ∀ χ, recover (lift χ) = χ := by
      intro ρ
      simp only [recover, lift, dite_eq_left ρ.conductor_dvd_level, changeLevel_primitiveCharacter]
    exact (hr χ).symm.trans ((congrArg recover heq).trans (hr ψ))
  · intro x hx
    obtain ⟨χ, hmem, rfl⟩ := Finset.mem_image.mp hx
    have hne : χ.primitiveCharacter ≠ 1 := by
      intro h
      apply (Finset.mem_erase.mp hmem).1
      rw [← χ.changeLevel_primitiveCharacter, h, map_one]
    exact Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, hq.ne'⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩,
        χ.primitiveCharacter_isPrimitive⟩⟩
  · intro χ _
    exact le_of_eq (congrArg norm (hχ χ))

section Vaughan

open ArithmeticFunction

private noncomputable def initial (U : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then f n else 0, by simp⟩

private noncomputable def muSmall (U : ℕ) := initial U (moebius : ArithmeticFunction ℝ)
private noncomputable def lamSmall (U : ℕ) := initial U vonMangoldt
private noncomputable def muTail (U : ℕ) := (moebius : ArithmeticFunction ℝ) - muSmall U
private noncomputable def lamTail (U : ℕ) := (vonMangoldt - lamSmall U) * zeta

private theorem vaughan (U : ℕ) :
    vonMangoldt = muSmall U * ArithmeticFunction.log - (muSmall U * lamSmall U) * zeta +
      lamSmall U + muTail U * lamTail U := by
  unfold muTail lamTail
  rw [sub_mul, sub_mul, vonMangoldt_mul_zeta, mul_sub, mul_sub, moebius_mul_log_eq_vonMangoldt,
    ← mul_assoc, mul_right_comm (moebius : ArithmeticFunction ℝ),
    coe_moebius_mul_coe_zeta, one_mul, ← mul_assoc]
  abel

private theorem tail_vanish (U n : ℕ) (hn : n ≤ U) : muTail U n = 0 ∧ lamTail U n = 0 := by
  constructor
  · rw [muTail, sub_apply]
    simp [muSmall, initial, hn]
  · rw [lamTail, coe_mul_zeta_apply]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [sub_apply]
    simp [lamSmall, initial, (Nat.divisor_le hd).trans hn]

private theorem tail_abs (U n : ℕ) : |muTail U n| ≤ 1 ∧ |lamTail U n| ≤ Real.log n := by
  constructor
  · by_cases hn : n ≤ U
    · simp [(tail_vanish U n hn).1]
    · rw [muTail, sub_apply]
      simpa [muSmall, initial, hn] using
        (show |(moebius n : ℝ)| ≤ 1 by exact_mod_cast (abs_moebius_le_one (n := n)))
  · rw [lamTail, coe_mul_zeta_apply, ← vonMangoldt_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [sub_apply]
    by_cases hm : m ≤ U <;>
      simp [lamSmall, initial, hm, abs_of_nonneg vonMangoldt_nonneg, vonMangoldt_nonneg]

private theorem initial_abs (U n : ℕ) : |muSmall U n| ≤ 1 ∧ |lamSmall U n| ≤ vonMangoldt n := by
  have hμ : |(moebius n : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := n))
  by_cases hn : n ≤ U <;> simp [muSmall, lamSmall, initial, hn, hμ, vonMangoldt_nonneg,
    abs_of_nonneg vonMangoldt_nonneg]

private theorem initial_prod_abs (U n : ℕ) : |(muSmall U * lamSmall U) n| ≤ Real.log n := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal'
    (fun d e => muSmall U d * lamSmall U e), ← vonMangoldt_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (initial_abs U _).1).trans (initial_abs U _).2

private theorem initial_prod_support (U n : ℕ) (hn : U ^ 2 < n) :
    (muSmall U * lamSmall U) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun x hx => ?_
  have he := (Nat.mem_divisorsAntidiagonal.mp hx).1
  by_cases h : x.1 ≤ U
  · have h' : ¬x.2 ≤ U := fun h' => by
      have hh := Nat.mul_le_mul h h'
      rw [he, ← sq] at hh
      exact hn.not_ge hh
    simp [lamSmall, initial, h']
  · simp [muSmall, initial, h]

private noncomputable def spun (x : Index) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => (f n : ℂ) * row x n, by simp⟩

private theorem spun_mul (x : Index) (f g : ArithmeticFunction ℝ) :
    spun x (f * g) = spun x f * spun x g := by
  ext n
  change (((f * g) n : ℝ) : ℂ) * row x n = _
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, Complex.ofReal_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hxy := (Nat.mem_divisorsAntidiagonal.mp hp).1
  have hrow : row x n = row x p.1 * row x p.2 := by
    rw [← hxy]
    simp only [row, Nat.cast_mul, map_mul]
  rw [hrow, Complex.ofReal_mul]
  change _ = (f p.1 * row x p.1) * (g p.2 * row x p.2)
  ring

private noncomputable def partialTwist (T : ℕ) (x : Index) (f : ArithmeticFunction ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc 0 T, spun x f n

private theorem partial_mul (T : ℕ) (x : Index) (f g : ArithmeticFunction ℝ) :
    partialTwist T x (f * g) =
      ∑ d ∈ Finset.Ioc 0 T, spun x f d * partialTwist (T / d) x g := by
  rw [partialTwist, spun_mul, sum_Ioc_mul_eq_sum_sum]
  rfl

private theorem sum_Ioc_zero {F : ℕ → ℂ} (hF : F 0 = 0) (T : ℕ) :
    ∑ n ∈ Finset.Ioc 0 T, F n = ∑ n ∈ Finset.range (T + 1), F n := by
  refine Finset.sum_subset (fun n hn => Finset.mem_range.mpr (Nat.lt_succ_of_le
    (Finset.mem_Ioc.mp hn).2)) ?_
  intro n hn h
  simp only [Finset.mem_range, Finset.mem_Ioc] at hn h
  rwa [show n = 0 by omega]

private theorem partial_hyperbola (T : ℕ) (x : Index) (f g : ArithmeticFunction ℝ) :
    partialTwist T x (f * g) = hyperbola T (fun n => f n) (fun n => g n) x := by
  rw [partialTwist, spun_mul, sum_Ioc_mul_eq_sum_prod_filter, Finset.sum_filter,
    Finset.sum_product]
  unfold hyperbola
  rw [sum_Ioc_zero (by simp)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [sum_Ioc_zero (by simp)]
  rfl

private theorem partial_vaughan (U T : ℕ) (x : Index) :
    partialTwist T x vonMangoldt = partialTwist T x (muSmall U * ArithmeticFunction.log) -
      partialTwist T x (muSmall U * lamSmall U * zeta) + partialTwist T x (lamSmall U) +
      partialTwist T x (muTail U * lamTail U) := by
  rw [vaughan U]
  unfold partialTwist
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [spun, add_mul, sub_mul]

private theorem row_norm (x : Index) (n : ℕ) : ‖row x n‖ ≤ 1 := x.2.norm_le_one _

private theorem spun_norm (x : Index) (f : ArithmeticFunction ℝ) (n : ℕ) :
    ‖spun x f n‖ ≤ |f n| := by
  change ‖(f n : ℂ) * row x n‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (row_norm _ _)

private theorem row_partial_bound {Q : ℕ} {x : Index} (hx : x ∈ family Q) (T : ℕ) :
    ‖∑ n ∈ Finset.range T, row x n‖ ≤ (Q : ℝ) := by
  classical
  obtain ⟨hq, hχ⟩ := Finset.mem_sigma.mp hx
  obtain ⟨hq0, hq1⟩ := Finset.mem_Icc.mp hq
  have hχ' : x.2 ≠ 1 := (Finset.mem_erase.mp (Finset.mem_filter.mp hχ).1).1
  exact (sum_nonprincipal hq0 hχ' T).trans (Nat.cast_le.mpr hq1)

private theorem zeta_partial_bound {Q : ℕ} {x : Index} (hx : x ∈ family Q) (T : ℕ) :
    ‖partialTwist T x zeta‖ ≤ (Q : ℝ) + 1 := by
  have heq : partialTwist T x zeta = (∑ n ∈ Finset.range (T + 1), row x n) - row x 0 := by
    rw [← Finset.sum_erase_eq_sub (Finset.mem_range.mpr (Nat.zero_lt_succ T)), partialTwist]
    refine Finset.sum_congr (by ext; simp; omega) fun n hn => ?_
    have hn0 := (Finset.mem_erase.mp hn).1
    change (((zeta n : ℕ) : ℝ) : ℂ) * row x n = _
    simp [zeta_apply_ne hn0]
  rw [heq]
  exact (norm_sub_le _ _).trans (add_le_add (row_partial_bound hx _) (row_norm _ _))

private theorem log_mono_nat {m n : ℕ} (h : m ≤ n) : Real.log m ≤ Real.log n := by
  by_cases hm : m = 0
  · simpa [hm] using Real.log_natCast_nonneg n
  exact Real.log_le_log (by positivity) (by exact_mod_cast h)

private theorem log_partial_bound {Q : ℕ} {x : Index} (hx : x ∈ family Q) (T : ℕ) :
    ‖partialTwist T x ArithmeticFunction.log‖ ≤ 2 * Real.log T * Q := by
  let w : ℕ → ℝ := fun n => Real.log n
  have heq : partialTwist T x ArithmeticFunction.log =
      ∑ n ∈ Finset.range (T + 1), w n • row x n := by
    rw [partialTwist, sum_Ioc_zero (by simp)]
    exact Finset.sum_congr rfl fun n _ => by rw [Complex.real_smul]; rfl
  rw [heq, Finset.sum_range_by_parts, Nat.add_sub_cancel]
  refine (norm_sub_le _ _).trans ?_
  have hw : 0 ≤ w T := Real.log_natCast_nonneg T
  have ht : (∑ i ∈ Finset.range T, (w (i + 1) - w i) * Q) = w T * Q := by
    rw [← Finset.sum_mul, Finset.sum_range_sub w, show w 0 = 0 by simp [w], sub_zero]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
  change _ ≤ 2 * w T * Q
  rw [mul_assoc, two_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (row_partial_bound hx _) hw) ?_
  refine (norm_sum_le _ _).trans (le_trans ?_ ht.le)
  refine Finset.sum_le_sum fun i _ => ?_
  have hwi : 0 ≤ w (i + 1) - w i := sub_nonneg.mpr (log_mono_nat (Nat.le_succ i))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hwi]
  exact mul_le_mul_of_nonneg_left (row_partial_bound hx _) hwi

private theorem sum_short_le {T D : ℕ} {f : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ n, D < n → f n = 0) (hf : ∀ n ≤ T, ‖f n‖ ≤ B) :
    ‖∑ n ∈ Finset.Ioc 0 T, f n‖ ≤ D * B := by
  have hsub : Finset.Ioc 0 (min T D) ⊆ Finset.Ioc 0 T :=
    Finset.Ioc_subset_Ioc le_rfl (min_le_left _ _)
  rw [← Finset.sum_subset hsub (fun n hn hn' => hs n (by
    simp only [Finset.mem_Ioc, le_min_iff] at hn hn'; omega))]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ B
    (fun n hn => hf _ (Finset.mem_Ioc.mp (hsub hn)).2)).trans ?_
  rw [nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) hB

private theorem type_one {T D : ℕ} {x : Index} {f g : ArithmeticFunction ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : ∀ n, D < n → f n = 0)
    (hf : ∀ n ≤ T, |f n| ≤ A) (hg : ∀ n ≤ T, ‖partialTwist n x g‖ ≤ B) :
    ‖partialTwist T x (f * g)‖ ≤ D * (A * B) := by
  rw [partial_mul]
  refine sum_short_le (mul_nonneg hA hB) ?_ ?_
  · intro n hn
    rw [show spun x f n = 0 by change (f n : ℂ) * row x n = 0; simp [hs n hn], zero_mul]
  · intro n hn
    rw [norm_mul]
    exact mul_le_mul ((spun_norm _ _ _).trans (hf _ hn)) (hg _ (Nat.div_le_self _ _))
      (norm_nonneg _) hA

private theorem type_one_bound {Q : ℕ} {x : Index} (hx : x ∈ family Q) (U T : ℕ) :
    ‖partialTwist T x vonMangoldt‖ ≤
      (U * (1 * (2 * Real.log T * Q)) + (↑(U ^ 2 : ℕ) : ℝ) * (Real.log T * (Q + 1)) +
        U * Real.log T) + ‖partialTwist T x (muTail U * lamTail U)‖ := by
  have hL := Real.log_natCast_nonneg T
  rw [partial_vaughan U]
  refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · refine type_one zero_le_one (by positivity) (fun n hn => by
      simp [muSmall, initial, hn.not_ge]) (fun n _ => (initial_abs U n).1) ?_
    exact fun n hn => (log_partial_bound hx n).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (log_mono_nat hn)
        (by norm_num)) (by positivity))
  · exact type_one hL (by positivity) (initial_prod_support U)
      (fun n hn => (initial_prod_abs U n).trans (log_mono_nat hn))
      (fun n _ => zeta_partial_bound hx n)
  · refine sum_short_le hL ?_ ?_
    · intro n hn
      change (lamSmall U n : ℂ) * row x n = 0
      simp [lamSmall, initial, hn.not_ge]
    · exact fun n hn => (spun_norm _ _ _).trans ((initial_abs U n).2.trans
        (vonMangoldt_le_log.trans (log_mono_nat hn)))

private theorem type_two_bound {Q U T : ℕ} (hU : Q ^ 4 ≤ U) :
    (∑ x ∈ family Q, ‖partialTwist T x (muTail U * lamTail U)‖) ≤
      (depth T : ℝ) ^ 2 * (8 * ((T : ℝ) + 1) * (1 + Real.log T) ^ 2) := by
  simp_rw [partial_hyperbola]
  have hL := Real.log_natCast_nonneg T
  refine hyperbola_bound (by positivity) ?_ ?_ (by simp) (by simp) ?_ ?_
  · intro m _
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (tail_abs U m).1.trans (by linarith)
  · intro n hn
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (tail_abs U n).2.trans ((log_mono_nat (Nat.le_of_lt_succ hn)).trans (by linarith))
  · intro m hm
    rw [(tail_vanish U m (hm.le.trans hU)).1, Complex.ofReal_zero]
  · intro n hn
    rw [(tail_vanish U n (hn.le.trans hU)).2, Complex.ofReal_zero]

private theorem cutoff_power (N : ℕ) : cutoff N ^ 16 ≤ N := by
  have hs (n : ℕ) : n.sqrt ^ 2 ≤ n := by simpa only [sq] using Nat.sqrt_le n
  rw [show 16 = 2 * (2 * (2 * 2)) from rfl, pow_mul]
  refine (Nat.pow_le_pow_left (hs N.sqrt.sqrt.sqrt) _).trans ?_
  rw [pow_mul]
  refine (Nat.pow_le_pow_left (hs N.sqrt.sqrt) _).trans ?_
  rw [pow_mul]
  exact (Nat.pow_le_pow_left (hs N.sqrt) _).trans (hs N)

private theorem principal_budget {Q N : ℕ} {l L : ℝ} (hQ : 1 ≤ Q) (hpow : Q ^ 16 ≤ N)
    (hl : 0 ≤ l) (hlL : l ≤ L) :
    (Q : ℝ) ^ 2 * (↑(Q ^ 4 : ℕ) * (1 * (2 * l * Q)) + ↑((Q ^ 4) ^ 2 : ℕ) * (l * (Q + 1)) +
      ↑(Q ^ 4 : ℕ) * l) ≤ 5 * N * L := by
  have hq : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hp : (Q : ℝ) ^ 16 ≤ N := by exact_mod_cast hpow
  have h (k : ℕ) (hk : k ≤ 16) : (Q : ℝ) ^ k * l ≤ N * L :=
    mul_le_mul ((pow_le_pow_right₀ hq hk).trans hp) hlL hl (by positivity)
  push_cast
  linarith only [h 7 (by decide), h 11 (by decide), h 10 (by decide), h 6 (by decide)]

private theorem vaughan_mean {Q N T : ℕ} {L : ℝ} (hQ : 1 ≤ Q) (hpow : Q ^ 16 ≤ N)
    (hN : 1 ≤ N) (hT : T ≤ 2 * N) (hL : 1 ≤ L) (hd : (depth T : ℝ) ≤ L)
    (hl : 1 + Real.log T ≤ L) :
    ∑ x ∈ family Q, ‖partialTwist T x vonMangoldt‖ ≤ 29 * N * L ^ 4 := by
  have hlt := Real.log_natCast_nonneg T
  have hln : 0 ≤ L := by linarith
  have hT' : (T : ℝ) + 1 ≤ 3 * N := by exact_mod_cast (show T + 1 ≤ 3 * N by omega)
  have hp := principal_budget hQ hpow hlt (show Real.log T ≤ L by linarith)
  have h1 : 5 * (N : ℝ) * L ≤ 5 * N * L ^ 4 := by
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hL (by decide)) (by positivity)
  have h2 : (depth T : ℝ) ^ 2 * (8 * ((T : ℝ) + 1) * (1 + Real.log T) ^ 2) ≤
      24 * N * L ^ 4 := by
    calc
      _ ≤ L ^ 2 * (8 * (3 * N) * L ^ 2) := by gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum (fun x hx => type_one_bound hx (Q ^ 4) T)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hc : ((family Q).card : ℝ) ≤ (Q : ℝ) ^ 2 := by exact_mod_cast family_card Q
  exact (add_le_add ((mul_le_mul_of_nonneg_right hc (by positivity)).trans (hp.trans h1))
    ((type_two_bound (le_refl (Q ^ 4))).trans h2)).trans_eq (by ring)

private noncomputable def thetaTerm (x : Index) (n : ℕ) : ℂ :=
  if n.Prime then (Real.log n : ℂ) * row x n else 0

private theorem theta_error (x : Index) {T : ℕ} (hT : 1 ≤ T) :
    ‖(∑ n ∈ Finset.range (T + 1), thetaTerm x n) - partialTwist T x vonMangoldt‖ ≤
      2 * Real.sqrt T * Real.log T := by
  have heq : thetaTerm x 0 = 0 := by simp [thetaTerm]
  rw [← sum_Ioc_zero heq, partialTwist, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ (Chebyshev.psi_sub_theta_le
    (by exact_mod_cast hT : (1 : ℝ) ≤ T)))
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter]
  refine Finset.sum_le_sum fun n _ => ?_
  by_cases hn : n.Prime
  · change ‖thetaTerm x n - (vonMangoldt n : ℂ) * row x n‖ ≤ _
    simp [thetaTerm, hn, vonMangoldt_apply_prime hn]
  · simpa [thetaTerm, hn, abs_of_nonneg vonMangoldt_nonneg] using spun_norm x vonMangoldt n

private theorem theta_mean {Q N T : ℕ} {L : ℝ} (hQ : 1 ≤ Q) (hpow : Q ^ 16 ≤ N)
    (hN : 1 ≤ N) (hT0 : 1 ≤ T) (hT : T ≤ 2 * N) (hL : 1 ≤ L) (hd : (depth T : ℝ) ≤ L)
    (hl : 1 + Real.log T ≤ L) :
    ∑ x ∈ family Q, ‖∑ n ∈ Finset.range (T + 1), thetaTerm x n‖ ≤ 33 * N * L ^ 4 := by
  have hlt := Real.log_natCast_nonneg T
  have he : (Q : ℝ) ^ 2 * Real.sqrt T ≤ 2 * N := by
    have hp : (Q : ℝ) ^ 4 ≤ N := by
      exact_mod_cast (Nat.pow_le_pow_right hQ (show 4 ≤ 16 by decide)).trans hpow
    have ht : (T : ℝ) ≤ 2 * N := by exact_mod_cast hT
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul]
    exact (mul_le_mul hp ht (by positivity) (by positivity)).trans (by nlinarith)
  have hsum : ((family Q).card : ℝ) * (2 * Real.sqrt T * Real.log T) ≤ 4 * N * L ^ 4 := by
    have hc : ((family Q).card : ℝ) ≤ (Q : ℝ) ^ 2 := by exact_mod_cast family_card Q
    have hl' : Real.log T ≤ L ^ 4 := (show Real.log T ≤ L by linarith).trans
      (le_self_pow₀ hL (by decide))
    calc
      _ = 2 * (((family Q).card : ℝ) * Real.sqrt T) * Real.log T := by ring
      _ ≤ 2 * (2 * N) * L ^ 4 := mul_le_mul (mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right hc (by positivity)).trans he) (by norm_num)) hl'
          hlt (by positivity)
      _ = _ := by ring
  have hsum' := vaughan_mean hQ hpow hN hT hL hd hl
  calc
    _ ≤ ∑ x ∈ family Q,
        (2 * Real.sqrt T * Real.log T + ‖partialTwist T x vonMangoldt‖) := by
      refine Finset.sum_le_sum fun x _ => ?_
      exact (norm_le_norm_sub_add _ _).trans (add_le_add_left (theta_error x hT0) _)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      linarith only [hsum, hsum']

end Vaughan

private noncomputable def invLog (n : ℕ) := (Real.log n)⁻¹

private theorem prime_abel {N : ℕ} (hN : 1 ≤ N) (x : Index) :
    twist N x.2 = invLog (2 * N) • (∑ i ∈ Finset.range (2 * N + 1), thetaTerm x i) -
      invLog (N + 1) • (∑ i ∈ Finset.range (N + 1), thetaTerm x i) -
        ∑ n ∈ Finset.Ioc N (2 * N - 1), (invLog (n + 1) - invLog n) •
          (∑ i ∈ Finset.range (n + 1), thetaTerm x i) := by
  rw [← Finset.sum_Ioc_by_parts invLog (thetaTerm x) (by omega : N < 2 * N), twist, block,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp => ?_
  by_cases h : p.Prime
  · have hl : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast h.one_lt)).ne'
    rw [ite_eq_left h, thetaTerm, ite_eq_left h, invLog, Complex.real_smul,
      Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hl), one_mul]
    rfl
  · simp [h, thetaTerm]

private theorem invLog_variation {N : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ Real.log N) :
    ∑ n ∈ Finset.Ioc N (2 * N - 1), |invLog (n + 1) - invLog n| ≤ 1 := by
  have hanti : ∀ n ∈ Finset.Ioc N (2 * N - 1), invLog (n + 1) ≤ invLog n := by
    intro n hn
    have hp : 0 < Real.log n := (zero_lt_one.trans_le hL).trans_le
      (log_mono_nat (Finset.mem_Ioc.mp hn).1.le)
    simpa only [invLog, one_div] using one_div_le_one_div_of_le hp (log_mono_nat (Nat.le_succ n))
  have heq : Finset.Ioc N (2 * N - 1) = Finset.Ico (N + 1) (2 * N) := by
    ext; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
  calc
    _ = ∑ n ∈ Finset.Ioc N (2 * N - 1), (invLog n - invLog (n + 1)) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [abs_of_nonpos (sub_nonpos.mpr (hanti n hn)), neg_sub]
    _ = invLog (N + 1) - invLog (2 * N) := by
      rw [heq]
      have h := Finset.sum_range_add_sum_Ico (fun n => invLog n - invLog (n + 1))
        (by omega : N + 1 ≤ 2 * N)
      rw [Finset.sum_range_sub', Finset.sum_range_sub'] at h
      linarith
    _ ≤ 1 := by
      refine (sub_le_self _ (inv_nonneg.mpr (Real.log_natCast_nonneg _))).trans ?_
      exact inv_le_one_of_one_le₀ (hL.trans (log_mono_nat (Nat.le_succ N)))

private theorem unweight {N : ℕ} {S : Finset Index} {M : ℝ} (hN : 1 ≤ N)
    (hL : 1 ≤ Real.log N) (hM : 0 ≤ M)
    (ht : ∀ t, N ≤ t → t ≤ 2 * N →
      ∑ x ∈ S, ‖∑ n ∈ Finset.range (t + 1), thetaTerm x n‖ ≤ M) :
    (∑ x ∈ S, ‖twist N x.2‖) ≤ 3 * M := by
  let G (t : ℕ) (x : Index) := ∑ n ∈ Finset.range (t + 1), thetaTerm x n
  have hend (t j : ℕ) (ht1 : N ≤ t) (ht2 : t ≤ 2 * N) (hj : N ≤ j) :
      ∑ x ∈ S, ‖invLog j • G t x‖ ≤ M := by
    have hj' : |invLog j| ≤ 1 := by
      rw [invLog, abs_of_nonneg (inv_nonneg.mpr (Real.log_natCast_nonneg _))]
      exact inv_le_one_of_one_le₀ (hL.trans (log_mono_nat hj))
    simp_rw [norm_smul, Real.norm_eq_abs]
    rw [← Finset.mul_sum]
    exact (mul_le_of_le_one_left (by positivity) hj').trans (ht t ht1 ht2)
  have hv : (∑ x ∈ S, ∑ n ∈ Finset.Ioc N (2 * N - 1),
      ‖(invLog (n + 1) - invLog n) • G n x‖) ≤ M := by
    rw [Finset.sum_comm]
    simp_rw [norm_smul, Real.norm_eq_abs, ← Finset.mul_sum]
    refine le_trans ?_ (mul_le_of_le_one_left hM (invLog_variation hN hL))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun n hn => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hn
    exact mul_le_mul_of_nonneg_left (ht n h1.le (by omega)) (abs_nonneg _)
  have h1 := hend (2 * N) (2 * N) (by omega) le_rfl (by omega)
  have h2 := hend N (N + 1) le_rfl (by omega) (by omega)
  refine le_trans ?_ ((add_le_add (add_le_add h1 h2) hv).trans_eq (by ring))
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [prime_abel hN x]
  exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sum_le _ _))

private theorem depth_control {N T : ℕ} (hN : 1 ≤ N) (hT : T ≤ 2 * N)
    (hl : 100 ≤ Real.log N) :
    (depth T : ℝ) ≤ Real.log N ^ 2 ∧ 1 + Real.log T ≤ Real.log N ^ 2 := by
  have hlog : Real.log (↑(T + 1 : ℕ)) ≤ Real.log N + Real.log 3 := by
    have := log_mono_nat (show T + 1 ≤ N * 3 by omega)
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by positivity) (by norm_num)] at this
    exact this
  have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
  have hhalf : (Real.log 2)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    have hx := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [Real.log_inv] at hx
    linarith
  constructor
  · unfold depth
    push_cast
    have h := Real.natLog_le_logb (T + 1) 2
    rw [Real.logb, Nat.cast_ofNat, div_eq_mul_inv] at h
    have hb := mul_le_mul_of_nonneg_left hhalf (Real.log_natCast_nonneg (T + 1))
    nlinarith
  · have := log_mono_nat (Nat.le_succ T)
    nlinarith

private theorem cover_primes : ∃ B : ℕ, ∀ᶠ N : ℕ in atTop,
    (∑ q ∈ moduli N, primMass N q) ≤ N * Real.log N ^ B := by
  refine ⟨9, ?_⟩
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hlog.eventually (eventually_ge_atTop 100)] with N hn hl
  change 100 ≤ Real.log N at hl
  have hq : 1 ≤ cutoff N := by
    unfold cutoff
    exact Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr hn)))
  have hL : 1 ≤ Real.log N ^ 2 := by nlinarith
  have hmean : ∀ T : ℕ, N ≤ T → T ≤ 2 * N → ∑ x ∈ family (cutoff N),
      ‖∑ n ∈ Finset.range (T + 1), thetaTerm x n‖ ≤ 33 * N * (Real.log N ^ 2) ^ 4 := by
    intro T ht ht'
    obtain ⟨hd, hlogT⟩ := depth_control hn ht' hl
    exact theta_mean hq (cutoff_power N) hn (hn.trans ht) ht' hL hd hlogT
  unfold primMass
  rw [Finset.sum_sigma']
  refine (unweight hn (by linarith) (by positivity) hmean).trans ?_
  calc
    _ = 99 * ((N : ℝ) * Real.log N ^ 8) := by ring
    _ ≤ Real.log N * ((N : ℝ) * Real.log N ^ 8) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

private noncomputable def powerWeight (σ : ℝ) (n : ℕ) := (n : ℝ) ^ (-σ)

private theorem powerWeight_anti {σ : ℝ} (hσ : 1 < σ) {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    powerWeight σ n ≤ powerWeight σ m := by
  unfold powerWeight
  rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg _)]
  exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hmn)
    (by linarith))

private theorem powerWeight_le {σ : ℝ} (hσ : 1 < σ) {n : ℕ} (hn : 0 < n) :
    powerWeight σ n ≤ 1 / (n : ℝ) := by
  rw [powerWeight, Real.rpow_neg (Nat.cast_nonneg _), one_div]
  apply inv_anti₀ (by positivity)
  simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1 : ℝ) ≤ n) hσ.le

private theorem powerWeight_variation {σ : ℝ} (hσ : 1 < σ) {q X : ℕ} (hq : 0 < q) (hX : q < X) :
    ∑ n ∈ Finset.Ioc q (X - 1), |powerWeight σ (n + 1) - powerWeight σ n| ≤ 1 / (q : ℝ) := by
  have hsum := Finset.sum_range_add_sum_Ico (fun n => powerWeight σ n - powerWeight σ (n + 1))
    (show q + 1 ≤ X from hX)
  rw [Finset.sum_range_sub', Finset.sum_range_sub'] at hsum
  have heq : Finset.Ioc q (X - 1) = Finset.Ico (q + 1) X := by
    ext; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
  rw [heq]
  calc
    _ = ∑ n ∈ Finset.Ico (q + 1) X, (powerWeight σ n - powerWeight σ (n + 1)) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' := (Finset.mem_Ico.mp hn).1
      rw [abs_of_nonpos (sub_nonpos.mpr (powerWeight_anti hσ (by omega) (Nat.le_succ n))), neg_sub]
    _ ≤ powerWeight σ (q + 1) := by
      have h0 : 0 ≤ powerWeight σ X := by unfold powerWeight; positivity
      linarith
    _ ≤ _ := (powerWeight_anti hσ hq (Nat.le_succ _)).trans (powerWeight_le hσ hq)

private theorem sum_power_tail {σ : ℝ} (hσ : 1 < σ) {q X : ℕ} (hq : 0 < q) (hX : q < X)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    ‖∑ n ∈ Finset.Ioc q X, powerWeight σ n • χ n‖ ≤ 3 := by
  have he (T U : ℕ) (hT : q ≤ T) :
      ‖powerWeight σ T • (∑ n ∈ Finset.range U, χ n)‖ ≤ 1 := by
    have hpos : 0 ≤ powerWeight σ T := by unfold powerWeight; positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos]
    exact (mul_le_mul ((powerWeight_anti hσ hq hT).trans (powerWeight_le hσ hq))
      (sum_nonprincipal hq hχ _) (norm_nonneg _) (by positivity)).trans_eq
        (one_div_mul_cancel (by positivity))
  rw [Finset.sum_Ioc_by_parts (powerWeight σ) (fun n : ℕ => χ n) hX]
  refine (norm_sub_le _ _).trans (le_trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (he _ _ hX.le) (he _ _ (Nat.le_succ _))))
    (norm_sum_le _ _)) ?_)
  have hv := powerWeight_variation hσ hq hX
  have hs : ∑ i ∈ Finset.Ioc q (X - 1),
      ‖(powerWeight σ (i + 1) - powerWeight σ i) • ∑ j ∈ Finset.range (i + 1), χ j‖ ≤ 1 := by
    simp_rw [norm_smul, Real.norm_eq_abs]
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg q)).trans_eq
      (one_div_mul_cancel (by positivity)))
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (sum_nonprincipal hq hχ _)
      (abs_nonneg _)
  linarith

private theorem nonprincipal_L_bound {σ : ℝ} (hσ : 1 < σ) {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    ‖LFunction χ σ‖ ≤ 4 + Real.log q := by
  have hq : 0 < q := NeZero.pos _
  have hre : 1 < (σ : ℂ).re := hσ
  let f := LSeries.term (fun n : ℕ => χ n) (σ : ℂ)
  have heq (n : ℕ) (hn : 0 < n) : f n = powerWeight σ n • χ n := by
    rw [show f n = χ n / (n : ℂ) ^ (σ : ℂ) from LSeries.term_of_ne_zero hn.ne' _ _,
      Complex.real_smul, powerWeight, Real.rpow_neg (Nat.cast_nonneg _), Complex.ofReal_inv,
      Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast, div_eq_mul_inv, mul_comm]
  have hhead : ‖∑ n ∈ Finset.Ioc 0 q, f n‖ ≤ 1 + Real.log q := by
    refine (norm_sum_le _ _).trans ?_
    have hh : (∑ n ∈ Finset.Ioc 0 q, 1 / (n : ℝ)) ≤ 1 + Real.log q := by
      have hset : Finset.Ioc 0 q = Finset.Icc 1 q := by ext; simp; omega
      rw [hset]
      simpa using MetaMathlibExt.DirichletPolynomial.sum_divisor_pow_div_le 0 q
    refine le_trans (Finset.sum_le_sum fun n hn => ?_) hh
    have hn0 := (Finset.mem_Ioc.mp hn).1
    have hpos : 0 ≤ powerWeight σ n := by unfold powerWeight; positivity
    rw [heq n hn0, norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos]
    exact (mul_le_of_le_one_right hpos (χ.norm_le_one _)).trans (powerWeight_le hσ hn0)
  have ht : Tendsto (fun T => ∑ n ∈ Finset.range T, f n) atTop (nhds (LFunction χ σ)) := by
    rw [LFunction_eq_LSeries χ hre]
    exact (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hre).tendsto_sum_tsum_nat
  apply le_of_tendsto ht.norm
  filter_upwards [eventually_gt_atTop (q + 1)] with T hT
  obtain ⟨X, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
  change ‖∑ n ∈ Finset.range (X + 1), f n‖ ≤ _
  have hX : q < X := by omega
  rw [← sum_Ioc_zero (show f 0 = 0 by simp [f]),
    ← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le q) hX.le, Finset.sum_union]
  · have htail : ‖∑ n ∈ Finset.Ioc q X, f n‖ ≤ 3 := by
      have hsum := Finset.sum_congr (s₁ := Finset.Ioc q X) rfl (fun n hn =>
        heq n (hq.trans (Finset.mem_Ioc.mp hn).1))
      rw [hsum]
      exact sum_power_tail hσ hq hX hχ
    exact (norm_add_le _ _).trans ((add_le_add hhead htail).trans_eq (by ring))
  · exact Finset.disjoint_left.mpr fun n h₁ h₂ =>
      (Finset.mem_Ioc.mp h₂).1.not_ge (Finset.mem_Ioc.mp h₁).2

private theorem page_factor {z w : ℂ} {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hz : z = 0 ∨ z = 1 ∨ z = -1) (hw : w = 0 ∨ w = 1 ∨ w = -1) :
    1 ≤ ‖(1 - (a : ℂ))⁻¹‖ * ‖(1 - z * a)⁻¹‖ * ‖(1 - w * a)⁻¹‖ *
      ‖(1 - z * conj w * a)⁻¹‖ := by
  have hm : ‖1 - (a : ℂ)‖ = 1 - a := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_of_nonneg (by linarith)]
  have hp : ‖1 + (a : ℂ)‖ = 1 + a := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_of_nonneg (by linarith)]
  have h₁ : 1 ≤ (1 - a)⁻¹ := (one_le_inv₀ (by linarith : 0 < 1 - a)).mpr (by linarith)
  have h₂ : 1 ≤ (1 - a)⁻¹ * (1 + a)⁻¹ := by
    rw [← mul_inv]
    exact (one_le_inv₀ (mul_pos (by linarith : 0 < 1 - a) (by linarith : 0 < 1 + a))).mpr
      (by nlinarith)
  have h₃ := one_le_mul_of_one_le_of_one_le h₁ h₁
  have h₄ := one_le_mul_of_one_le_of_one_le h₂ h₂
  have h₅ := one_le_mul_of_one_le_of_one_le h₃ h₃
  rcases hz with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
    simp only [map_zero, map_one, map_neg, neg_mul, mul_neg, one_mul, mul_one, zero_mul, mul_zero,
      neg_neg, neg_zero, sub_zero, sub_neg_eq_add, norm_inv, norm_one, inv_one, hm, hp] <;>
    first | exact h₁ | exact h₂ | exact h₃ | linarith only [h₄, h₅]

private theorem page_euler_product {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) (hχ : χ.IsQuadratic) (hψ : ψ.IsQuadratic) {σ : ℝ} (hσ : 1 < σ) :
    1 ≤ ‖riemannZeta σ‖ * ‖LFunction χ σ‖ * ‖LFunction ψ σ‖ * ‖LFunction (productChar χ ψ) σ‖ := by
  have hre : 1 < (σ : ℂ).re := hσ
  let Z : DirichletCharacter ℂ 1 := 1
  rw [← LFunction_modOne_eq (χ := Z), LFunction_eq_LSeries Z hre, LFunction_eq_LSeries χ hre,
    LFunction_eq_LSeries ψ hre, LFunction_eq_LSeries _ hre]
  have hl := (((LSeries_eulerProduct Z hre).norm.mul (LSeries_eulerProduct χ hre).norm).mul
    (LSeries_eulerProduct ψ hre).norm).mul (LSeries_eulerProduct (productChar χ ψ) hre).norm
  apply ge_of_tendsto hl
  refine Eventually.of_forall fun n => ?_
  simp only [norm_prod, ← Finset.prod_mul_distrib]
  apply Finset.one_le_prod₀
  intro p hp
  have hprime := Nat.prime_of_mem_primesBelow hp
  have ha : 0 ≤ (p : ℝ) ^ (-σ) := by positivity
  have ha' : (p : ℝ) ^ (-σ) < 1 := by
    rw [Real.rpow_neg (Nat.cast_nonneg _)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by exact_mod_cast hprime.one_lt) (by linarith))
  have hZ : Z p = 1 := MulChar.one_apply (isUnit_of_subsingleton _)
  have hpow : (p : ℂ) ^ (-(σ : ℂ)) = ↑((p : ℝ) ^ (-σ)) := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast, Complex.ofReal_neg]
  rw [hZ, one_mul, hpow, productChar, cross_character (NeZero.pos q) (NeZero.pos r)]
  exact page_factor ha ha' (hχ p) (hψ p)

private def badTwist (N A K : ℕ) (x : Index) : Prop :=
  x ∈ family (cutoff N) ∧ (x.1 : ℝ) ≤ Real.log N ^ K ∧
    (N : ℝ) / Real.log N ^ A < ‖twist N x.2‖

private noncomputable def scale (N : ℕ) := Real.log (Real.log N)

private noncomputable def probe (N : ℕ) := 1 + (scale N ^ 10)⁻¹

private theorem scale_tendsto : Tendsto scale atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private theorem probe_tendsto : Tendsto (fun N => (probe N : ℂ)) atTop (nhds 1) := by
  have h : Tendsto (fun N => (scale N ^ 10)⁻¹) atTop (nhds 0) :=
    by simpa [inv_pow] using scale_tendsto.inv_tendsto_atTop.pow 10
  have h' : Tendsto probe atTop (nhds 1) := by
    change Tendsto (fun n => 1 + (scale n ^ 10)⁻¹) atTop (nhds 1)
    simpa only [add_zero] using h.const_add 1
  simpa only [Complex.ofReal_one] using h'.ofReal

private theorem probe_gt {N : ℕ} (hn : 0 < scale N) : 1 < probe N := by
  exact lt_add_of_pos_right _ (by positivity)

private theorem zeta_probe_bound : ∀ᶠ N in atTop, ‖riemannZeta (probe N)‖ ≤ 2 * scale N ^ 10 := by
  have ht : Tendsto (fun N => (probe N : ℂ)) atTop (nhdsWithin 1 {1}ᶜ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨probe_tendsto, ?_⟩
    filter_upwards [scale_tendsto.eventually (eventually_gt_atTop 0)] with N hn
    exact show (probe N : ℂ) ≠ 1 by exact_mod_cast (probe_gt hn).ne'
  have h := (riemannZeta_residue_one.comp ht).norm
  filter_upwards [h.eventually (gt_mem_nhds (by simp : ‖(1 : ℂ)‖ < 2)),
    scale_tendsto.eventually (eventually_gt_atTop 0)] with N hN hn
  change ‖((probe N : ℂ) - 1) * riemannZeta (probe N)‖ < 2 at hN
  have hsub : (probe N : ℂ) - 1 = ↑((scale N ^ 10)⁻¹) := by simp [probe]
  rw [norm_mul, hsub, Complex.norm_of_nonneg (by positivity), inv_mul_eq_div,
    div_lt_iff₀ (by positivity)] at hN
  exact hN.le

private def smallValue (N : ℕ) (x : Index) : Prop :=
  ∃ _hq : NeZero x.1, x.2.IsQuadratic ∧ ‖LFunction x.2 (probe N)‖ ≤ (scale N ^ 7)⁻¹

private theorem badTwist_log {N M A K : ℕ} {x : Index} (hN : 2 ≤ N) (hL : 1 ≤ scale N)
    (hM : M ∈ Finset.Icc N (N + 1)) (hx : badTwist M A K x) :
    Real.log x.1 ≤ K * (2 * scale N) := by
  have hx0 : 0 < x.1 := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hx.1).1).1
  have hM' := Finset.mem_Icc.mp hM
  have hlog : 0 < Real.log M := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hN' : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hle : Real.log M ≤ 2 * Real.log N := by
    have hh := log_mono_nat (show M ≤ N ^ 2 by nlinarith [hM'.2])
    simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] using hh
  have htt : Real.log (Real.log M) ≤ 2 * scale N := by
    have h := Real.log_le_log hlog hle
    rw [Real.log_mul (by norm_num) hN'.ne'] at h
    have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    unfold scale at *
    linarith
  have h := Real.log_le_log (by positivity) hx.2.1
  rw [Real.log_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_left htt (Nat.cast_nonneg K))

private theorem page_separation {t : ℝ} (ht : 2 ≤ t) :
    2 * t ^ 10 * (t ^ 7)⁻¹ * (t ^ 7)⁻¹ * t ^ 2 < 1 := by
  have ht' : 0 < t := by linarith
  calc
    _ = 2 / t ^ 2 := by field_simp
    _ < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)

private theorem page_unique {A K N M P : ℕ} {x y : Index} (hN : 2 ≤ N)
    (ht : 4 * (K : ℝ) + 4 ≤ scale N) (hz : ‖riemannZeta (probe N)‖ ≤ 2 * scale N ^ 10)
    (hM : M ∈ Finset.Icc N (N + 1)) (hP : P ∈ Finset.Icc N (N + 1))
    (hx : badTwist M A K x) (hy : badTwist P A K y)
    (hsx : smallValue N x) (hsy : smallValue N y) : x = y := by
  classical
  have ht' : 2 ≤ scale N := by linarith [Nat.cast_nonneg (α := ℝ) K]
  have ht0 : 0 < scale N := by linarith
  have hp := probe_gt ht0
  have hxlog := badTwist_log hN (by linarith) hM hx
  have hylog := badTwist_log hN (by linarith) hP hy
  have hχ : x.2.IsPrimitive := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx.1).2).2
  have hψ : y.2.IsPrimitive := (Finset.mem_filter.mp (Finset.mem_sigma.mp hy.1).2).2
  obtain ⟨hq, hxquad, hxl⟩ := hsx
  obtain ⟨hr, hyquad, hyl⟩ := hsy
  by_contra hne
  have hlow := page_euler_product x.2 y.2 hxquad hyquad hp
  have hup : ‖LFunction (productChar x.2 y.2) (probe N)‖ ≤ scale N ^ 2 := by
    refine (nonprincipal_L_bound hp (productChar_ne_one hχ hψ hne)).trans ?_
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hq.out) (by exact_mod_cast hr.out)]
    nlinarith only [ht', hxlog, hylog, mul_le_mul_of_nonneg_right ht ht0.le]
  exact (page_separation ht').not_ge (hlow.trans (mul_le_mul
    (mul_le_mul (mul_le_mul hz hxl (norm_nonneg _) (by positivity)) hyl
      (norm_nonneg _) (by positivity)) hup (norm_nonneg _) (by positivity)))

section CharacterIntegral

open MeasureTheory Asymptotics Topology

private noncomputable def periodMean {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  (∑ n ∈ Finset.range q, χ n) / q

private theorem periodMean_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖periodMean χ‖ ≤ 1 := by
  rw [periodMean, norm_div, Complex.norm_natCast, div_le_one (Nat.cast_pos.mpr (NeZero.pos q))]
  refine (norm_sum_le _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.range q) (fun i _ => χ.norm_le_one (i : ℕ))

private theorem periodMean_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    periodMean χ = 0 := by
  rw [periodMean, ← zero_div (q : ℂ)]
  congr 1
  refine Eq.trans ?_ (MulChar.sum_eq_zero_of_ne_one hχ)
  exact Finset.sum_nbij' (fun n : ℕ => (n : ZMod q)) ZMod.val
    (fun _ _ => Finset.mem_univ _) (fun x _ => Finset.mem_range.mpr x.val_lt)
    (fun _ hn => ZMod.val_natCast_of_lt (Finset.mem_range.mp hn))
    (fun _ _ => ZMod.natCast_zmod_val _) (fun _ _ => rfl)

private theorem centered_range {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℕ) :
    ‖(∑ n ∈ Finset.range T, χ n) - periodMean χ * T‖ ≤ 2 * (q : ℝ) := by
  have hq : 0 < q := NeZero.pos _
  let f : ℕ → ℂ := fun n => χ n - periodMean χ
  have hsum : ∑ n ∈ Finset.range q, f n = 0 := by
    simp only [f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      periodMean]
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hq.ne'), sub_self]
  have hloop (j r : ℕ) : ∑ n ∈ Finset.range (j * q + r), f n = ∑ n ∈ Finset.range r, f n := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul, add_right_comm, add_comm _ q, Finset.sum_range_add, hsum, zero_add]
      simpa only [f, Nat.cast_add, ZMod.natCast_self, zero_add] using ih
  have he : (∑ n ∈ Finset.range T, χ n) - periodMean χ * T = ∑ n ∈ Finset.range T, f n := by
    simp [f, Finset.sum_sub_distrib, mul_comm]
  rw [he, ← Nat.div_add_mod T q, Nat.mul_comm q, hloop]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ Finset.range (T % q), (2 : ℝ) := Finset.sum_le_sum fun n _ =>
      (norm_sub_le _ _).trans ((add_le_add (χ.norm_le_one _) (periodMean_le χ)).trans_eq
        (by norm_num))
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.mod_lt _ hq).le) (by norm_num)

private noncomputable def centeredTail {q : ℕ} (χ : DirichletCharacter ℂ q) (Y : ℕ) (t : ℝ) :=
  (∑ n ∈ Finset.Ioc Y ⌊t⌋₊, χ n) - periodMean χ * ((t : ℂ) - Y)

private theorem norm_centeredTail {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (Y : ℕ)
    {t : ℝ} (ht : Y ≤ t) : ‖centeredTail χ Y t‖ ≤ 5 * (q : ℝ) := by
  let m := ⌊t⌋₊
  have hle : Y ≤ m := Nat.le_floor ht
  have hδ : ‖periodMean χ * ((m : ℂ) - t)‖ ≤ 1 := by
    rw [norm_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    have hh : (m : ℝ) ≤ t := Nat.floor_le ((Nat.cast_nonneg Y).trans ht)
    have h' : t < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    exact (mul_le_mul (periodMean_le χ) (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul _)
  have he : centeredTail χ Y t =
      ((∑ n ∈ Finset.range (m + 1), χ n) - periodMean χ * (↑(m + 1 : ℕ) : ℂ)) -
      ((∑ n ∈ Finset.range (Y + 1), χ n) - periodMean χ * (↑(Y + 1 : ℕ) : ℂ)) +
        periodMean χ * ((m : ℂ) - t) := by
    have hsum := Finset.sum_range_add_sum_Ico (fun n : ℕ => χ n) (Nat.succ_le_succ hle)
    have heq : Finset.Ico (Y + 1) (m + 1) = Finset.Ioc Y m := by
      ext; simp only [Finset.mem_Ico, Finset.mem_Ioc]; omega
    rw [heq] at hsum
    rw [centeredTail, ← hsum]
    push_cast
    dsimp [m]
    ring
  rw [he]
  refine (norm_add_le _ _).trans (le_trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (centered_range χ _) (centered_range χ _))) hδ) ?_)
  linarith [show (1 : ℝ) ≤ q by exact_mod_cast NeZero.pos q]

private theorem measurable_centeredTail {q : ℕ} (χ : DirichletCharacter ℂ q) (Y : ℕ) :
    Measurable (centeredTail χ Y) :=
  ((measurable_of_countable (fun m : ℕ => ∑ n ∈ Finset.Ioc Y m, χ n)).comp
    measurable_id.nat_floor).sub (measurable_const.mul
      (Complex.measurable_ofReal.sub measurable_const))

private noncomputable def tailIntegral {q : ℕ} (χ : DirichletCharacter ℂ q) (Y : ℕ) (s : ℂ) :=
  ∫ t in Set.Ioi (Y : ℝ), centeredTail χ Y t * (t : ℂ) ^ (-(s + 1))

private theorem tail_majorant {q Y : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hY : 0 < Y)
    (s : ℂ) : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioi (Y : ℝ)),
      ‖centeredTail χ Y t * (t : ℂ) ^ (-(s + 1))‖ ≤ 5 * q * t ^ (-(s.re + 1)) := by
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall fun t ht => ?_
  have ht' : (Y : ℝ) < t := ht
  have ht0 : 0 < t := lt_trans (by positivity) ht'
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.neg_re, Complex.add_re,
    Complex.one_re]
  exact mul_le_mul_of_nonneg_right (norm_centeredTail χ Y ht'.le) (by positivity)

private theorem tail_integrable {q Y : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hY : 0 < Y)
    {s : ℂ} (hs : 0 < s.re) : IntegrableOn
      (fun t : ℝ => centeredTail χ Y t * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (Y : ℝ)) := by
  have h : IntegrableOn (fun t : ℝ => t ^ (-(s.re + 1))) (Set.Ioi (Y : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) (by positivity)
  exact (h.const_mul (5 * (q : ℝ))).mono'
    ((measurable_centeredTail χ Y).mul (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable
      (tail_majorant χ hY s)

private theorem norm_tailIntegral {q Y : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hY : 0 < Y)
    {s : ℂ} (hs : 0 < s.re) : ‖tailIntegral χ Y s‖ ≤ 5 * q * ((Y : ℝ) ^ (-s.re) / s.re) := by
  have h : IntegrableOn (fun t : ℝ => t ^ (-(s.re + 1))) (Set.Ioi (Y : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) (by positivity)
  refine (norm_integral_le_of_norm_le (h.const_mul (5 * (q : ℝ)))
    (tail_majorant χ hY s)).trans_eq ?_
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (by positivity),
    show -(s.re + 1) + 1 = -s.re by ring, div_neg, neg_div, neg_neg]

private theorem tailIntegral_diff {q Y : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hY : 0 < Y)
    {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ (tailIntegral χ Y) s := by
  let F := (Set.Ioi (Y : ℝ)).indicator (centeredTail χ Y)
  have hY' : (0 : ℝ) < Y := by positivity
  have hb : ∀ t, ‖F t‖ ≤ 5 * q := by
    intro t
    by_cases ht : t ∈ Set.Ioi (Y : ℝ)
    · rw [show F t = _ from Set.indicator_of_mem ht _]
      exact norm_centeredTail χ Y (le_of_lt ht)
    · simp [F, ht]
  have hf : Measurable F := (measurable_centeredTail χ Y).indicator measurableSet_Ioi
  have hloc : LocallyIntegrableOn F (Set.Ioi 0) := by
    rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
    intro k _ hk
    exact Measure.integrableOn_of_bounded hk.measure_lt_top.ne hf.aestronglyMeasurable
      (M := 5 * q) (Eventually.of_forall hb)
  have htop : F =O[atTop] fun t : ℝ => t ^ (-(0 : ℝ)) := by
    exact IsBigO.of_bound (5 * q) (Eventually.of_forall fun t => by simpa using hb t)
  have hbot : F =O[𝓝[>] (0 : ℝ)] fun t : ℝ => t ^ (-((-s).re - 1)) := by
    refine EventuallyEq.trans_isBigO ?_ (isBigO_zero _ _)
    filter_upwards [Ioo_mem_nhdsGT hY'] with t ht using
      Set.indicator_of_notMem (by simpa using ht.2.le) _
  have he : tailIntegral χ Y = fun z => mellin F (-z) := by
    funext z
    have heq (t : ℝ) : (t : ℂ) ^ (-z - 1) • F t = (Set.Ioi (Y : ℝ)).indicator
        (fun u => centeredTail χ Y u * (u : ℂ) ^ (-(z + 1))) t := by
      by_cases ht : t ∈ Set.Ioi (Y : ℝ) <;>
        simp [F, ht, smul_eq_mul, mul_comm, show -z - 1 = -(z + 1) by ring]
    rw [tailIntegral, mellin]
    simp_rw [heq]
    rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_right hY'.le]
  rw [he]
  exact (mellin_differentiableAt_of_isBigO_rpow hloc htop (by simpa using hs : (-s).re < 0)
    hbot (sub_lt_self _ one_pos)).comp s (by fun_prop)

private noncomputable def Lprefix {q : ℕ} (χ : DirichletCharacter ℂ q) (Y : ℕ) (s : ℂ) :=
  ∑ n ∈ Finset.Ioc 0 Y, χ n * (n : ℂ) ^ (-s)

private noncomputable def suffix {q : ℕ} (χ : DirichletCharacter ℂ q) (Y n : ℕ) : ℂ :=
  if Y < n then χ n else 0

private theorem L_split {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (Y : ℕ)
    {s : ℂ} (hs : 1 < s.re) :
    LFunction χ s = Lprefix χ Y s + LSeries (suffix χ Y) s := by
  have hf := DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have hg : LSeriesSummable (suffix χ Y) s := hf.congr' s (by
    filter_upwards [eventually_gt_atTop Y] with n hn
    simp [suffix, hn])
  rw [LFunction_eq_LSeries χ hs, ← sub_eq_iff_eq_add, ← LSeries_sub hf hg, LSeries,
    tsum_eq_sum (s := Finset.Ioc 0 Y)]
  · refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hn0, hnY⟩ := Finset.mem_Ioc.mp hn
    rw [LSeries.term_of_ne_zero hn0.ne', Pi.sub_apply, suffix, ite_eq_right hnY.not_gt,
      sub_zero, div_eq_mul_inv, Complex.cpow_neg]
  · intro n hn
    by_cases h0 : n = 0
    · simp [h0]
    have hnY : Y < n := by simp only [Finset.mem_Ioc] at hn; omega
    rw [LSeries.term_of_ne_zero h0, Pi.sub_apply, suffix, ite_eq_left hnY, sub_self, zero_div]

private theorem suffix_integral {q Y : ℕ} (χ : DirichletCharacter ℂ q) (hY : 0 < Y)
    {s : ℂ} (hs : 1 < s.re) : LSeries (suffix χ Y) s =
      s * ∫ t in Set.Ioi (Y : ℝ), (∑ k ∈ Finset.Ioc Y ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(s + 1)) := by
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖suffix χ Y k‖) =O[atTop]
      fun n => (n : ℝ) ^ (1 : ℝ) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    rw [Real.norm_of_nonneg (by positivity), one_mul, Real.rpow_one,
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    refine (Finset.sum_le_card_nsmul _ _ (1 : ℝ) ?_).trans (by simp)
    intro k _
    unfold suffix
    split
    · exact χ.norm_le_one _
    · simp
  have he (t : ℝ) : (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, suffix χ Y k) * (t : ℂ) ^ (-(s + 1)) =
      (Set.Ioi (Y : ℝ)).indicator
        (fun u : ℝ => (∑ k ∈ Finset.Ioc Y ⌊u⌋₊, χ k) * (u : ℂ) ^ (-(s + 1))) t := by
    simp only [suffix, ← Finset.sum_filter]
    have hset : (Finset.Icc 1 ⌊t⌋₊).filter (fun k => Y < k) = Finset.Ioc Y ⌊t⌋₊ := by
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [hset]
    by_cases ht : t ∈ Set.Ioi (Y : ℝ)
    · rw [Set.indicator_of_mem ht]
    · have ht' : t ≤ Y := le_of_not_gt ht
      have hle : ⌊t⌋₊ ≤ Y := Nat.floor_le_of_le ht'
      rw [Set.indicator_of_notMem ht, Finset.Ioc_eq_empty_of_le hle, Finset.sum_empty, zero_mul]
  rw [LSeries_eq_mul_integral' _ zero_le_one (by simpa using hs) hO]
  simp_rw [he]
  rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi,
    max_eq_right (show (1 : ℝ) ≤ Y by exact_mod_cast hY)]

private theorem integral_linear {Y : ℕ} (hY : 0 < Y) {s : ℂ} (hs : 1 < s.re) (a : ℂ) :
    s * (∫ t in Set.Ioi (Y : ℝ), a * ((t : ℂ) ^ (-s) - Y * (t : ℂ) ^ (-(s + 1)))) =
      a * (Y : ℂ) ^ (1 - s) / (s - 1) := by
  have hY' : (0 : ℝ) < Y := by positivity
  have hs0 : 0 < s.re := by linarith
  have hs1 : s - 1 ≠ 0 := by intro he; have := congrArg Complex.re he; simp at this; linarith
  have hsn : s ≠ 0 := by rintro rfl; norm_num at hs
  have hi : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Set.Ioi (Y : ℝ)) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) hY'
  have hj : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) (Set.Ioi (Y : ℝ)) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) hY'
  rw [integral_const_mul, integral_sub hi (hj.const_mul _), integral_const_mul,
    integral_Ioi_cpow_of_lt (by simp; linarith) hY',
    integral_Ioi_cpow_of_lt (by simp; linarith) hY', Complex.ofReal_natCast,
    show -s + 1 = 1 - s by ring, show -(s + 1) + 1 = -s by ring,
    show (Y : ℂ) ^ (1 - s) = Y * (Y : ℂ) ^ (-s) by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ (by exact_mod_cast hY.ne'), Complex.cpow_one],
    show 1 - s = -(s - 1) by ring]
  field_simp
  ring

private theorem L_cut {q Y : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hY : 0 < Y)
    {s : ℂ} (hs : 1 < s.re) : LFunction χ s = Lprefix χ Y s + s * tailIntegral χ Y s +
      periodMean χ * (Y : ℂ) ^ (1 - s) / (s - 1) := by
  rw [L_split χ Y hs, suffix_integral χ hY hs, add_assoc, ← integral_linear hY hs,
    ← mul_add, tailIntegral]
  congr 2
  have hY' : (0 : ℝ) < Y := by positivity
  have hi : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Set.Ioi (Y : ℝ)) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) hY'
  have hj : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) (Set.Ioi (Y : ℝ)) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) hY'
  have hk : IntegrableOn (fun t : ℝ => periodMean χ *
      ((t : ℂ) ^ (-s) - Y * (t : ℂ) ^ (-(s + 1)))) (Set.Ioi (Y : ℝ)) :=
    (hi.sub (hj.const_mul (Y : ℂ))).const_mul (periodMean χ)
  rw [← integral_add (tail_integrable χ hY (zero_lt_one.trans hs)) hk]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < t := hY'.trans ht
  have hp : (t : ℂ) ^ (-s) = (t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
    rw [show -s = (1 : ℂ) + -(s + 1) by ring,
      Complex.cpow_add _ _ (by exact_mod_cast ht0.ne'), Complex.cpow_one]
  rw [centeredTail, hp]
  ring

private theorem L_cut_nonprincipal {q Y : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hne : χ ≠ 1) (hY : 0 < Y) {s : ℂ} (hs : 0 < s.re) :
    LFunction χ s = Lprefix χ Y s + s * tailIntegral χ Y s := by
  let U := {z : ℂ | 0 < z.re}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hf : AnalyticOnNhd ℂ (LFunction χ) U :=
    (differentiable_LFunction hne).differentiableOn.analyticOnNhd ho
  have hg : AnalyticOnNhd ℂ (fun z => Lprefix χ Y z + z * tailIntegral χ Y z) U := by
    refine DifferentiableOn.analyticOnNhd ?_ ho
    intro z hz
    have hh : DifferentiableAt ℂ (Lprefix χ Y) z := by
      unfold Lprefix
      refine DifferentiableAt.fun_sum fun n hn => ?_
      have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (Finset.mem_Ioc.mp hn).1.ne'
      fun_prop (disch := exact Or.inl hn0)
    exact (hh.add (differentiableAt_id.mul (tailIntegral_diff χ hY hz))).differentiableWithinAt
  have hev : LFunction χ =ᶠ[nhds (2 : ℂ)] fun z => Lprefix χ Y z + z * tailIntegral χ Y z := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by simp)] with z hz
    rw [L_cut χ hY hz, periodMean_zero hne, zero_mul, zero_div, add_zero]
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_halfSpace_re_gt 0).isPreconnected
    (by simp [U] : (2 : ℂ) ∈ U) hev hs

private theorem near_line_rpow {s : ℂ} {L : ℝ} {n : ℕ} (hL : 2 ≤ L)
    (hs : 1 - 1 / L ≤ s.re) (hn : 0 < n) (hlog : Real.log n ≤ L) :
    (n : ℝ) ^ (1 - s.re) ≤ 3 := by
  have hL0 : 0 < L := by linarith
  have hm : 1 - s.re ≤ 1 / L := by linarith
  rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < n)]
  calc
    _ ≤ Real.exp (L * (1 / L)) := Real.exp_le_exp.mpr
      (le_trans (mul_le_mul_of_nonneg_left hm (Real.log_natCast_nonneg n))
        (mul_le_mul_of_nonneg_right hlog (by positivity)))
    _ ≤ 3 := by rw [mul_div_cancel₀ _ hL0.ne']; linarith [Real.exp_one_lt_d9]

private theorem near_line_neg_rpow {s : ℂ} {L : ℝ} {n : ℕ} (hL : 2 ≤ L)
    (hs : 1 - 1 / L ≤ s.re) (hn : 0 < n) (hlog : Real.log n ≤ L) :
    (n : ℝ) ^ (-s.re) ≤ 3 / (n : ℝ) := by
  have h := near_line_rpow hL hs hn hlog
  rw [sub_eq_add_neg, Real.rpow_add (by positivity : (0 : ℝ) < n), Real.rpow_one] at h
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact h

private theorem Lprefix_bound {q Y : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} {L : ℝ}
    (hL : 2 ≤ L) (hs : 1 - 1 / L ≤ s.re) (hlog : Real.log Y ≤ L) :
    ‖Lprefix χ Y s‖ ≤ 3 * (1 + L) := by
  have hh : (∑ n ∈ Finset.Ioc 0 Y, 1 / (n : ℝ)) ≤ 1 + Real.log Y := by
    have hset : Finset.Ioc 0 Y = Finset.Icc 1 Y := by ext; simp; omega
    rw [hset]
    simpa using MetaMathlibExt.DirichletPolynomial.sum_divisor_pow_div_le 0 Y
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hh.trans (add_le_add_right hlog 1))
    (by norm_num : (0 : ℝ) ≤ 3))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  obtain ⟨hn0, hnY⟩ := Finset.mem_Ioc.mp hn
  rw [norm_mul, ← Complex.ofReal_natCast n, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
    Complex.neg_re, ← mul_div_assoc, mul_one]
  exact (mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)).trans
    (near_line_neg_rpow hL hs hn0 ((log_mono_nat hnY).trans hlog))

private theorem near_line_re {s : ℂ} {L : ℝ} (hL : 2 ≤ L) (hs : 1 - 1 / L ≤ s.re) :
    1 / 2 ≤ s.re := by
  have h : 1 / L ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hL
  linarith

private theorem cut_regular_bound {q Y : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} {L : ℝ} (hL : 2 ≤ L) (hs : 1 - 1 / L ≤ s.re) (hY : 0 < Y)
    (hy : ‖s‖ * q ≤ Y) (hlog : Real.log Y ≤ L) :
    ‖Lprefix χ Y s + s * tailIntegral χ Y s‖ ≤ 40 * L := by
  have hs' := near_line_re hL hs
  have hs0 : 0 < s.re := by linarith
  have herr : ‖s * tailIntegral χ Y s‖ ≤ 30 := by
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (norm_tailIntegral χ hY hs0) (norm_nonneg s)).trans ?_
    calc
      _ ≤ ‖s‖ * (5 * q * (3 / (Y : ℝ) / (1 / 2))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (div_le_div₀ (by positivity) (near_line_neg_rpow hL hs hY hlog) (by norm_num) hs')
            (by positivity)) (norm_nonneg s)
      _ = (‖s‖ * q) * 30 / Y := by ring
      _ ≤ 30 := by rw [div_le_iff₀ (by positivity)]; linarith
  exact (norm_add_le _ _).trans ((add_le_add (Lprefix_bound χ hL hs hlog) herr).trans
    (by linarith))

private theorem cut_full_bound {q Y : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} {L : ℝ} (hL : 2 ≤ L) (hs : 1 < s.re) (hY : 0 < Y)
    (hy : ‖s‖ * q ≤ Y) (hlog : Real.log Y ≤ L) :
    ‖LFunction χ s‖ ≤ 40 * L + 3 / ‖s - 1‖ := by
  have hL0 : 0 < L := by linarith
  have hs' : 1 - 1 / L ≤ s.re := (sub_le_self _ (by positivity)).trans hs.le
  rw [L_cut χ hY hs]
  refine (norm_add_le _ _).trans (add_le_add (cut_regular_bound χ hL hs' hY hy hlog) ?_)
  rw [norm_div, norm_mul, ← Complex.ofReal_natCast Y,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.sub_re, Complex.one_re]
  exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left (by positivity)
    (periodMean_le χ)).trans (near_line_rpow hL hs' hY hlog)) (norm_nonneg _)

private theorem cut_deriv_bound {q Y : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hne : χ ≠ 1) {s : ℂ} {L : ℝ} (hL : 2 ≤ L) (hs : 1 - 1 / (2 * L) ≤ s.re)
    (hY : 0 < Y) (hy : (‖s‖ + 1) * q ≤ Y) (hlog : Real.log Y ≤ L) :
    ‖deriv (LFunction χ) s‖ ≤ 80 * L ^ 2 := by
  have hL0 : 0 < L := by linarith
  have hr : 0 < 1 / (2 * L) := by positivity
  have hdiff : DiffContOnCl ℂ (LFunction χ) (Metric.ball s (1 / (2 * L))) :=
    (differentiable_LFunction hne).differentiableOn.diffContOnCl
  have hb : ∀ z ∈ Metric.sphere s (1 / (2 * L)), ‖LFunction χ z‖ ≤ 40 * L := by
    intro z hz
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    have hnear : 1 - 1 / L ≤ z.re := by
      have h := (Complex.abs_re_le_norm (z - s)).trans hz.le
      rw [Complex.sub_re] at h
      rw [show (1 : ℝ) / L = 2 * (1 / (2 * L)) by ring]
      linarith [(abs_le.mp h).1]
    have hnorm : ‖z‖ ≤ ‖s‖ + 1 := by
      have hu : 1 / (2 * L) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      linarith [norm_le_norm_sub_add z s]
    have hz0 : 0 < z.re := lt_of_lt_of_le (by norm_num) (near_line_re hL hnear)
    rw [L_cut_nonprincipal hne hY hz0]
    exact cut_regular_bound χ hL hnear hY
      ((mul_le_mul_of_nonneg_right hnorm (Nat.cast_nonneg q)).trans hy) hlog
  exact (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdiff hb).trans_eq
    (by rw [div_div_eq_mul_div]; ring)

private theorem line_comparison {q Y : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hne : χ ≠ 1) {s z : ℂ} {L : ℝ} (hL : 2 ≤ L)
    (hs : 1 - 1 / (2 * L) ≤ s.re) (hz : 1 - 1 / (2 * L) ≤ z.re)
    (hd : ‖z - s‖ ≤ 1) (hY : 0 < Y) (hy : (‖s‖ + 2) * q ≤ Y) (hlog : Real.log Y ≤ L) :
    ‖LFunction χ z‖ ≤ ‖LFunction χ s‖ + 80 * L ^ 2 * ‖z - s‖ := by
  let S := {w : ℂ | 1 - 1 / (2 * L) ≤ w.re} ∩ Metric.closedBall s 1
  have hconv : Convex ℝ S := (convex_halfSpace_re_ge _).inter (convex_closedBall _ _)
  have hder : ∀ w ∈ S, ‖deriv (LFunction χ) w‖ ≤ 80 * L ^ 2 := by
    intro w hw
    have hdw := Metric.mem_closedBall.mp hw.2
    rw [dist_eq_norm] at hdw
    apply cut_deriv_bound hne hL hw.1 hY _ hlog
    exact (mul_le_mul_of_nonneg_right (by linarith [norm_le_norm_sub_add w s] :
      ‖w‖ + 1 ≤ ‖s‖ + 2) (Nat.cast_nonneg q)).trans hy
  have hdif := Convex.norm_image_sub_le_of_norm_deriv_le (fun w _ => differentiable_LFunction hne w)
    hder hconv ⟨hs, Metric.mem_closedBall_self zero_le_one⟩
      ⟨hz, Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])⟩
  linarith only [norm_le_norm_sub_add (LFunction χ z) (LFunction χ s), hdif]

private noncomputable def shiftPoint (d y : ℝ) : ℂ := 1 + (d : ℂ) + Complex.I * y

private theorem shiftPoint_parts (d y : ℝ) :
    (shiftPoint d y).re = 1 + d ∧ (shiftPoint d y).im = y := by simp [shiftPoint]

private theorem shiftPoint_norm {d y : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) :
    ‖shiftPoint d y‖ ≤ 2 + |y| := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [(shiftPoint_parts d y).1, (shiftPoint_parts d y).2, abs_of_nonneg (by positivity)]
  linarith

private theorem product_bound_larger {q Y : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    {t L y : ℝ} (ht : 100 ≤ t) (hL : 2 ≤ L) (hl : 40 * L ≤ t ^ 3)
    (hY : 0 < Y) (hy : (4 + 2 * |y|) * q ≤ Y) (hlog : Real.log Y ≤ L)
    (hcase : ¬χ.IsQuadratic ∨ (t ^ 10)⁻¹ ≤ |y|) :
    ‖LFunction (χ ^ 2) (shiftPoint ((t ^ 64)⁻¹) (2 * y))‖ ≤ t ^ 11 := by
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  let d := (t ^ 64)⁻¹
  let z := shiftPoint d (2 * y)
  have hd : 0 < d := by unfold d; positivity
  have hd1 : d ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ ht1)
  have hz : 1 < z.re := by unfold z; rw [(shiftPoint_parts _ _).1]; linarith
  have hzq : ‖z‖ * q ≤ Y := by
    refine (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg q)).trans hy
    have hu := shiftPoint_norm (y := 2 * y) hd.le hd1
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hu
    exact hu.trans (by linarith)
  have ht3 : t ^ 3 ≤ t ^ 10 := pow_le_pow_right₀ ht1 (by decide)
  rcases hcase with h | h
  · have hc : χ ^ 2 ≠ 1 := mt MulChar.isQuadratic_iff_sq_eq_one.mpr h
    rw [L_cut_nonprincipal hc hY (zero_lt_one.trans hz)]
    have hL0 : 0 < L := by linarith
    exact (cut_regular_bound _ hL ((sub_le_self _ (by positivity)).trans hz.le) hY hzq hlog).trans
      (hl.trans (pow_le_pow_right₀ ht1 (by decide)))
  · have hzn : (t ^ 10)⁻¹ ≤ ‖z - 1‖ := by
      refine le_trans ?_ (Complex.abs_im_le_norm (z - 1))
      rw [Complex.sub_im, Complex.one_im, sub_zero, (shiftPoint_parts _ _).2, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_nonneg y]
    have h3 : 3 / ‖z - 1‖ ≤ 3 * t ^ 10 := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left ((inv_anti₀ (by positivity) hzn).trans_eq (inv_inv _))
        (by norm_num)
    refine (cut_full_bound _ hL hz hY hzq hlog).trans ?_
    rw [pow_succ t 10]
    linarith only [hl, ht3, h3, show 0 ≤ t ^ 10 by positivity,
      mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ t ^ 10)]

private theorem product_bound_trivial {q Y : ℕ} [NeZero q] {t L : ℝ} (ht : 100 ≤ t)
    (hL : 2 ≤ L) (hl : 40 * L ≤ t ^ 3) (hY : 0 < Y) (hy : 2 * (q : ℝ) ≤ Y)
    (hlog : Real.log Y ≤ L) :
    ‖LFunctionTrivChar q (1 + (((t ^ 64)⁻¹ : ℝ) : ℂ))‖ ≤ t ^ 65 := by
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  let d := (t ^ 64)⁻¹
  have hd : 0 < d := by unfold d; positivity
  have hd1 : d ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ ht1)
  have hz : 1 < (1 + (d : ℂ)).re := by simp [hd]
  have hzq : ‖1 + (d : ℂ)‖ * q ≤ Y := by
    refine (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg q)).trans hy
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_of_nonneg (by positivity)]
    linarith
  refine (cut_full_bound (1 : DirichletCharacter ℂ q) hL hz hY hzq hlog).trans ?_
  rw [add_sub_cancel_left, Complex.norm_of_nonneg hd.le, show d = _ from rfl,
    div_inv_eq_mul, pow_succ t 64]
  linarith only [hl, pow_le_pow_right₀ ht1 (show 3 ≤ 64 by decide), sq_nonneg (t ^ 32),
    mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ t ^ 64)]

private theorem fourth_lower {t a b c : ℝ} (ht : 100 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : 1 ≤ a ^ 3 * b ^ 4 * c) (ha' : a ≤ t ^ 65) (hc : c ≤ t ^ 11) : (t ^ 52)⁻¹ ≤ b := by
  have ht0 : 0 < t := by linarith
  by_contra! hlt
  have hu : 1 ≤ (t ^ 65) ^ 3 * ((t ^ 52)⁻¹) ^ 4 * t ^ 11 := by
    refine h.trans (le_trans (mul_le_mul_of_nonneg_left hc (by positivity)) ?_)
    gcongr
  have he : (t ^ 65) ^ 3 * ((t ^ 52)⁻¹) ^ 4 * t ^ 11 = 1 / t ^ 2 := by field_simp
  rw [he] at hu
  exact (not_lt.mpr hu) ((div_lt_one (by positivity)).mpr (by nlinarith))

private theorem away_lower {q Y : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    {t L y : ℝ} (ht : 100 ≤ t) (hL : 2 ≤ L) (hl : 40 * L ≤ t ^ 3)
    (hY : 0 < Y) (hy : (4 + 2 * |y|) * q ≤ Y) (hlog : Real.log Y ≤ L)
    (hcase : ¬χ.IsQuadratic ∨ (t ^ 10)⁻¹ ≤ |y|) :
    (t ^ 52)⁻¹ ≤ ‖LFunction χ (shiftPoint ((t ^ 64)⁻¹) y)‖ := by
  have ht0 : 0 < t := by linarith
  have hp := DirichletCharacter.norm_LFunction_product_ge_one χ
    (by positivity : 0 < (t ^ 64)⁻¹) y
  rw [norm_mul, norm_mul, norm_pow, norm_pow] at hp
  have hy' : 2 * (q : ℝ) ≤ Y := (mul_le_mul_of_nonneg_right
    (by linarith [abs_nonneg y] : (2 : ℝ) ≤ 4 + 2 * |y|) (Nat.cast_nonneg q)).trans hy
  have he : shiftPoint ((t ^ 64)⁻¹) (2 * y) =
      1 + (((t ^ 64)⁻¹ : ℝ) : ℂ) + 2 * Complex.I * y := by
    rw [shiftPoint, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
  have hu := product_bound_larger ht hL hl hY hy hlog hcase
  rw [he] at hu
  exact fourth_lower ht (norm_nonneg _) (norm_nonneg _) hp
    (product_bound_trivial ht hL hl hY hy' hlog) hu

private theorem shift_distance (s : ℂ) (x y : ℝ) :
    ‖shiftPoint x y - s‖ ≤ |1 + x - s.re| + |y - s.im| := by
  simpa only [Complex.sub_re, Complex.sub_im, (shiftPoint_parts x y).1,
    (shiftPoint_parts x y).2] using Complex.norm_le_abs_re_add_abs_im (shiftPoint x y - s)

private theorem strip_lower {q Y : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1)
    {s : ℂ} {t L : ℝ} (ht : 100 ≤ t) (hL : 2 ≤ L) (hl : 1000 * L ^ 2 ≤ t ^ 3)
    (hY : 0 < Y) (hy : (4 + 2 * |s.im|) * q ≤ Y) (hlog : Real.log Y ≤ L)
    (hstrip : |s.re - 1| ≤ (t ^ 64)⁻¹)
    (hex : χ.IsQuadratic → (t ^ 7)⁻¹ < ‖LFunction χ (shiftPoint ((t ^ 10)⁻¹) 0)‖) :
    (t ^ 53)⁻¹ ≤ ‖LFunction χ s‖ := by
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hL0 : 0 < L := by linarith
  have hdist : (t ^ 64)⁻¹ ≤ (t ^ 10)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ ht1 (by decide))
  have h10 : (t ^ 10)⁻¹ ≤ 1 / 100 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (ht.trans (le_self_pow₀ ht1 (by decide)))
  have hreal : 1 - 1 / (2 * L) ≤ s.re := by
    have h : (t ^ 64)⁻¹ ≤ 1 / (2 * L) := by
      rw [one_div]
      exact inv_anti₀ (by positivity) (le_trans (by nlinarith : 2 * L ≤ t ^ 3)
        (pow_le_pow_right₀ ht1 (by decide)))
    linarith [(abs_le.mp hstrip).1]
  have hy' : (‖s‖ + 2) * q ≤ Y := by
    refine (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg q)).trans hy
    have hsr : |s.re| ≤ 2 := abs_le.mpr (by constructor <;> linarith [(abs_le.mp hstrip).1,
      (abs_le.mp hstrip).2])
    linarith [Complex.norm_le_abs_re_add_abs_im s, abs_nonneg s.im]
  have hcomp (d y : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1 / 100)
      (hδ : (t ^ 64)⁻¹ ≤ d) (hη : |y - s.im| ≤ d) :
      ‖LFunction χ (shiftPoint d y)‖ ≤ ‖LFunction χ s‖ + t ^ 3 / 2 * d := by
    have hsmall : ‖shiftPoint d y - s‖ ≤ 3 * d := by
      refine (shift_distance s _ _).trans ?_
      have h := abs_le.mpr (show -(2 * d) ≤ 1 + d - s.re ∧ 1 + d - s.re ≤ 2 * d by
        constructor <;> linarith [(abs_le.mp hstrip).1, (abs_le.mp hstrip).2])
      linarith
    have hz : 1 - 1 / (2 * L) ≤ (shiftPoint d y).re := by
      rw [(shiftPoint_parts d y).1]
      exact (sub_le_self _ (by positivity)).trans (le_add_of_nonneg_right hd)
    refine (line_comparison hne hL hreal hz (hsmall.trans (by linarith)) hY hy' hlog).trans ?_
    refine add_le_add_right ((mul_le_mul_of_nonneg_left hsmall
      (by positivity : 0 ≤ 80 * L ^ 2)).trans ?_) _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg L]) hd
  by_cases hcase : ¬χ.IsQuadratic ∨ (t ^ 10)⁻¹ ≤ |s.im|
  · have hc := hcomp _ s.im (by positivity) (hdist.trans h10) le_rfl
      (by rw [sub_self, abs_zero]; positivity)
    have ha := away_lower ht hL (by nlinarith) hY hy hlog hcase
    have hf : t ^ 3 / 2 * (t ^ 64)⁻¹ ≤ (t ^ 52)⁻¹ / 2 := by
      rw [show t ^ 3 / 2 * (t ^ 64)⁻¹ = (t ^ 61)⁻¹ / 2 by field_simp]
      exact div_le_div_of_nonneg_right
        (inv_anti₀ (by positivity) (pow_le_pow_right₀ ht1 (by decide))) (by norm_num)
    have he : (t ^ 53)⁻¹ ≤ (t ^ 52)⁻¹ / 2 := by
      rw [pow_succ t 52, mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) (by linarith)) (by positivity)
    linarith only [he, hf, ha, hc]
  · push Not at hcase
    have hc := hcomp _ 0 (by positivity) h10 hdist (by simpa using hcase.2.le)
    have he : (t ^ 53)⁻¹ ≤ (t ^ 7)⁻¹ / 2 := by
      rw [show 53 = 7 + 46 from rfl, pow_add, mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num)
        (le_trans (by linarith : 2 ≤ t) (le_self_pow₀ ht1 (by decide)))) (by positivity)
    rw [show t ^ 3 / 2 * (t ^ 10)⁻¹ = (t ^ 7)⁻¹ / 2 by field_simp] at hc
    linarith only [hex hcase.1, he, hc]

end CharacterIntegral

section Perron

open ArithmeticFunction MeasureTheory PerronKernel

private noncomputable def pivot (m : ℕ) : ℝ := m + 1 / 2

private noncomputable def zetaMass (c : ℝ) (n : ℕ) := vonMangoldt n / (n : ℝ) ^ c

private theorem zetaMass_sum {c : ℝ} (hc : 1 < c) :
    HasSum (zetaMass c) (-deriv riemannZeta c / riemannZeta c).re := by
  have hs : 1 < (c : ℂ).re := hc
  have h := Complex.hasSum_re (LSeriesSummable_vonMangoldt hs).hasSum
  rw [← LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  refine h.congr_fun fun n => ?_
  by_cases hn : n = 0
  · simp [hn, zetaMass]
  · rw [LSeries.term_of_ne_zero hn, ← Complex.ofReal_natCast,
      ← Complex.ofReal_cpow (Nat.cast_nonneg _), ← Complex.ofReal_div, Complex.ofReal_re]
    rfl

private theorem zetaMass_nonneg (c : ℝ) (n : ℕ) : 0 ≤ zetaMass c n :=
  div_nonneg vonMangoldt_nonneg (by positivity)

private theorem zetaMass_partial {c B : ℝ} (hc : 1 < c)
    (hB : ‖deriv riemannZeta c / riemannZeta c‖ ≤ B) (s : Finset ℕ) :
    ∑ n ∈ s, zetaMass c n ≤ B := by
  have hh := zetaMass_sum hc
  refine (hh.summable.sum_le_tsum s (fun n _ => zetaMass_nonneg c n)).trans ?_
  rw [hh.tsum_eq]
  exact (Complex.re_le_norm _).trans (by rwa [neg_div, norm_neg])

private noncomputable def distanceIndex (m n : ℕ) := if n ≤ m then m + 1 - n else n - m

private theorem pivot_lower {m n : ℕ} (hn : n ≤ m) : (n : ℝ) < pivot m := by
  unfold pivot
  linarith [show (n : ℝ) ≤ m by exact_mod_cast hn]

private theorem pivot_upper {m n : ℕ} (hn : m < n) : pivot m < n := by
  unfold pivot
  linarith [show (m : ℝ) + 1 ≤ n by exact_mod_cast hn]

private theorem dist_inv_le {m n : ℕ} : (1 : ℝ) / |pivot m - n| ≤ 2 / distanceIndex m n := by
  by_cases hn : n ≤ m
  · rw [abs_of_pos (sub_pos.mpr (pivot_lower hn)), distanceIndex, ite_eq_left hn,
      div_le_div_iff₀ (sub_pos.mpr (pivot_lower hn)) (Nat.cast_pos.mpr (by omega)),
      Nat.cast_sub (by omega : n ≤ m + 1), Nat.cast_add, Nat.cast_one, pivot]
    linarith [show (n : ℝ) ≤ m by exact_mod_cast hn]
  · rw [abs_of_neg (sub_neg.mpr (pivot_upper (not_le.mp hn))), distanceIndex, ite_eq_right hn,
      div_le_div_iff₀ (neg_pos.mpr (sub_neg.mpr (pivot_upper (not_le.mp hn))))
        (Nat.cast_pos.mpr (by omega)), Nat.cast_sub (by omega : m ≤ n), pivot]
    linarith [show (m : ℝ) + 1 ≤ n by exact_mod_cast (not_le.mp hn)]

private theorem log_distance_bound {m n : ℕ} (hn : 0 < n) :
    1 / (n : ℝ) / |Real.log (pivot m / n)| ≤ 1 / (n : ℝ) + 2 / distanceIndex m n := by
  have hx : 0 < pivot m := by unfold pivot; positivity
  have hn' : (0 : ℝ) < n := by positivity
  refine le_trans ?_ (add_le_add_right (dist_inv_le (m := m) (n := n)) (1 / (n : ℝ)))
  rcases le_or_gt n m with h | h
  · have hp := sub_pos.mpr (pivot_lower h)
    have hlo : (pivot m - n) / pivot m ≤ |Real.log (pivot m / n)| := by
      rw [sub_div, div_self hx.ne', ← inv_div]
      exact (Real.one_sub_inv_le_log_of_pos (div_pos hx hn')).trans (le_abs_self _)
    rw [abs_of_pos hp]
    refine (div_le_div_of_nonneg_left (by positivity) (div_pos hp hx) hlo).trans_eq ?_
    field_simp
    ring
  · have hp := sub_pos.mpr (pivot_upper h)
    have hlo : ((n : ℝ) - pivot m) / n ≤ |Real.log (pivot m / n)| := by
      rw [sub_div, div_self hn'.ne']
      have := Real.log_le_sub_one_of_pos (div_pos hx hn')
      linarith [neg_le_abs (Real.log (pivot m / n))]
    rw [abs_sub_comm, abs_of_pos hp]
    refine (div_le_div_of_nonneg_left (by positivity) (div_pos hp hn') hlo).trans ?_
    rw [div_div_div_cancel_right₀ hn'.ne']
    exact le_add_of_nonneg_left (by positivity)

private theorem distance_harmonic (m : ℕ) :
    ∑ n ∈ Finset.Icc 1 (2 * m + 1), (1 : ℝ) / distanceIndex m n ≤
      2 * (1 + Real.log (↑(2 * m + 1 : ℕ))) := by
  let S := Finset.Icc 1 (2 * m + 1)
  have hh : (∑ n ∈ S, 1 / (n : ℝ)) ≤ 1 + Real.log (↑(2 * m + 1 : ℕ)) := by
    simpa [S] using MetaMathlibExt.DirichletPolynomial.sum_divisor_pow_div_le 0 (2 * m + 1)
  have hsub (s : Finset ℕ) (hs : s ⊆ S) (hinj : Set.InjOn (distanceIndex m) s) :
      ∑ n ∈ s, (1 : ℝ) / distanceIndex m n ≤ 1 + Real.log (↑(2 * m + 1 : ℕ)) := by
    refine le_trans ?_ hh
    rw [← Finset.sum_image (f := fun n : ℕ => 1 / (n : ℝ)) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro n hn
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
    have := Finset.mem_Icc.mp (hs ha)
    rw [Finset.mem_Icc, distanceIndex]
    split <;> omega
  rw [← Finset.sum_filter_add_sum_filter_not S (fun n => n ≤ m), two_mul]
  refine add_le_add (hsub _ (Finset.filter_subset _ _) ?_) (hsub _ (Finset.filter_subset _ _) ?_)
  · intro a ha b hb hab
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2
    simp only [distanceIndex, h1, h2, ite_true] at hab
    omega
  · intro a ha b hb hab
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2
    simp only [distanceIndex, h1, h2, ite_false] at hab
    omega

private theorem log_error_sum {m : ℕ} {c B : ℝ} (hc : 1 < c)
    (hB : ‖deriv riemannZeta c / riemannZeta c‖ ≤ B) (s : Finset ℕ) (hs : ∀ n ∈ s, 0 < n) :
    ∑ n ∈ s, zetaMass c n / |Real.log (pivot m / n)| ≤
      2 * B + 5 * (1 + Real.log (↑(2 * m + 1 : ℕ))) ^ 2 := by
  let U := 2 * m + 1
  let L := 1 + Real.log U
  have hl := Real.log_natCast_nonneg U
  have hL : 0 ≤ L := by unfold L; positivity
  rw [← Finset.sum_filter_add_sum_filter_not s (fun n => U < n)]
  refine add_le_add ?_ ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (zetaMass_partial hc hB
      (s.filter fun n => U < n)) (by norm_num : (0 : ℝ) ≤ 2))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn0 := hs n (Finset.mem_filter.mp hn).1
    have hnu : (U : ℝ) ≤ n := by exact_mod_cast (Finset.mem_filter.mp hn).2.le
    have hv : pivot m / n ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      unfold U at hnu
      push_cast at hnu
      unfold pivot
      linarith
    have hh : 1 / 2 ≤ |Real.log (pivot m / n)| := by
      have hx : 0 < pivot m / n := by unfold pivot; positivity
      linarith [Real.log_le_sub_one_of_pos hx, neg_le_abs (Real.log (pivot m / n))]
    exact (div_le_div_of_nonneg_left (zetaMass_nonneg _ _) (by norm_num) hh).trans_eq (by ring)
  · have hh : (∑ n ∈ Finset.Icc 1 U, 1 / (n : ℝ)) ≤ L := by
      simpa [L] using MetaMathlibExt.DirichletPolynomial.sum_divisor_pow_div_le 0 U
    have hd : (∑ n ∈ Finset.Icc 1 U, (1 : ℝ) / distanceIndex m n) ≤ 2 * L :=
      distance_harmonic m
    calc
      _ ≤ ∑ n ∈ Finset.Icc 1 U, zetaMass c n / |Real.log (pivot m / n)| := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => div_nonneg
          (zetaMass_nonneg _ _) (abs_nonneg _))
        intro n hn
        obtain ⟨hns, hnu⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_Icc.mpr ⟨hs _ hns, not_lt.mp hnu⟩
      _ ≤ ∑ n ∈ Finset.Icc 1 U, L * (1 / (n : ℝ) + 2 * (1 / (distanceIndex m n : ℝ))) := by
        refine Finset.sum_le_sum fun n hn => ?_
        obtain ⟨hn0, hnU⟩ := Finset.mem_Icc.mp hn
        have hpn : (n : ℝ) ≤ (n : ℝ) ^ c := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn0 : (1 : ℝ) ≤ n) hc.le
        have hv : vonMangoldt n ≤ L := vonMangoldt_le_log.trans
          ((log_mono_nat hnU).trans (le_add_of_nonneg_left zero_le_one))
        have hz : zetaMass c n ≤ L * (1 / (n : ℝ)) := by
          rw [zetaMass, ← mul_div_assoc, mul_one]
          exact div_le_div₀ hL hv (by positivity) hpn
        rw [← mul_div_assoc 2, mul_one]
        refine (div_le_div_of_nonneg_right hz (abs_nonneg _)).trans ?_
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (log_distance_bound hn0) hL
      _ ≤ 5 * L ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (add_le_add hh
          (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 2))) hL).trans_eq (by ring)

private noncomputable def coeffL (x : Index) : ℕ → ℂ :=
  (fun n : ℕ => x.2 n) * (fun n : ℕ => (vonMangoldt n : ℂ))

private noncomputable def logSlope (x : Index) [NeZero x.1] (s : ℂ) :=
  -deriv (LFunction x.2) s / LFunction x.2 s

private noncomputable def perronFn (x : Index) [NeZero x.1] (y : ℝ) (s : ℂ) :=
  (y : ℂ) ^ s / s * logSlope x s

private noncomputable def perronLine (x : Index) [NeZero x.1] (y c T : ℝ) :=
  (1 / (2 * Real.pi) : ℂ) * ∫ u : ℝ in (-T)..T, perronFn x y (c + u * Complex.I)

private noncomputable def perronTerm (x : Index) (y c : ℝ) (n : ℕ) (u : ℝ) :=
  spun x vonMangoldt n * (((y / n : ℝ) : ℂ) ^ ((c : ℂ) + u * Complex.I) /
    ((c : ℂ) + u * Complex.I))

private theorem perronTerm_eq (x : Index) {y : ℝ} (hy : 0 < y) (c u : ℝ) (n : ℕ) :
    perronTerm x y c n u = (y : ℂ) ^ ((c : ℂ) + u * Complex.I) / ((c : ℂ) + u * Complex.I) *
      LSeries.term (coeffL x) ((c : ℂ) + u * Complex.I) n := by
  by_cases hn : n = 0
  · simp [hn, perronTerm]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hpow (z : ℂ) : ((y / n : ℝ) : ℂ) ^ z = (y : ℂ) ^ z / (n : ℂ) ^ z := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (div_pos hy hn').ne'),
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'),
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hn), ← Complex.ofReal_log (div_pos hy hn').le,
      Real.log_div hy.ne' hn'.ne', Complex.ofReal_sub, Complex.ofReal_log hy.le,
      Complex.ofReal_log hn'.le, Complex.ofReal_natCast, sub_mul, Complex.exp_sub]
  rw [perronTerm, hpow, LSeries.term_of_ne_zero hn, coeffL, Pi.mul_apply]
  rw [show spun x vonMangoldt n = (vonMangoldt n : ℂ) * x.2 n from rfl]
  ring

private theorem perronTerm_continuous (x : Index) {y c : ℝ} (hy : 0 < y) (hc : 1 < c)
    (n : ℕ) : Continuous (perronTerm x y c n) := by
  by_cases hn : n = 0
  · rw [show perronTerm x y c n = fun _ => 0 by funext u; simp [hn, perronTerm]]
    exact continuous_const
  exact continuous_const.mul (continuous_perronKernel_integrand (div_pos hy (by positivity))
    (by linarith))

private theorem vertical_re (c u : ℝ) : ((c : ℂ) + u * Complex.I).re = c := by simp

private theorem perronTerm_sum_limit (x : Index) [NeZero x.1] {y c : ℝ} (hy : 0 < y) (hc : 1 < c)
    (u : ℝ) : Tendsto (fun J : ℕ => ∑ n ∈ Finset.range J, perronTerm x y c n u) atTop
      (nhds (perronFn x y (c + u * Complex.I))) := by
  have hs : 1 < ((c : ℂ) + u * Complex.I).re := by simpa using hc
  have h := LSeriesSummable_twist_vonMangoldt x.2 hs
  simp_rw [perronTerm_eq x hy, ← Finset.mul_sum]
  rw [perronFn, logSlope, deriv_LFunction_eq_deriv_LSeries _ hs, LFunction_eq_LSeries _ hs,
    ← LSeries_twist_vonMangoldt_eq _ hs]
  exact h.tendsto_sum_tsum_nat.const_mul _

private theorem norm_coeff_term_le (x : Index) (n : ℕ) (s : ℂ) :
    ‖LSeries.term (coeffL x) s n‖ ≤ zetaMass s.re n := by
  rw [LSeries.norm_term_eq]
  split
  · exact zetaMass_nonneg _ _
  · rw [coeffL, Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg vonMangoldt_nonneg]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left vonMangoldt_nonneg
      (x.2.norm_le_one _)) (by positivity)

private theorem perronTerm_partial_bound (x : Index) {y c B : ℝ} (hy : 0 < y) (hc : 1 < c)
    (hB : ‖deriv riemannZeta c / riemannZeta c‖ ≤ B) (J : ℕ) (u : ℝ) :
    ‖∑ n ∈ Finset.range J, perronTerm x y c n u‖ ≤ y ^ c * B := by
  simp_rw [perronTerm_eq x hy, ← Finset.mul_sum]
  rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy, vertical_re]
  have h1 : 1 ≤ ‖(c : ℂ) + u * Complex.I‖ := by
    have := Complex.re_le_norm ((c : ℂ) + u * Complex.I)
    rw [vertical_re] at this
    exact hc.le.trans this
  refine mul_le_mul (div_le_self (by positivity) h1) ?_ (norm_nonneg _) (by positivity)
  refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun n _ =>
    norm_coeff_term_le x n ((c : ℂ) + u * Complex.I)) ?_)
  rw [vertical_re]
  exact zetaMass_partial hc hB _

private theorem perron_limit (x : Index) [NeZero x.1] {y c B : ℝ} (hy : 0 < y) (hc : 1 < c)
    (hB : ‖deriv riemannZeta c / riemannZeta c‖ ≤ B) (T : ℝ) :
    Tendsto (fun J : ℕ => ∑ n ∈ Finset.range J,
      spun x vonMangoldt n * perronKernel (y / n) c T) atTop (nhds (perronLine x y c T)) := by
  let f (J : ℕ) (u : ℝ) := ∑ n ∈ Finset.range J, perronTerm x y c n u
  have hlim : Tendsto (fun J => ∫ u in (-T)..T, f J u) atTop
      (nhds (∫ u in (-T)..T, perronFn x y (c + u * Complex.I))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => y ^ c * B) ?_ ?_ intervalIntegrable_const ?_
    · refine Eventually.of_forall fun J => Continuous.aestronglyMeasurable ?_
      exact continuous_finsetSum _ (fun n _ => perronTerm_continuous x hy hc n)
    · exact Eventually.of_forall fun J => Eventually.of_forall fun u _ =>
        perronTerm_partial_bound x hy hc hB J u
    · exact Eventually.of_forall fun u _ => perronTerm_sum_limit x hy hc u
  refine (hlim.const_mul (1 / (2 * Real.pi) : ℂ)).congr' (Eventually.of_forall fun J => ?_)
  unfold f
  rw [intervalIntegral.integral_finsetSum (fun n _ =>
    (perronTerm_continuous x hy hc n).intervalIntegrable _ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [perronKernel]
  unfold perronTerm
  rw [intervalIntegral.integral_const_mul, mul_left_comm]

private theorem kernel_difference {m n : ℕ} {c T : ℝ} (hn : 0 < n) (hc : 1 < c) (hT : 0 < T)
    (x : Index) : ‖spun x vonMangoldt n * perronKernel (pivot m / n) c T -
      (if n ≤ m then spun x vonMangoldt n else 0)‖ ≤
      (pivot m ^ c / T / Real.pi) * (zetaMass c n / |Real.log (pivot m / n)|) := by
  have hx : 0 < pivot m := by unfold pivot; positivity
  have hn' : (0 : ℝ) < n := by positivity
  have hne : pivot m / n ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq hn'.ne']
    rcases le_or_gt n m with h | h
    · exact (pivot_lower h).ne'
    · exact (pivot_upper h).ne
  have hiff : 1 < pivot m / n ↔ n ≤ m := by
    rw [one_lt_div hn']
    exact ⟨fun h => le_of_not_gt fun hh => h.not_ge (pivot_upper hh).le, pivot_lower⟩
  have hb := perron_bound (div_pos hx hn') hne (zero_lt_one.trans hc) hT
  rw [← Real.rpow_def_of_pos (div_pos hx hn'), Real.div_rpow hx.le hn'.le] at hb
  have he : (if n ≤ m then spun x vonMangoldt n else 0) =
      spun x vonMangoldt n * (if 1 < pivot m / n then (1 : ℂ) else 0) := by simp [hiff]
  rw [he, ← mul_sub, norm_mul]
  have hv := spun_norm x vonMangoldt n
  rw [abs_of_nonneg vonMangoldt_nonneg] at hv
  exact (mul_le_mul hv hb (norm_nonneg _) vonMangoldt_nonneg).trans_eq (by unfold zetaMass; ring)

private theorem perron_error (x : Index) [NeZero x.1] (m : ℕ) {c T B : ℝ} (hc : 1 < c)
    (hT : 0 < T) (hB : ‖deriv riemannZeta c / riemannZeta c‖ ≤ B) :
    ‖perronLine x (pivot m) c T - partialTwist m x vonMangoldt‖ ≤
      (pivot m ^ c / T / Real.pi) * (2 * B + 5 * (1 + Real.log (↑(2 * m + 1 : ℕ))) ^ 2) := by
  have hx : 0 < pivot m := by unfold pivot; positivity
  apply le_of_tendsto ((perron_limit x hx hc hB T).sub_const (partialTwist m x vonMangoldt)).norm
  filter_upwards [eventually_gt_atTop m] with J hJ
  let S := Finset.Ioc 0 (J - 1)
  have hpos : ∀ n ∈ S, 0 < n := fun n hn => (Finset.mem_Ioc.mp hn).1
  have he : partialTwist m x vonMangoldt =
      ∑ n ∈ S, if n ≤ m then spun x vonMangoldt n else 0 := by
    rw [← Finset.sum_filter, partialTwist]
    exact Finset.sum_congr (by ext; simp [S]; omega) (fun _ _ => rfl)
  have hs : ∀ F : ℕ → ℂ, F 0 = 0 → (∑ n ∈ Finset.range J, F n) = ∑ n ∈ S, F n := by
    intro F hF
    rw [show J = (J - 1) + 1 by omega] -- the right side uses the original J
    exact (sum_Ioc_zero hF (J - 1)).symm
  rw [he, hs _ (by simp), ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun n hn =>
    kernel_difference (m := m) (hpos n hn) hc hT x) ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (log_error_sum hc hB S hpos) (by positivity)

private theorem perronFn_diff (x : Index) [NeZero x.1] (hne : x.2 ≠ 1)
    {y : ℝ} (hy : 0 < y) {s : ℂ} (hs : 0 < s.re) (hχ : LFunction x.2 s ≠ 0) :
    DifferentiableAt ℂ (perronFn x y) s := by
  have hs0 : s ≠ 0 := fun h => (by simp [h] at hs)
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hd := differentiable_LFunction hne
  have hc : DifferentiableAt ℂ (fun z : ℂ => (y : ℂ) ^ z) s := by
    fun_prop (disch := exact Or.inl hy0)
  exact (hc.div differentiableAt_id hs0).mul ((hd.deriv s).neg.div (hd s) hχ)

private theorem perronFn_bound (x : Index) [NeZero x.1] {y c D H : ℝ} (hy : 1 ≤ y)
    {s : ℂ} (hs : s.re ≤ c) (hD : 0 < D) (hsD : D ≤ ‖s‖) (h : ‖logSlope x s‖ ≤ H) :
    ‖perronFn x y s‖ ≤ y ^ c / D * H := by
  rw [perronFn, norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hy)]
  exact mul_le_mul (div_le_div₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hy hs) hD hsD)
    h (norm_nonneg _) (by positivity)

private theorem perron_shift (x : Index) [NeZero x.1] (hne : x.2 ≠ 1) {y a c T H : ℝ}
    (hy : 1 ≤ y) (ha : 1 / 2 ≤ a) (hac : a ≤ c) (hc : c ≤ 2) (hT : 0 < T)
    (hH : 0 ≤ H) (hrect : ∀ s : ℂ, a ≤ s.re → s.re ≤ c → |s.im| ≤ T →
      LFunction x.2 s ≠ 0 ∧ ‖logSlope x s‖ ≤ H) :
    ‖perronLine x y c T‖ ≤ 4 * T * y ^ a * H + 4 * y ^ c / T * H := by
  let F := perronFn x y
  let V (u : ℝ) := ∫ v : ℝ in (-T)..T, F (u + v * Complex.I)
  let W (v : ℝ) := ∫ u : ℝ in a..c, F (u + v * Complex.I)
  have hneg : -T ≤ T := by linarith
  have hdiff : DifferentiableOn ℂ F (Set.uIcc a c ×ℂ Set.uIcc (-T) T) := by
    rw [Set.uIcc_of_le hac, Set.uIcc_of_le hneg]
    intro z hz
    obtain ⟨⟨hz1, hz2⟩, hzt⟩ := Complex.mem_reProdIm.mp hz
    exact (perronFn_diff x hne (zero_lt_one.trans_le hy) (by linarith : 0 < z.re)
      (hrect z hz1 hz2 (abs_le.mpr hzt)).1).differentiableWithinAt
  have heq : Complex.I * V c = Complex.I * V a + (W T - W (-T)) := by
    have he := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
      (Complex.mk a (-T)) (Complex.mk c T) hdiff
    change W (-T) - W T + Complex.I * V c - Complex.I * V a = 0 at he
    linear_combination he
  have hside (v : ℝ) (hv : |v| = T) : ‖W v‖ ≤ 2 * (y ^ c / T * H) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := y ^ c / T * H) ?_).trans ?_
    · intro u hu
      rw [Set.uIoc_of_le hac, Set.mem_Ioc] at hu
      let s : ℂ := u + v * Complex.I
      have hr : s.re = u := vertical_re _ _
      have hi : |s.im| = T := by simpa [s] using hv
      have hb := (hrect s (hu.1.le.trans hr.ge) (hr.le.trans hu.2) hi.le).2
      exact perronFn_bound x hy (s := s) (hr.le.trans hu.2) hT
        (hi.ge.trans (Complex.abs_im_le_norm s)) hb
    · rw [abs_of_nonneg (sub_nonneg.mpr hac), mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hleft : ‖V a‖ ≤ 4 * T * y ^ a * H := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := y ^ a / (1 / 2) * H) ?_).trans_eq ?_
    · intro v hv
      rw [Set.uIoc_of_le hneg, Set.mem_Ioc] at hv
      let s : ℂ := a + v * Complex.I
      have hr : s.re = a := vertical_re _ _
      have hi : s.im = v := by simp [s]
      have hb := (hrect s hr.ge (hr.le.trans hac) (by rw [hi]; exact abs_le.mpr ⟨hv.1.le, hv.2⟩)).2
      exact perronFn_bound x hy hr.le (by norm_num)
        (ha.trans (hr.ge.trans (Complex.re_le_norm s))) hb
    · rw [abs_of_nonneg (sub_nonneg.mpr hneg)]
      ring
  have hv : ‖V c‖ ≤ 4 * T * y ^ a * H + 4 * y ^ c / T * H := by
    have hb := ((norm_add_le _ _).trans (add_le_add (show ‖Complex.I * V a‖ ≤ 4 * T * y ^ a * H
      by simpa [norm_mul] using hleft) ((norm_sub_le _ _).trans
        (add_le_add (hside T (abs_of_pos hT)) (hside (-T) (by rw [abs_neg, abs_of_pos hT]))))))
    rw [← heq, norm_mul, Complex.norm_I, one_mul] at hb
    exact hb.trans_eq (by ring)
  change ‖(1 / (2 * Real.pi) : ℂ) * V c‖ ≤ _
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans hv
  rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_of_nonneg Real.pi_pos.le,
    div_le_one (by positivity)]
  linarith [Real.pi_gt_three]

private theorem strip_control (x : Index) [NeZero x.1] (hne : x.2 ≠ 1)
    {N Y : ℕ} {L T : ℝ} (ht : 100 ≤ scale N) (hL : 2 ≤ L) (hl : 1000 * L ^ 2 ≤ scale N ^ 3)
    (hY : 0 < Y) (hy : (4 + 2 * T) * x.1 ≤ Y) (hlog : Real.log Y ≤ L)
    (hex : ¬ smallValue N x) (s : ℂ) (hstrip : |s.re - 1| ≤ (scale N ^ 64)⁻¹)
    (him : |s.im| ≤ T) : LFunction x.2 s ≠ 0 ∧ ‖logSlope x s‖ ≤ scale N ^ 56 := by
  have ht0 : 0 < scale N := by linarith
  have ht1 : 1 ≤ scale N := by linarith
  have hL0 : 0 < L := by linarith
  have hq : (4 + 2 * |s.im|) * x.1 ≤ Y :=
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)).trans hy
  have hlow : (scale N ^ 53)⁻¹ ≤ ‖LFunction x.2 s‖ := by
    refine strip_lower hne ht hL hl hY hq hlog hstrip fun hχ => ?_
    rw [shiftPoint, Complex.ofReal_zero, mul_zero, add_zero, ← Complex.ofReal_one,
      ← Complex.ofReal_add]
    exact lt_of_not_ge fun h => hex ⟨inferInstance, hχ, h⟩
  have hpos := lt_of_lt_of_le (by positivity : 0 < (scale N ^ 53)⁻¹) hlow
  have hsmall : (scale N ^ 64)⁻¹ ≤ 1 / (2 * L) := by
    rw [one_div]
    exact inv_anti₀ (by positivity) (le_trans (by nlinarith : 2 * L ≤ scale N ^ 3)
      (pow_le_pow_right₀ ht1 (by decide)))
  have hre : 1 - 1 / (2 * L) ≤ s.re := by linarith [(abs_le.mp hstrip).1]
  have hs : |s.re| ≤ 2 := by
    have h1 : (scale N ^ 64)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ ht1)
    exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp hstrip).1, (abs_le.mp hstrip).2])
  have hh : (‖s‖ + 1) * x.1 ≤ Y := by
    refine (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)).trans hq
    linarith [Complex.norm_le_abs_re_add_abs_im s, abs_nonneg s.im]
  have hder := cut_deriv_bound hne hL hre hY hh hlog
  refine ⟨norm_pos_iff.mp hpos, ?_⟩
  rw [logSlope, norm_div, norm_neg]
  refine (div_le_div₀ (by positivity : 0 ≤ scale N ^ 3) (hder.trans (by nlinarith))
    (by positivity) hlow).trans_eq ?_
  rw [div_inv_eq_mul, ← pow_add]

private theorem contour_budget {X Y L T H a c : ℝ}
    (hX : 1 ≤ X) (hL : 10000 ≤ L) (hT : 0 < T) (hH : 0 ≤ H) (hHL : H ≤ L)
    (he : 0 ≤ Y) (he' : Y ≤ 3 * L)
    (ha : a ≤ 3 * X / T ^ 2) (hb : 0 ≤ c) (hc : c ≤ 30 * X) :
    (c / T / Real.pi * (2 * (2 * L) + 5 * Y ^ 2) +
      (4 * T * a * H + 4 * c / T * H)) ≤ 2000 * X * L ^ 2 / T := by
  have hX0 : 0 < X := by linarith
  have hL0 : 0 < L := by linarith
  have hp : c / T / Real.pi ≤ 30 * X / T := by
    exact (div_le_self (by positivity) (by linarith [Real.pi_gt_three])).trans
      (div_le_div_of_nonneg_right hc hT.le)
  have hz : 2 * (2 * L) + 5 * Y ^ 2 ≤ 49 * L ^ 2 := by
    nlinarith [pow_le_pow_left₀ he he' 2]
  have h₁ := mul_le_mul hp hz (by positivity) (by positivity)
  have h₂ : 4 * T * a * H ≤ 4 * T * (3 * X / T ^ 2) * L := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left ha (by positivity)) hHL hH (by positivity)
  have h₃ : 4 * c / T * H ≤ 4 * (30 * X) / T * L := by gcongr
  refine (add_le_add h₁ (add_le_add h₂ h₃)).trans ?_
  field_simp
  nlinarith

private theorem pivot_bounds {M m : ℕ} (hM : 1 ≤ M) (hL : 10000 ≤ Real.log M)
    (hm : M ≤ m) (hm' : m ≤ 2 * M) :
    1 ≤ pivot m ∧ pivot m ≤ 3 * M ∧ Real.log M ≤ Real.log (pivot m) ∧
    Real.log (pivot m) ≤ 2 * Real.log M ∧
    1 + Real.log (↑(2 * m + 1 : ℕ)) ≤ 3 * Real.log M := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hp : (M : ℝ) ≤ pivot m := (Nat.cast_le.mpr hm).trans (pivot_lower le_rfl).le
  have hu : pivot m ≤ 3 * M := by
    unfold pivot
    linarith [show (m : ℝ) ≤ 2 * M by exact_mod_cast hm']
  have hmul : Real.log (5 * (M : ℝ)) ≤ 2 * Real.log M := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)]
  have hlog := Real.log_le_log (by positivity : 0 < (M : ℝ)) hp
  have hlog' : Real.log (pivot m) ≤ 2 * Real.log M :=
    (Real.log_le_log (by linarith) (by linarith : pivot m ≤ 5 * (M : ℝ))).trans hmul
  refine ⟨hM'.trans hp, hu, hlog, hlog', ?_⟩
  have h0 : (↑(2 * m + 1 : ℕ) : ℝ) ≤ 5 * M := by exact_mod_cast (show 2 * m + 1 ≤ 5 * M by omega)
  linarith [(Real.log_le_log (by positivity) h0).trans hmul]

private theorem pivot_right {x X L : ℝ} (hx : 1 ≤ x) (hu : x ≤ 3 * X)
    (hL : 0 < L) (hl : Real.log x ≤ 2 * L) : x ^ (1 + L⁻¹) ≤ 30 * X := by
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_add hx0, Real.rpow_one, Real.rpow_def_of_pos hx0]
  have h : Real.log x * L⁻¹ ≤ 2 := by rw [← div_eq_mul_inv, div_le_iff₀ hL]; exact hl
  have he : Real.exp (Real.log x * L⁻¹) ≤ 10 := by
    refine (Real.exp_le_exp.mpr h).trans ?_
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  exact (mul_le_mul_of_nonneg_left he hx0.le).trans (by linarith)

private theorem pivot_left {x X t T : ℝ} (hx : 1 ≤ x) (hu : x ≤ 3 * X) (ht : 0 < t)
    (hT : 0 < T) (hl : 2 * Real.log T * t ^ 64 ≤ Real.log x) :
    x ^ (1 - (t ^ 64)⁻¹) ≤ 3 * X / T ^ 2 := by
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_sub hx0, Real.rpow_one, Real.rpow_def_of_pos hx0]
  refine div_le_div₀ (by linarith) hu (by positivity) ?_
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _), Real.log_pow, Real.log_exp,
    Nat.cast_ofNat, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact hl

private theorem twist_at_scale {M m N Y : ℕ} (x : Index) [NeZero x.1] (hne : x.2 ≠ 1)
    (hex : ¬ smallValue N x) (hM : 1 ≤ M) (hm : M ≤ m) (hm' : m ≤ 2 * M)
    (hL : 10000 ≤ Real.log M) (ht : 100 ≤ scale N) (hscale : scale N ^ 64 ≤ Real.log M)
    {T L : ℝ} (hT : 0 < T) (htop : 2 * Real.log T * scale N ^ 64 ≤ Real.log M)
    (hL' : 2 ≤ L) (hl : 1000 * L ^ 2 ≤ scale N ^ 3) (hY : 0 < Y)
    (hy : (4 + 2 * T) * x.1 ≤ Y) (hlog : Real.log Y ≤ L)
    (hB : ‖deriv riemannZeta ↑(1 + (Real.log M)⁻¹) / riemannZeta ↑(1 + (Real.log M)⁻¹)‖ ≤
      2 * Real.log M) :
    ‖partialTwist m x vonMangoldt‖ ≤ 2000 * M * Real.log M ^ 2 / T := by
  let a := 1 - (scale N ^ 64)⁻¹
  let c := 1 + (Real.log M)⁻¹
  have ht0 : 0 < scale N := by linarith
  have ht1 : 1 ≤ scale N := by linarith
  have hL0 : 0 < Real.log M := by linarith
  have hδ : (scale N ^ 64)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) ((by linarith : 2 ≤ scale N).trans
      (le_self_pow₀ ht1 (by decide)))
  have hpos : 0 < (scale N ^ 64)⁻¹ := by positivity
  have hca : (Real.log M)⁻¹ ≤ (scale N ^ 64)⁻¹ := inv_anti₀ (by positivity) hscale
  have hc : 1 < c := lt_add_of_pos_right _ (by positivity)
  have hrect : ∀ s : ℂ, a ≤ s.re → s.re ≤ c → |s.im| ≤ T →
      LFunction x.2 s ≠ 0 ∧ ‖logSlope x s‖ ≤ scale N ^ 56 := by
    intro s hs hs' him
    apply strip_control x hne ht hL' hl hY hy hlog hex s _ him
    unfold a at hs
    unfold c at hs'
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨hx, hu, hxl, hxu, h2⟩ := pivot_bounds hM hL hm hm'
  have hshift := perron_shift x hne hx (by unfold a; linarith : 1 / 2 ≤ a)
    (by unfold a; linarith : a ≤ c) (by unfold c; linarith) hT (by positivity) hrect
  have herr := perron_error x m hc hT hB
  have hx0 : 0 < pivot m := by linarith
  rw [norm_sub_rev] at herr
  refine (norm_le_norm_sub_add _ _).trans (le_trans (add_le_add herr hshift) ?_)
  exact contour_budget (by exact_mod_cast hM) hL hT (by positivity)
    ((pow_le_pow_right₀ ht1 (show 56 ≤ 64 by decide)).trans hscale)
    (by have := Real.log_natCast_nonneg (2 * m + 1); positivity) h2
    (pivot_left hx hu ht0 hT (htop.trans hxl)) (by positivity) (pivot_right hx hu hL0 hxu)

private theorem theta_at_scale {M m T : ℕ} (x : Index) (hM : 1 ≤ M) (hm : M ≤ m) (hm' : m ≤ 2 * M)
    (hL : 10000 ≤ Real.log M) (hT : (Real.log M ^ (T + 4)) ^ 2 ≤ M)
    (hs : ‖partialTwist m x vonMangoldt‖ ≤ 2000 * M * Real.log M ^ 2 / Real.log M ^ (T + 4)) :
    ‖∑ n ∈ Finset.range (m + 1), thetaTerm x n‖ ≤ (M : ℝ) / Real.log M ^ T / 3 := by
  have hm0 := hM.trans hm
  have hL0 : 0 < Real.log M := by linarith
  have hlog : Real.log m ≤ 2 * Real.log M :=
    (Real.log_le_log (by positivity) (pivot_lower (m := m) le_rfl).le).trans
      (pivot_bounds hM hL hm hm').2.2.2.1
  have hroot : Real.sqrt m * Real.log M ^ (T + 4) ≤ 2 * M := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hu : (m : ℝ) ≤ 2 * M := by exact_mod_cast hm'
    exact (mul_le_mul hu hT (sq_nonneg _) (by positivity)).trans (by nlinarith)
  have he : 2 * Real.sqrt m * Real.log m ≤ 8 * M * Real.log M / Real.log M ^ (T + 4) := by
    refine (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2 * Real.sqrt m)).trans ?_
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hroot hL0.le]
  refine (norm_le_norm_sub_add _ _).trans
    (le_trans (add_le_add ((theta_error x hm0).trans he) hs) ?_)
  rw [pow_add]
  field_simp
  have hp : Real.log M ^ 2 ≤ Real.log M ^ 3 :=
    pow_le_pow_right₀ (by linarith) (by decide)
  nlinarith [mul_le_mul_of_nonneg_right hL (sq_nonneg (Real.log M))]

private theorem small_conductor_cut {N M D K q : ℕ} (hN : 2 ≤ N)
    (hM : M ∈ Finset.Icc N (N + 1)) (hL : 10000 ≤ Real.log M)
    (ht : 100 ≤ scale N) (hq : (q : ℝ) ≤ Real.log M ^ K) :
    ∃ Y : ℕ, 0 < Y ∧ (4 + 2 * Real.log M ^ D) * q ≤ Y ∧
      Real.log Y ≤ 2 * ((D + K + 1 : ℕ) : ℝ) * scale N := by
  let U := D + K + 1
  let Y := ⌊Real.log M ^ U⌋₊
  have hl : 1 ≤ Real.log M := by linarith
  have hl0 : 0 < Real.log M := by linarith
  have hp : 1 ≤ Real.log M ^ (D + K) := one_le_pow₀ hl
  have hY : 1 ≤ Y := Nat.le_floor (by rw [Nat.cast_one]; exact one_le_pow₀ hl)
  have hbound : (4 + 2 * Real.log M ^ D) * q + 1 ≤ Real.log M ^ U := by
    have hD' : 1 ≤ Real.log M ^ D := one_le_pow₀ hl
    have hi := mul_le_mul (by linarith : 4 + 2 * Real.log M ^ D ≤ 6 * Real.log M ^ D)
      hq (Nat.cast_nonneg _) (by positivity)
    rw [mul_assoc, ← pow_add] at hi
    rw [show U = D + K + 1 from rfl, pow_succ]
    linarith only [hi, hp, mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ Real.log M ^ (D + K))]
  refine ⟨Y, hY, ?_, ?_⟩
  · have := Nat.lt_floor_add_one (Real.log M ^ U)
    unfold Y
    linarith
  · have hn : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
    have hm' : Real.log M ≤ Real.log N * 2 := by
      have h := log_mono_nat (show M ≤ N ^ 2 by
        have := (Finset.mem_Icc.mp hM).2
        nlinarith)
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h
      linarith
    have hll : Real.log (Real.log M) ≤ 2 * scale N := by
      have hh := Real.log_le_log hl0 hm'
      rw [Real.log_mul hn.ne' (by norm_num)] at hh
      unfold scale at *
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hfl : (Y : ℝ) ≤ Real.log M ^ U := Nat.floor_le (by positivity)
    refine (Real.log_le_log (by positivity : (0 : ℝ) < Y) hfl).trans ?_
    rw [Real.log_pow]
    exact (mul_le_mul_of_nonneg_left hll (Nat.cast_nonneg U)).trans_eq (by unfold U; ring)

private theorem eventually_log_power (j : ℕ) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * Real.log x ^ j ≤ x := by
  have h : Tendsto (fun x : ℝ => Real.log x ^ j / x) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 j one_ne_zero
  have hh : Tendsto (fun x : ℝ => C * (Real.log x ^ j / x)) atTop (nhds 0) := by
    simpa only [mul_zero] using h.const_mul C
  filter_upwards [eventually_gt_atTop 0, hh.eventually (gt_mem_nhds zero_lt_one)] with x hx h'
  change C * (Real.log x ^ j / x) < 1 at h'
  rw [← mul_div_assoc, div_lt_iff₀ hx, one_mul] at h'
  exact h'.le

private theorem zeta_line : ∀ᶠ L : ℝ in atTop,
    ‖deriv riemannZeta ↑(1 + L⁻¹) / riemannZeta ↑(1 + L⁻¹)‖ ≤ 2 * L := by
  obtain ⟨C, α, hα, h⟩ := MetaMathlibExt.exists_norm_logDeriv_riemannZeta_le_inv_norm_add
  filter_upwards [eventually_ge_atTop C, eventually_gt_atTop 0,
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).eventually (gt_mem_nhds hα)] with L hC hL h'
  have hb := h L⁻¹ 0 (by positivity) h' (by norm_num)
  rw [Complex.ofReal_zero, zero_mul, add_zero, add_zero, Complex.norm_of_nonneg (by positivity),
    one_div, inv_inv] at hb
  rw [Complex.ofReal_add, Complex.ofReal_one]
  linarith

private theorem scale_parameters (A : ℕ) : ∀ᶠ M : ℕ in atTop,
    10000 ≤ Real.log M ∧ (Real.log M ^ (A + 4)) ^ 2 ≤ M ∧
    2 * (↑(A + 4 : ℕ) : ℝ) * scale M ^ 65 ≤ Real.log M ∧ scale M ^ 64 ≤ Real.log M ∧
    ‖deriv riemannZeta ↑(1 + (Real.log M)⁻¹) / riemannZeta ↑(1 + (Real.log M)⁻¹)‖ ≤
      2 * Real.log M := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (eventually_ge_atTop 10000),
    tendsto_natCast_atTop_atTop.eventually (eventually_log_power ((A + 4) * 2) 1),
    hlog.eventually (eventually_log_power 65 (2 * (↑(A + 4 : ℕ) : ℝ))),
    hlog.eventually (eventually_log_power 64 1), hlog.eventually zeta_line]
    with M hM hp ht hl hz
  exact ⟨hM, by simpa only [one_mul, pow_mul] using hp, ht, by simpa only [one_mul, scale] using hl,
    hz⟩

private theorem prime_twist_bound {N M A K : ℕ} (x : Index) (hN : 2 ≤ N)
    (hM : M ∈ Finset.Icc N (N + 1)) (hx : badTwist M A K x) (hex : ¬smallValue N x)
    (ht : 100 ≤ scale N) (hK : 4000 * (↑(A + 4 + K + 1 : ℕ) : ℝ) ^ 2 ≤ scale N)
    (hL : 10000 ≤ Real.log M) (hT : (Real.log M ^ (A + 4)) ^ 2 ≤ M)
    (hpow : 2 * (↑(A + 4 : ℕ) : ℝ) * scale M ^ 65 ≤ Real.log M)
    (hscale : scale M ^ 64 ≤ Real.log M)
    (hB : ‖deriv riemannZeta ↑(1 + (Real.log M)⁻¹) / riemannZeta ↑(1 + (Real.log M)⁻¹)‖ ≤
      2 * Real.log M) : ‖twist M x.2‖ ≤ M / Real.log M ^ A := by
  classical
  have hm := (Finset.mem_Icc.mp hM).1
  have hm0 : 1 ≤ M := by omega
  have hL0 : 0 < Real.log M := by linarith
  have ht0 : 0 < scale N := by linarith
  have hsm : scale N ≤ scale M := Real.log_le_log (Real.log_pos (by exact_mod_cast hN))
    (log_mono_nat hm)
  have hscale' := (pow_le_pow_left₀ ht0.le hsm 64).trans hscale
  let D := A + 4 + K + 1
  let L := 2 * (D : ℝ) * scale N
  have hD : (1 : ℝ) ≤ D := by exact_mod_cast (by unfold D; omega : 1 ≤ D)
  have hL' : 2 ≤ L := by unfold L; nlinarith
  have hl : 1000 * L ^ 2 ≤ scale N ^ 3 := by
    change 4000 * (D : ℝ) ^ 2 ≤ scale N at hK
    unfold L
    linarith only [mul_le_mul_of_nonneg_right hK (sq_nonneg (scale N))]
  obtain ⟨Y, hY, hy, hlog⟩ := small_conductor_cut (D := A + 4) (K := K)
    hN hM hL ht hx.2.1
  have htop : 2 * Real.log (Real.log M ^ (A + 4)) * scale N ^ 64 ≤ Real.log M := by
    rw [Real.log_pow]
    have hpos : 0 ≤ scale M := ht0.le.trans hsm
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le hsm 64)
      (by change 0 ≤ 2 * (↑(A + 4 : ℕ) * scale M); positivity)) ?_
    exact le_trans (le_of_eq (by unfold scale; ring)) hpow
  obtain ⟨hq, hχ⟩ := Finset.mem_sigma.mp hx.1
  let : NeZero x.1 := ⟨Nat.ne_of_gt (Finset.mem_Icc.mp hq).1⟩
  have hne : x.2 ≠ 1 := (Finset.mem_erase.mp (Finset.mem_filter.mp hχ).1).1
  have htheta : ∀ m, M ≤ m → m ≤ 2 * M →
      ∑ y ∈ ({x} : Finset Index), ‖∑ n ∈ Finset.range (m + 1), thetaTerm y n‖ ≤
        (M : ℝ) / Real.log M ^ A / 3 := by
    intro m hlo hhi
    rw [Finset.sum_singleton]
    exact theta_at_scale x hm0 hlo hhi hL hT (twist_at_scale x hne hex hm0 hlo hhi hL ht hscale'
      (by positivity) htop hL' hl hY hy hlog hB)
  have hb := unweight hm0 (by linarith) (by positivity) htheta
  rw [Finset.sum_singleton, mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)] at hb
  exact hb

end Perron

private theorem large_twist_implies_small_value (A K : ℕ) : ∀ᶠ N : ℕ in atTop,
    ∀ M ∈ Finset.Icc N (N + 1), ∀ x : Index, badTwist M A K x → smallValue N x := by
  obtain ⟨M₀, h₀⟩ := eventually_atTop.mp (scale_parameters A)
  filter_upwards [eventually_ge_atTop M₀, eventually_ge_atTop 2,
    scale_tendsto.eventually (eventually_ge_atTop 100), scale_tendsto.eventually
      (eventually_ge_atTop (4000 * (↑(A + 4 + K + 1 : ℕ) : ℝ) ^ 2))] with N hn hN ht hK M hM x hx
  by_contra hex
  obtain ⟨hl, hT, hpow, hscale, hB⟩ := h₀ M (hn.trans (Finset.mem_Icc.mp hM).1)
  exact hx.2.2.not_ge (prime_twist_bound x hN hM hx hex ht hK hl hT hpow hscale hB)

private theorem exceptional_window (A K : ℕ) : ∀ᶠ N : ℕ in atTop,
    ∃ e : Index, ∀ M ∈ Finset.Icc N (N + 1), ∀ x : Index,
      badTwist M A K x → x = e ∧ smallValue N x := by
  classical
  filter_upwards [eventually_ge_atTop 2,
    scale_tendsto.eventually (eventually_ge_atTop (4 * (K : ℝ) + 4)), zeta_probe_bound,
    large_twist_implies_small_value A K] with N hN ht hz h
  by_cases hb : ∃ M ∈ Finset.Icc N (N + 1), ∃ x, badTwist M A K x
  · obtain ⟨M, hM, x, hx⟩ := hb
    exact ⟨x, fun P hP y hy => ⟨page_unique hN ht hz hP hM hy hx (h P hP y hy)
      (h M hM x hx), h P hP y hy⟩⟩
  · exact ⟨⟨1, 1⟩, fun M hM x hx => (hb ⟨M, hM, x, hx⟩).elim⟩

private theorem eventually_not_smallValue (x : Index) (hx : x.2 ≠ 1) (hq : 0 < x.1) :
    ∀ᶠ N : ℕ in atTop, ¬smallValue N x := by
  let : NeZero x.1 := ⟨hq.ne'⟩
  have hn := DirichletCharacter.LFunction_apply_one_ne_zero hx
  have hc : ContinuousAt (LFunction x.2) 1 :=
    (DirichletCharacter.differentiableAt_LFunction x.2 1 (Or.inr hx)).continuousAt
  have ht : Tendsto (fun N => (scale N ^ 7)⁻¹) atTop (nhds 0) :=
    by simpa [inv_pow] using scale_tendsto.inv_tendsto_atTop.pow 7
  have hp := norm_pos_iff.mpr hn
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hp)),
    (hc.tendsto.comp probe_tendsto).norm.eventually (lt_mem_nhds (half_lt_self hp))]
    with N hN hN'
  rintro ⟨_, _, hs⟩
  exact (hN.trans hN').not_ge hs

-- A bad character at every sufficiently large scale would be the same character
-- throughout, by uniqueness on each pair {N, N+1}. Its L-value at 1 is nonzero.
private theorem small_twist (A K : ℕ) : ∃ᶠ N : ℕ in atTop, ∀ q ∈ moduli N,
    (q : ℝ) ≤ Real.log N ^ K → ∀ χ ∈ primitiveSet q, ‖twist N χ‖ ≤ N / Real.log N ^ A := by
  classical
  by_contra h
  have hbad : ∀ᶠ N in atTop, ∃ x : Index, badTwist N A K x := by
    push Not at h
    filter_upwards [h] with N hN
    obtain ⟨q, hq, hq', χ, hχ, hχ'⟩ := hN
    exact ⟨⟨q, χ⟩, Finset.mem_sigma.mpr ⟨hq, hχ⟩, hq', hχ'⟩
  obtain ⟨N₀, h₀⟩ := eventually_atTop.mp (hbad.and (exceptional_window A K))
  obtain ⟨x, hx⟩ := (h₀ N₀ le_rfl).1
  have hpersist : ∀ N ≥ N₀, badTwist N A K x := by
    intro N hn
    induction N, hn using Nat.le_induction with
    | base => exact hx
    | succ N hn ih =>
      obtain ⟨e, he⟩ := (h₀ N hn).2
      obtain ⟨y, hy⟩ := (h₀ (N + 1) (by omega)).1
      have hxe := (he N (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) x ih).1
      have hye := (he (N + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) y hy).1
      rwa [hxe, ← hye]
  obtain ⟨hq, hχ⟩ := Finset.mem_sigma.mp hx.1
  have hχ' : x.2 ≠ 1 := (Finset.mem_erase.mp (Finset.mem_filter.mp hχ).1).1
  obtain ⟨N, hN, hn⟩ := ((eventually_ge_atTop N₀).and
    (eventually_not_smallValue x hχ' (Finset.mem_Icc.mp hq).1)).exists
  obtain ⟨_, he⟩ := (h₀ N hN).2
  exact hn (he N (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) x (hpersist N hN)).2

private theorem small_mass {N K : ℕ} {T : ℝ} (hT : 0 ≤ T) (hL : 0 < Real.log N)
    (h : ∀ q ∈ moduli N, (q : ℝ) ≤ Real.log N ^ K →
      ∀ χ ∈ primitiveSet q, ‖twist N χ‖ ≤ T) :
    ∑ q ∈ (moduli N).filter (fun q : ℕ => (q : ℝ) ≤ Real.log N ^ K), primMass N q / q ≤
      Real.log N ^ K * T := by
  have hsub : (moduli N).filter (fun q : ℕ => (q : ℝ) ≤ Real.log N ^ K) ⊆
      Finset.Icc 1 ⌊Real.log N ^ K⌋₊ := fun _ hq => by
    obtain ⟨hq, hle⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hq).1, Nat.le_floor hle⟩
  refine (Finset.sum_le_sum (g := fun _ => T) ?_).trans ?_
  · intro q hq
    obtain ⟨hq, hle⟩ := Finset.mem_filter.mp hq
    have hq0 : 0 < q := (Finset.mem_Icc.mp hq).1
    let : NeZero q := ⟨hq0.ne'⟩
    have hc : (primitiveSet q).card ≤ q := by
      refine (Finset.card_le_univ _).trans ?_
      rw [← Nat.card_eq_fintype_card, card_eq_totient_of_hasEnoughRootsOfUnity]
      exact Nat.totient_le _
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < q), mul_comm T]
    refine (Finset.sum_le_card_nsmul _ _ _ (h q hq hle)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hT
  · rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hT
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
    exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (pow_nonneg hL.le _))

private theorem large_mass {N B K : ℕ} (hL : 0 < Real.log N)
    (h : (∑ q ∈ moduli N, primMass N q) ≤ N * Real.log N ^ B) :
    ∑ q ∈ (moduli N).filter (fun q : ℕ => ¬ (q : ℝ) ≤ Real.log N ^ K), primMass N q / q ≤
      N * Real.log N ^ B / Real.log N ^ K := by
  calc
    _ ≤ ∑ q ∈ (moduli N).filter (fun q : ℕ => ¬ (q : ℝ) ≤ Real.log N ^ K),
        primMass N q / Real.log N ^ K := by
      exact Finset.sum_le_sum fun q hq => div_le_div_of_nonneg_left (primMass_nonneg _ _)
        (by positivity) (not_le.mp (Finset.mem_filter.mp hq).2).le
    _ ≤ _ := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right ((Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun _ _ _ => primMass_nonneg _ _)).trans h)
        (by positivity)

private theorem prim_cancellation (A : ℕ) : ∃ᶠ N : ℕ in atTop,
    ∑ d ∈ moduli N, primMass N d / d ≤ (N : ℝ) / Real.log N ^ A := by
  obtain ⟨B, hB⟩ := cover_primes
  let K := B + (A + 1)
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ((small_twist (K + (A + 1)) K).and_eventually
    (hB.and (hlog.eventually (eventually_ge_atTop 2)))).mono ?_
  rintro N ⟨hs, hc, hl⟩
  change 2 ≤ Real.log N at hl
  have hL : 0 < Real.log N := by linarith
  have hsmall := small_mass (by positivity) hL hs
  have hlarge := large_mass (K := K) hL hc
  rw [← Finset.sum_filter_add_sum_filter_not (moduli N) (fun q : ℕ => (q : ℝ) ≤ Real.log N ^ K)]
  refine (add_le_add hsmall hlarge).trans ?_
  have hsimp : Real.log N ^ K * (N / Real.log N ^ (K + (A + 1))) =
      (N : ℝ) / Real.log N ^ (A + 1) := by rw [pow_add (Real.log N) K]; field_simp
  have hsimp' : (N : ℝ) * Real.log N ^ B / Real.log N ^ K =
      (N : ℝ) / Real.log N ^ (A + 1) := by unfold K; rw [pow_add]; field_simp
  rw [hsimp, hsimp', ← two_mul, pow_succ]
  field_simp
  nlinarith

private theorem moduli_le {N q : ℕ} (hq : q ∈ moduli N) : q ≤ N :=
  (Finset.mem_Icc.mp hq).2.trans
    ((Nat.sqrt_le_self _).trans ((Nat.sqrt_le_self _).trans
      ((Nat.sqrt_le_self _).trans (Nat.sqrt_le_self _))))

private theorem lift_character_sum (N : ℕ) :
    (∑ q ∈ moduli N, allMass N q / q) ≤
      (∑ d ∈ moduli N, primMass N d / d) * (1 + Real.log N) := by
  have hsum : (∑ m ∈ Finset.Icc 1 N, 1 / (m : ℝ)) ≤ 1 + Real.log N := by
    simpa using MetaMathlibExt.DirichletPolynomial.sum_divisor_pow_div_le 0 N
  calc
    _ ≤ ∑ q ∈ moduli N, ∑ d ∈ q.divisors, primMass N d / q := by
      refine Finset.sum_le_sum fun q hq => ?_
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right
        (allMass_le_divisor_sum (Finset.mem_Icc.mp hq).1 (moduli_le hq)) (by positivity)
    _ ≤ (∑ d ∈ moduli N, primMass N d / d) * ∑ m ∈ Finset.Icc 1 N, 1 / (m : ℝ) := by
      rw [Finset.sum_sigma', Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_le_sum_of_injOn (fun x : Σ _ : ℕ, ℕ => (x.2, x.1 / x.2)) ?_ ?_ ?_ ?_
      · rintro ⟨q, d⟩ hx ⟨r, e⟩ hy heq
        obtain ⟨rfl, hqr⟩ : d = e ∧ q / d = r / e := by simpa using heq
        have hdq : d ∣ q := (Nat.mem_divisors.mp (Finset.mem_sigma.mp hx).2).1
        have hdr : d ∣ r := (Nat.mem_divisors.mp (Finset.mem_sigma.mp hy).2).1
        have : q = r := by rw [← Nat.div_mul_cancel hdq, hqr, Nat.div_mul_cancel hdr]
        subst r
        rfl
      · intro y hy
        obtain ⟨⟨q, d⟩, h, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨hq, hd⟩ := Finset.mem_sigma.mp h
        have hd0 := Nat.pos_of_mem_divisors hd
        have hdq := Nat.divisor_le hd
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
          ⟨hd0, hdq.trans (Finset.mem_Icc.mp hq).2⟩, Finset.mem_Icc.mpr
            ⟨Nat.div_pos hdq hd0, (Nat.div_le_self _ _).trans (moduli_le hq)⟩⟩
      · rintro ⟨q, d⟩ hx
        have hdq : d ∣ q := (Nat.mem_divisors.mp (Finset.mem_sigma.mp hx).2).1
        change primMass N d / q ≤ primMass N d / d * (1 / ((q / d : ℕ) : ℝ))
        rw [div_mul_div_comm, mul_one, ← Nat.cast_mul, Nat.mul_div_cancel' hdq]
      · exact fun y _ _ => mul_nonneg (div_nonneg (primMass_nonneg _ _) (by positivity))
          (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum
      (Finset.sum_nonneg fun _ _ => div_nonneg (primMass_nonneg _ _) (by positivity))

private theorem trivial_residue_error {N q : ℕ} (hq : 0 < q) (hqN : q ≤ N) (b : ℕ) :
    |(((block N).filter fun p => p ≡ b [MOD q]).card : ℝ) - (block N).card * density q b| ≤
      3 * N / (q.totient : ℝ) := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hblock : (block N).card ≤ N := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Nat.card_Ioc]
    omega
  have hcount : ((block N).filter fun p => p ≡ b [MOD q]).card * q.totient ≤ 3 * N := by
    have hsub : (block N).filter (fun p => p ≡ b [MOD q]) ⊆
        (Finset.range (2 * N + 1)).filter (fun p => p ≡ b [MOD q]) := by
      intro p hp
      obtain ⟨hpp, hmod⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpp).1).2), hmod⟩
    have hdiv := Finset.card_le_card hsub
    rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hq] at hdiv
    refine (Nat.mul_le_mul hdiv (Nat.totient_le q)).trans ?_
    rw [Nat.add_mul]
    have hd := Nat.div_add_mod (2 * N + 1) q
    rw [Nat.mul_comm q] at hd
    split <;> simp only [one_mul, zero_mul] <;> omega
  have hpos : 0 ≤ density q b := by unfold density; split <;> positivity
  have hd : density q b ≤ (q.totient : ℝ)⁻¹ := by unfold density; split <;> simp [hφ.le]
  rw [abs_le]
  constructor
  · have hu : ((block N).card : ℝ) * density q b ≤ 3 * N / (q.totient : ℝ) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul (by exact_mod_cast (show (block N).card ≤ 3 * N by omega)) hd hpos
        (by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) ((block N).filter fun p => p ≡ b [MOD q]).card]
  · refine (sub_le_self _ (mul_nonneg (by positivity) hpos)).trans ?_
    rw [le_div_iff₀ hφ]
    exact_mod_cast hcount

private theorem totient_bound {N q : ℕ} (hq : 0 < q) (hqN : q ≤ N)
    (hL : 3 ≤ Real.log N) (hL' : (Real.log 2)⁻¹ + 1 ≤ Real.log N) :
    (q : ℝ) ≤ Real.log N ^ 2 * q.totient := by
  have hlog : Real.log q ≤ Real.log N :=
    Real.log_le_log (by positivity) (by exact_mod_cast hqN)
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnat : (Nat.log 2 q : ℝ) ≤ Real.log N * (Real.log 2)⁻¹ := by
    refine (Real.natLog_le_logb q 2).trans ?_
    rw [Real.logb, Nat.cast_ofNat, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hlog (by positivity)
  refine (Nat.totient_mul_one_add_log_ge q hq).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  nlinarith only [hL, hnat, mul_le_mul_of_nonneg_right hL' (by linarith : 0 ≤ Real.log N)]

private theorem residue_square_bound {N q : ℕ} (hq : 0 < q)
    (ht : (q : ℝ) ≤ Real.log N ^ 2 * q.totient) :
    (q : ℝ) * min (allMass N q / q.totient) (3 * N / q.totient) ^ 2 ≤
      (allMass N q / q) * (3 * N * (Real.log N ^ 2) ^ 2) := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hm : 0 ≤ allMass N q := by unfold allMass; positivity
  have hq' : (0 : ℝ) < q := by positivity
  have hmin : 0 ≤ min (allMass N q / q.totient) (3 * N / q.totient) := by positivity
  have hratio := (div_le_iff₀ hφ).mpr ht
  calc
    _ ≤ (q : ℝ) * ((allMass N q / q.totient) * (3 * N / q.totient)) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (min_le_left _ _) (min_le_right _ _)
        hmin (by positivity)) hq'.le
    _ = (allMass N q / q) * (3 * N * ((q : ℝ) / q.totient) ^ 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hratio _) (by positivity)) (by positivity)

private theorem prime_dispersion (A : ℕ) : ∃ᶠ N in atTop, Dispersion N A := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ((prim_cancellation (2 * A + 7)).and_eventually
    ((hlog.eventually (eventually_ge_atTop 3)).and
      (hlog.eventually (eventually_ge_atTop ((Real.log 2)⁻¹ + 1))))).mono ?_
  rintro N ⟨hmain, hL, hL'⟩
  change 3 ≤ Real.log N at hL
  have hpos : 0 < Real.log N := by linarith
  refine ⟨fun q => min (allMass N q / q.totient) (3 * N / q.totient), fun q hq b => ?_, ?_⟩
  · have hp := (Finset.mem_Icc.mp hq).1
    exact le_min (residue_error_le hp (moduli_le hq) b) (trivial_residue_error hp (moduli_le hq) b)
  calc
    _ ≤ ∑ q ∈ moduli N, (allMass N q / q) * (3 * N * (Real.log N ^ 2) ^ 2) := by
      refine Finset.sum_le_sum fun q hq => ?_
      have hp := (Finset.mem_Icc.mp hq).1
      exact residue_square_bound hp (totient_bound hp (moduli_le hq) hL hL')
    _ ≤ ((N : ℝ) / Real.log N ^ (2 * A + 7) * Real.log N ^ 2) *
        (Real.log N * N * (Real.log N ^ 2) ^ 2) := by
      rw [← Finset.sum_mul]
      refine mul_le_mul ((lift_character_sum N).trans ?_) ?_ (by positivity) (by positivity)
      · exact mul_le_mul hmain (by nlinarith) (by positivity) (by positivity)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL (by positivity))
          (by positivity)
    _ = _ := by
      rw [pow_add, Nat.mul_comm 2 A, pow_mul]
      field_simp

end CharacterSums

private theorem large_dimension : ∃ k : ℕ, 10000000 ≤ (harmonic k : ℝ) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨k, hk⟩ := (hlog.eventually (eventually_ge_atTop 10000000)).exists
  exact ⟨k, hk.trans ((log_mono_nat (Nat.le_succ k)).trans (log_add_one_le_harmonic k))⟩

private def roots (N : ℕ) := Finset.Icc 1 (cutoff N).sqrt

private def period (x : ℕ × ℕ) := Nat.lcm x.1 x.2

private def fibre (N q : ℕ) := ((roots N) ×ˢ (roots N)).filter fun x => period x = q

private noncomputable def crossTerm (u : ℕ → ℕ → ℝ) (x : ℕ × ℕ) (a : ℕ) :=
  u x.1 (a % x.1) * u x.2 (a % x.2)

private noncomputable def squareCoeffs (N : ℕ) (u : ℕ → ℕ → ℝ) (q a : ℕ) :=
  ∑ x ∈ fibre N q, crossTerm u x a

private noncomputable def localForm (N : ℕ) (u f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ x ∈ (roots N) ×ˢ (roots N),
    ∑ a ∈ Finset.range (period x), crossTerm u x a * f (period x) a

private theorem period_mem {N : ℕ} {x : ℕ × ℕ} (hx : x ∈ (roots N) ×ˢ (roots N)) :
    period x ∈ moduli N := by
  obtain ⟨hd, he⟩ := Finset.mem_product.mp hx
  obtain ⟨hd0, hd1⟩ := Finset.mem_Icc.mp hd
  obtain ⟨he0, he1⟩ := Finset.mem_Icc.mp he
  have hle : period x ≤ x.1 * x.2 := Nat.le_of_dvd (Nat.mul_pos hd0 he0)
    (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
  exact Finset.mem_Icc.mpr ⟨Nat.lcm_pos hd0 he0,
    hle.trans ((Nat.mul_le_mul hd1 he1).trans (Nat.sqrt_le _))⟩

private theorem square_weight (N : ℕ) (u : ℕ → ℕ → ℝ) (n : ℕ) :
    weight N (squareCoeffs N u) n = (∑ d ∈ roots N, u d (n % d)) ^ 2 := by
  rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
  unfold weight squareCoeffs fibre
  refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to (fun _ h => period_mem h)
    (fun x => crossTerm u x n))
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun x hx => ?_
  rw [← (Finset.mem_filter.mp hx).2, crossTerm, period, Nat.mod_mod_of_dvd _ (Nat.dvd_lcm_left _ _),
    Nat.mod_mod_of_dvd _ (Nat.dvd_lcm_right _ _)]
  rfl

private theorem square_average (N : ℕ) (u f : ℕ → ℕ → ℝ) :
    ∑ q ∈ moduli N, ∑ a ∈ Finset.range q, squareCoeffs N u q a * f q a =
      localForm N u f := by
  unfold localForm squareCoeffs fibre
  rw [← Finset.sum_fiberwise_of_maps_to (fun _ h => period_mem h)
    (fun x => ∑ a ∈ Finset.range (period x), crossTerm u x a * f (period x) a)]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]

private theorem cross_mass_le {u : ℕ → ℕ → ℝ} {x : ℕ × ℕ} (hd : 0 < x.1) (he : 0 < x.2) :
    ∑ a ∈ Finset.range (period x), |crossTerm u x a| ≤ mass u x.1 * mass u x.2 := by
  unfold mass
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_le_sum_of_injOn (fun a => (a % x.1, a % x.2)) ?_ ?_ ?_ ?_
  · intro a ha b hb hab
    have hmod : a ≡ b [MOD period x] :=
      Nat.modEq_and_modEq_iff_modEq_lcm.mp ⟨congrArg Prod.fst hab, congrArg Prod.snd hab⟩
    rwa [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp ha),
      Nat.mod_eq_of_lt (Finset.mem_range.mp hb)] at hmod
  · intro y hy
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a hd),
      Finset.mem_range.mpr (Nat.mod_lt a he)⟩
  · intro a _
    exact le_of_eq (abs_mul _ _)
  · exact fun _ _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)

private theorem fibre_dvd {N q : ℕ} {x : ℕ × ℕ} (hx : x ∈ fibre N q) : x.1 ∣ q ∧ x.2 ∣ q := by
  rw [← (Finset.mem_filter.mp hx).2]
  exact ⟨Nat.dvd_lcm_left _ _, Nat.dvd_lcm_right _ _⟩

private theorem fibre_card_le {N q : ℕ} (hq : q ≠ 0) :
    (fibre N q).card ≤ q.divisors.card ^ 2 := by
  rw [sq, ← Finset.card_product]
  exact Finset.card_le_card fun x hx => Finset.mem_product.mpr
    ⟨Nat.mem_divisors.mpr ⟨(fibre_dvd hx).1, hq⟩, Nat.mem_divisors.mpr ⟨(fibre_dvd hx).2, hq⟩⟩

private theorem square_mass_le {N q C : ℕ} {u : ℕ → ℕ → ℝ} (hq : 0 < q) (hL : 0 ≤ Real.log N)
    (hu : ∀ d ∈ roots N, mass u d ≤ (d.divisors.card : ℝ) ^ C * Real.log N ^ C) :
    mass (squareCoeffs N u) q ≤ (q.divisors.card : ℝ) ^ (2 + C * 2) * Real.log N ^ (C * 2) := by
  let B := (q.divisors.card : ℝ) ^ C * Real.log N ^ C
  have hm : ∀ d ∈ roots N, d ∣ q → mass u d ≤ B := by
    intro d hd hdq
    refine (hu d hd).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ C)
      (pow_nonneg hL _))
    exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hq.ne' hdq)
  calc
    _ ≤ ∑ a ∈ Finset.range q, ∑ x ∈ fibre N q, |crossTerm u x a| :=
      Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ fibre N q, B * B := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun x hx => ?_
      obtain ⟨hd, he⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
      have hcross := cross_mass_le (u := u) (x := x) (Finset.mem_Icc.mp hd).1
        (Finset.mem_Icc.mp he).1
      rw [(Finset.mem_filter.mp hx).2] at hcross
      exact hcross.trans (mul_le_mul (hm _ hd (fibre_dvd hx).1) (hm _ he (fibre_dvd hx).2)
        (by unfold mass; positivity) (by unfold B; positivity))
    _ ≤ (q.divisors.card : ℝ) ^ 2 * (B * B) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast fibre_card_le (N := N) hq.ne')
        (mul_self_nonneg B)
    _ = _ := by rw [pow_add, pow_mul, pow_mul, ← sq B]; unfold B; ring

private theorem square_size (C : ℕ) : ∃ A : ℕ, ∀ᶠ N : ℕ in atTop, ∀ u : ℕ → ℕ → ℝ,
    (∀ d ∈ roots N, mass u d ≤ (d.divisors.card : ℝ) ^ C * Real.log N ^ C) →
    (∑ q ∈ moduli N, mass (squareCoeffs N u) q ^ 2 / q) ≤ (Real.log N ^ A) ^ 2 := by
  let r := (2 + C * 2) * 2
  refine ⟨2 ^ r + C * 2, ?_⟩
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (eventually_ge_atTop 2)] with N hl u hu
  change 2 ≤ Real.log N at hl
  have hL : 0 ≤ Real.log N := by linarith
  have hsub : moduli N ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc le_rfl
    ((Nat.sqrt_le_self _).trans ((Nat.sqrt_le_self _).trans
      ((Nat.sqrt_le_self _).trans (Nat.sqrt_le_self _))))
  calc
    _ ≤ ∑ q ∈ moduli N, ((q.divisors.card : ℝ) ^ r / q) * (Real.log N ^ (C * 2)) ^ 2 := by
      refine Finset.sum_le_sum fun q hq => ?_
      rw [div_mul_eq_mul_div, show r = (2 + C * 2) * 2 from rfl, pow_mul, ← mul_pow]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by unfold mass; positivity)
        (square_mass_le (Finset.mem_Icc.mp hq).1 hL hu) 2) (by positivity)
    _ ≤ (1 + Real.log N) ^ (2 ^ r : ℕ) * (Real.log N ^ (C * 2)) ^ 2 := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right ((Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => by positivity)).trans
          (MetaMathlibExt.DirichletPolynomial.sum_divisor_pow_div_le r N)) (sq_nonneg _)
    _ ≤ _ := by
      rw [pow_add, mul_pow, ← pow_mul (Real.log N) (2 ^ r) 2, Nat.mul_comm (2 ^ r) 2,
        pow_mul (Real.log N) 2]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by nlinarith) _)
        (sq_nonneg _)

section Sieve

private theorem residue_class {g W : ℕ} {H : Finset ℕ} (hW : W ≠ 0)
    (hadm : ∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ h ∈ H, ¬ p ∣ g * n + h) :
    ∃ v : ℕ, g ∣ v ∧ ∀ h ∈ H, (v + h).Coprime W := by
  classical
  have hall : ∀ p : ℕ, ∃ n : ℕ, p.Prime → ∀ h ∈ H, ¬ p ∣ g * n + h := by
    intro p
    by_cases hp : p.Prime
    · obtain ⟨n, hn⟩ := hadm p hp
      exact ⟨n, fun _ => hn⟩
    exact ⟨0, fun h => (hp h).elim⟩
  choose r hr using hall
  obtain ⟨n, hn⟩ := Nat.chineseRemainderOfFinset r id W.primeFactors
    (fun _ hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
    (fun _ hp _ hq hne => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hne)
  refine ⟨g * n, dvd_mul_right _ _, fun h hh => Nat.coprime_of_dvd fun p hp hph hpW => ?_⟩
  have hmod : n ≡ r p [MOD p] := hn p (Nat.mem_primeFactors.mpr ⟨hp, hpW, hW⟩)
  exact hr p hp h hh (Nat.modEq_zero_iff_dvd.mp (((hmod.mul_left g).add_right h).symm.trans
    hph.modEq_zero_nat))

private theorem localForm_scale (N : ℕ) (u f : ℕ → ℕ → ℝ) (s : ℝ) :
    localForm N (fun q a => s * u q a) f = s ^ 2 * localForm N u f := by
  unfold localForm
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  unfold crossTerm
  ring

section DiscreteProfile

private def vectors (n : ℕ) (S : Finset ℕ) := Fintype.piFinset fun _ : Fin n => S

private noncomputable def vectorMass {n : ℕ} (a : ℕ → ℝ) (v : Fin n → ℕ) := ∏ i, a (v i)

private theorem vector_sum (n : ℕ) (S : Finset ℕ) (a : ℕ → ℝ) :
    ∑ v ∈ vectors n S, vectorMass a v = (∑ r ∈ S, a r) ^ n := by
  rw [vectors]
  simp only [vectorMass, Finset.sum_prod_piFinset S (fun _ : Fin n => a),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem vector_nonneg {n : ℕ} {S : Finset ℕ} {a : ℕ → ℝ} (ha : ∀ r ∈ S, 0 ≤ a r)
    {v : Fin n → ℕ} (hv : v ∈ vectors n S) : 0 ≤ vectorMass a v :=
  Finset.prod_nonneg fun i _ => ha _ (Fintype.mem_piFinset.mp hv i)

private noncomputable def proportion (W : ℕ) := (W.totient : ℝ) / W

private theorem proportion_bounds {W : ℕ} (hW : 0 < W) :
    0 < proportion W ∧ proportion W ≤ 1 := by
  have hφ := Nat.totient_pos.mpr hW
  rw [proportion]
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.totient_le W)⟩

private noncomputable def excess (W n : ℕ) : ℝ :=
  (if W.Coprime (n + 1) then 1 else 0) - proportion W

private theorem excess_block {W : ℕ} (hW : 0 < W) (k : ℕ) :
    ∑ n ∈ Finset.Ico k (k + W), excess W n = 0 := by
  unfold excess
  rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left,
    nsmul_eq_mul, proportion, mul_div_cancel₀ _ (by positivity : (W : ℝ) ≠ 0),
    Finset.sum_Ico_add' (fun n => if W.Coprime n then (1 : ℝ) else 0) k (k + W) (c := 1),
    add_right_comm k W 1, Finset.sum_boole, Nat.filter_coprime_Ico_eq_totient, sub_self]

private theorem excess_bound {W : ℕ} (hW : 0 < W) (T : ℕ) :
    |∑ n ∈ Finset.range T, excess W n| ≤ W := by
  induction T using Nat.strong_induction_on with
  | ind T ih =>
    by_cases hT : T < W
    · have hp := proportion_bounds hW
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _n ∈ Finset.range T, (1 : ℝ) := by
          refine Finset.sum_le_sum fun n _ => ?_
          unfold excess
          split <;> rw [abs_le] <;> constructor <;> linarith [hp.1, hp.2]
        _ ≤ _ := by simpa using (Nat.cast_le (α := ℝ)).mpr hT.le
    · have h := Finset.sum_range_add_sum_Ico (excess W) (Nat.sub_le T W)
      rw [show Finset.Ico (T - W) T = Finset.Ico (T - W) (T - W + W) by
        rw [Nat.sub_add_cancel (not_lt.mp hT)], excess_block hW, add_zero] at h
      rw [← h]
      exact ih _ (by omega)

private noncomputable def invNext (n : ℕ) := (1 : ℝ) / (n + 1)

private theorem invNext_pos (n : ℕ) : 0 < invNext n := by unfold invNext; positivity

private theorem weighted_excess {W : ℕ} (hW : 0 < W) (T : ℕ) :
    |∑ n ∈ Finset.range T, invNext n * excess W n| ≤ W := by
  have hv : ∑ n ∈ Finset.range (T - 1), |invNext (n + 1) - invNext n| =
      1 - invNext (T - 1) := by
    have h0 : invNext 0 = 1 := by norm_num [invNext]
    have hmono (n : ℕ) : invNext (n + 1) ≤ invNext n := by
      unfold invNext
      exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
    simp_rw [abs_of_nonpos (sub_nonpos.mpr (hmono _)), Finset.sum_neg_distrib,
      Finset.sum_range_sub, h0, neg_sub]
  have he := Finset.sum_range_by_parts invNext (excess W) T
  simp only [smul_eq_mul] at he
  rw [he]
  refine (abs_sub _ _).trans ?_
  calc
    _ ≤ invNext (T - 1) * W + ∑ i ∈ Finset.range (T - 1),
        |invNext (i + 1) - invNext i| * W := by
      rw [abs_mul, abs_of_pos (invNext_pos _)]
      refine add_le_add (mul_le_mul_of_nonneg_left (excess_bound hW T) (invNext_pos _).le)
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_))
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (excess_bound hW _) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, hv]; ring

private noncomputable def rough (W : ℕ) (t : ℝ) :=
  (Finset.Icc 1 ⌊Real.exp t⌋₊).filter W.Coprime

private theorem rough_harmonic {W : ℕ} (hW : 0 < W) {t : ℝ} (ht : 0 ≤ t) :
    |(∑ n ∈ rough W t, (1 : ℝ) / n) - proportion W * t| ≤ W + 1 := by
  let T := ⌊Real.exp t⌋₊
  have ha : (∑ n ∈ rough W t, (1 : ℝ) / n) = ∑ n ∈ Finset.range T,
      invNext n * (if W.Coprime (n + 1) then 1 else 0) := by
    rw [rough, Finset.sum_filter, Finset.range_eq_Ico]
    have hshift := Finset.sum_Ico_add'
      (fun n : ℕ => if W.Coprime n then (1 : ℝ) / n else 0) 0 T (c := 1)
    rw [Finset.Ico_add_one_right_eq_Icc] at hshift
    simpa [invNext, mul_ite, T] using hshift.symm
  have hh : (∑ n ∈ Finset.range T, invNext n) = (harmonic T : ℝ) := by
    simp [harmonic, invNext, one_div]
  have h1 : t ≤ (harmonic T : ℝ) := by
    simpa [T] using log_le_harmonic_floor (Real.exp t) (Real.exp_pos _).le
  have h2 : (harmonic T : ℝ) ≤ 1 + t := by
    simpa [T] using harmonic_floor_le_one_add_log (Real.exp t) (Real.one_le_exp_iff.mpr ht)
  have he := weighted_excess hW T
  simp only [excess, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hh, ← ha] at he
  have hα := proportion_bounds hW
  have hrem := mul_le_mul_of_nonneg_left h2 hα.1.le
  have hrem' := mul_le_mul_of_nonneg_left h1 hα.1.le
  rw [abs_le] at he ⊢
  constructor <;> linarith only [he.1, he.2, hrem, hrem', hα.2]

-- Each logarithmic bin contributes comparable reciprocal mass. The profile 1/j has
-- bounded sum of squares but harmonic sum, giving the gain in `sum_scores`.
private noncomputable def bin (δ : ℝ) (r : ℕ) := max 1 ⌈Real.log r / δ⌉₊

private noncomputable def profile (δ : ℝ) (r : ℕ) := (bin δ r : ℝ)⁻¹

private theorem bin_mono (δ : ℝ) (hδ : 0 < δ) : Monotone (bin δ) := by
  intro a b hab
  exact max_le_max le_rfl (Nat.ceil_mono (div_le_div_of_nonneg_right (log_mono_nat hab) hδ.le))

private theorem profile_bounds (δ : ℝ) (r : ℕ) : 0 < profile δ r ∧ profile δ r ≤ 1 := by
  have h : 1 ≤ bin δ r := le_max_left _ _
  exact ⟨inv_pos.mpr (by exact_mod_cast h), inv_le_one_of_one_le₀ (by exact_mod_cast h)⟩

private theorem profile_anti {δ : ℝ} (hδ : 0 < δ) : Antitone (profile δ) := by
  intro a b hab
  have h : 1 ≤ bin δ a := le_max_left _ _
  exact inv_anti₀ (by positivity) (Nat.cast_le.mpr (bin_mono δ hδ hab))

private theorem bin_le_iff {r j : ℕ} {δ : ℝ} (hδ : 0 < δ) (hj : 1 ≤ j) :
    bin δ r ≤ j ↔ Real.log r ≤ j * δ := by
  rw [bin, max_le_iff, and_iff_right hj, Nat.ceil_le, div_le_iff₀ hδ]

private theorem mem_rough {W r : ℕ} {t : ℝ} :
    r ∈ rough W t ↔ 0 < r ∧ W.Coprime r ∧ Real.log r ≤ t := by
  rw [rough, Finset.mem_filter, Finset.mem_Icc, Nat.le_floor_iff (Real.exp_pos t).le]
  by_cases h : 0 < r
  · rw [← Real.log_le_iff_le_exp (by positivity : (0 : ℝ) < r)]
    exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩
  · simp [Nat.eq_zero_of_not_pos h]

private noncomputable def binMass (W k : ℕ) (δ : ℝ) (j : ℕ) :=
  ∑ r ∈ (rough W (k * δ)).filter (fun r => bin δ r = j), (1 : ℝ) / r

private theorem bin_initial {W k : ℕ} {δ : ℝ} (hδ : 0 < δ) (hk : 1 ≤ k) :
    binMass W k δ 1 = ∑ r ∈ rough W δ, (1 : ℝ) / r := by
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext r
  rw [Finset.mem_filter, mem_rough, mem_rough]
  have he : bin δ r = 1 ↔ Real.log r ≤ δ := by
    rw [le_antisymm_iff, and_iff_left (show 1 ≤ bin δ r from le_max_left _ _),
      bin_le_iff hδ le_rfl, Nat.cast_one, one_mul]
  rw [he]
  have hle : δ ≤ k * δ := le_mul_of_one_le_left hδ.le (by exact_mod_cast hk)
  exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1, h.2.2.trans hle⟩, h.2.2⟩⟩

private theorem bin_succ {W k j : ℕ} {δ : ℝ} (hδ : 0 < δ) (hj : 1 ≤ j) (hjk : j + 1 ≤ k) :
    binMass W k δ (j + 1) = (∑ r ∈ rough W ((j + 1 : ℝ) * δ), (1 : ℝ) / r) -
      ∑ r ∈ rough W (j * δ), (1 : ℝ) / r := by
  let S := rough W (((j : ℝ) + 1) * δ)
  have hle : ((j : ℝ) + 1) * δ ≤ k * δ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hjk) hδ.le
  have hsub : rough W (j * δ) ⊆ S := fun r hr => by
    obtain ⟨hr, hc, he⟩ := mem_rough.mp hr
    exact mem_rough.mpr ⟨hr, hc, he.trans (by linarith)⟩
  rw [← Finset.sum_sdiff_eq_sub hsub]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext r
  rw [Finset.mem_filter, Finset.mem_sdiff, mem_rough, mem_rough, mem_rough,
    show bin δ r = j + 1 ↔ bin δ r ≤ j + 1 ∧ ¬bin δ r ≤ j by omega,
    bin_le_iff hδ (Nat.succ_pos _), bin_le_iff hδ hj, Nat.cast_succ]
  constructor
  · rintro ⟨⟨hr, hc, -⟩, hu, hl⟩
    exact ⟨⟨hr, hc, hu⟩, fun h => hl h.2.2⟩
  · rintro ⟨⟨hr, hc, hu⟩, hn⟩
    exact ⟨⟨hr, hc, hu.trans hle⟩, hu, fun hl => hn ⟨hr, hc, hl⟩⟩

private theorem bin_bounds {W k : ℕ} {δ : ℝ} (hW : 0 < W) (hδ : 0 < δ)
    (hlarge : 4 * ((W : ℝ) + 1) ≤ proportion W * δ) (j : ℕ) (hj : j ∈ Finset.Icc 1 k) :
    proportion W * δ / 2 ≤ binMass W k δ j ∧ binMass W k δ j ≤ 2 * proportion W * δ := by
  obtain ⟨hj, hjk⟩ := Finset.mem_Icc.mp hj
  by_cases he : j = 1
  · subst j
    rw [bin_initial hδ hjk]
    have h := abs_le.mp (rough_harmonic hW hδ.le)
    constructor <;> linarith [h.1, h.2]
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [bin_succ hδ (by omega) hjk]
  have h₁ := abs_le.mp (rough_harmonic hW (by positivity : 0 ≤ (i : ℝ) * δ))
  have h₂ := abs_le.mp (rough_harmonic hW (by positivity : 0 ≤ ((i : ℝ) + 1) * δ))
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, hlarge, Nat.cast_nonneg (α := ℝ) W]

private theorem profile_sum {k W : ℕ} {δ : ℝ} (hδ : 0 < δ) (hk : 1 ≤ k) (s : ℕ) :
    (∑ r ∈ rough W (k * δ), profile δ r ^ s / r) =
      ∑ j ∈ Finset.Icc 1 k, ((j : ℝ)⁻¹) ^ s * binMass W k δ j := by
  have hmap : ∀ r ∈ rough W (k * δ), bin δ r ∈ Finset.Icc 1 k := fun r hr =>
    Finset.mem_Icc.mpr ⟨le_max_left _ _, (bin_le_iff hδ hk).mpr (mem_rough.mp hr).2.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap (fun r => profile δ r ^ s / r)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [binMass, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [profile, (Finset.mem_filter.mp hr).2, ← mul_div_assoc, mul_one]

private theorem sum_square_inv (k : ℕ) : ∑ j ∈ Finset.Icc 1 k, ((j : ℝ)⁻¹) ^ 2 ≤ 2 := by
  rw [show Finset.Icc 1 k = Finset.Ioo 0 (k + 1) by ext; simp; omega]
  simpa using sum_Ioo_inv_sq_le (α := ℝ) 0 (k + 1)

private noncomputable def squareMass (δ : ℝ) (r : ℕ) := profile δ r ^ 2 / r
private noncomputable def linearMass (δ : ℝ) (r : ℕ) := profile δ r / r

private theorem profile_bounds_sums {W k : ℕ} {δ : ℝ} (hW : 0 < W) (hk : 1 ≤ k) (hδ : 0 < δ)
    (hlarge : 4 * ((W : ℝ) + 1) ≤ proportion W * δ) :
    let S := rough W (k * δ)
    proportion W * δ / 2 ≤ ∑ r ∈ S, squareMass δ r ∧
    (∑ r ∈ S, squareMass δ r) ≤ 4 * proportion W * δ ∧
    proportion W * δ / 2 * harmonic k ≤ ∑ r ∈ S, linearMass δ r ∧
    (∑ r ∈ S, Real.log r * squareMass δ r) ≤ 2 * proportion W * δ ^ 2 * harmonic k := by
  intro S
  have hα := (proportion_bounds hW).1
  have hb := bin_bounds (k := k) hW hδ hlarge
  have hsum : (∑ r ∈ S, linearMass δ r) =
      ∑ j ∈ Finset.Icc 1 k, ((j : ℝ)⁻¹) * binMass W k δ j := by
    simpa only [pow_one, S, linearMass] using profile_sum (W := W) hδ hk 1
  have hH : (harmonic k : ℝ) = ∑ j ∈ Finset.Icc 1 k, (j : ℝ)⁻¹ := by
    rw [harmonic_eq_sum_Icc]; push_cast; rfl
  have hu : (∑ r ∈ S, linearMass δ r) ≤ 2 * proportion W * δ * harmonic k := by
    rw [hsum, hH, mul_comm _ (∑ _j ∈ _, _), Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hb j hj).2 (by positivity)
  have hs : (∑ r ∈ S, squareMass δ r) =
      ∑ j ∈ Finset.Icc 1 k, ((j : ℝ)⁻¹) ^ 2 * binMass W k δ j := profile_sum hδ hk 2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hs]
    have h1 := Finset.left_mem_Icc.mpr hk
    refine (hb 1 h1).1.trans ?_
    have hb1 := Finset.single_le_sum (f := fun j : ℕ => ((j : ℝ)⁻¹) ^ 2 * binMass W k δ j)
      (fun j _ => by unfold binMass; positivity) h1
    rw [Nat.cast_one, inv_one, one_pow, one_mul] at hb1
    exact hb1
  · rw [hs]
    calc
      _ ≤ ∑ j ∈ Finset.Icc 1 k, ((j : ℝ)⁻¹) ^ 2 * (2 * proportion W * δ) :=
        Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hb j hj).2 (by positivity)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact (mul_le_mul_of_nonneg_right (sum_square_inv k) (by positivity)).trans_eq (by ring)
  · rw [hsum, hH, mul_comm _ (∑ _j ∈ _, _), Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hb j hj).1 (by positivity)
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_left hu hδ.le).trans_eq (by ring))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    have hj : 1 ≤ bin δ r := le_max_left _ _
    have hr0 := (mem_rough.mp hr).1
    have hj0 : (0 : ℝ) < bin δ r := by exact_mod_cast hj
    have he := (bin_le_iff (r := r) hδ hj).mp le_rfl
    unfold linearMass squareMass profile
    field_simp
    linarith

private noncomputable def gridMass (δ : ℝ) (e r : ℕ) := profile δ r ^ e / r

private theorem gridMass_nonneg (δ : ℝ) (e r : ℕ) : 0 ≤ gridMass δ e r :=
  div_nonneg (pow_nonneg (profile_bounds δ r).1.le _) (Nat.cast_nonneg _)

private theorem grid_divisor {W d : ℕ} {δ t : ℝ} (hd : 0 < d) (hδ : 0 < δ) (e : ℕ) :
    (∑ r ∈ rough W t with d ∣ r, gridMass δ e r) ≤ (∑ r ∈ rough W t, gridMass δ e r) / d := by
  rw [Finset.sum_div]
  refine Finset.sum_le_sum_of_injOn (fun r => r / d) ?_ ?_ ?_
    (fun _ _ _ => div_nonneg (gridMass_nonneg _ _ _) (by positivity))
  · intro a ha b hb hab
    change a / d = b / d at hab
    rw [← Nat.div_mul_cancel (Finset.mem_filter.mp ha).2, hab,
      Nat.div_mul_cancel (Finset.mem_filter.mp hb).2]
  · intro r hr
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hr, hdv⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn0, hc, hl⟩ := mem_rough.mp hr
    exact mem_rough.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn0 hdv) hd,
      hc.of_dvd_right (Nat.div_dvd_of_dvd hdv), (log_mono_nat (Nat.div_le_self _ _)).trans hl⟩
  · intro r hr
    have hdv := (Finset.mem_filter.mp hr).2
    unfold gridMass
    rw [show profile δ (r / d) ^ e / ((r / d : ℕ) : ℝ) / d =
      profile δ (r / d) ^ e / (((r / d : ℕ) : ℝ) * d) by ring,
      ← Nat.cast_mul, Nat.div_mul_cancel hdv]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (profile_bounds δ r).1.le
      (profile_anti hδ (Nat.div_le_self _ _)) e) (Nat.cast_nonneg _)

private noncomputable def penalty (k p : ℕ) (z : ℕ) :=
  (if p ^ 2 ∣ z then (1 : ℝ) else 0) + (if p ∣ z then 2 * (k : ℝ) / p else 0)

private noncomputable def collisions {ι : Type} [Fintype ι] [DecidableEq ι]
    (k p : ℕ) (v : ι → ℕ) :=
  (∑ i, penalty k p (v i)) + ∑ i, ∑ j, if i ≠ j ∧ p ∣ v i ∧ p ∣ v j then (1 : ℝ) else 0

private noncomputable def gridWeight {ι : Type} [Fintype ι] (δ : ℝ) (e v : ι → ℕ) :=
  ∏ i, gridMass δ (e i) (v i)

private theorem gridWeight_nonneg {ι : Type} [Fintype ι] (δ : ℝ) (e v : ι → ℕ) :
    0 ≤ gridWeight δ e v := Finset.prod_nonneg fun _ _ => gridMass_nonneg _ _ _

private def grid (ι : Type) [Fintype ι] [DecidableEq ι] (S : Finset ℕ) :=
  Fintype.piFinset fun _ : ι => S

private theorem gridWeight_sum {ι : Type} [Fintype ι] [DecidableEq ι] (δ : ℝ) (e : ι → ℕ)
    (S : Finset ℕ) :
    (∑ v ∈ grid ι S, gridWeight δ e v) = ∏ i, ∑ r ∈ S, gridMass δ (e i) r := by
  rw [grid, ← Finset.sum_prod_piFinset S (fun i => gridMass δ (e i))]
  rfl

private theorem grid_divisor_event {ι : Type} [Fintype ι] [DecidableEq ι] {W : ℕ} {δ t : ℝ}
    (hδ : 0 < δ)
    (e d : ι → ℕ) (hd : ∀ i, 0 < d i) :
    (∑ v ∈ grid ι (rough W t), gridWeight δ e v * (∏ i, if d i ∣ v i then (1 : ℝ) else 0)) ≤
      (∑ v ∈ grid ι (rough W t), gridWeight δ e v) / ∏ i, (d i : ℝ) := by
  let f (i : ι) (r : ℕ) := gridMass δ (e i) r * (if d i ∣ r then (1 : ℝ) else 0)
  have he : ∀ v, gridWeight δ e v * (∏ i, if d i ∣ v i then (1 : ℝ) else 0) = ∏ i, f i (v i) := by
    intro v
    unfold f gridWeight
    rw [Finset.prod_mul_distrib]
  simp_rw [he]
  rw [gridWeight_sum, grid, Finset.sum_prod_piFinset _ f, ← Finset.prod_div_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun r _ =>
    mul_nonneg (gridMass_nonneg _ _ _) (by split <;> norm_num)) ?_
  intro i _
  simpa only [f, mul_ite, mul_one, mul_zero, Finset.sum_filter] using
    (grid_divisor (W := W) (t := t) (hd i) hδ (e i))

private theorem grid_one_event {ι : Type} [Fintype ι] [DecidableEq ι] {W d : ℕ} {δ t : ℝ}
    (hδ : 0 < δ) (e : ι → ℕ) (i : ι) (hd : 0 < d) :
    (∑ v ∈ grid ι (rough W t), gridWeight δ e v * (if d ∣ v i then (1 : ℝ) else 0)) ≤
      (∑ v ∈ grid ι (rough W t), gridWeight δ e v) / d := by
  let D : ι → ℕ := fun j => if j = i then d else 1
  have hh := grid_divisor_event (W := W) (t := t) hδ e D (by intro j; unfold D; split <;> omega)
  have he (v : ι → ℕ) : (∏ j, if D j ∣ v j then (1 : ℝ) else 0) =
      (if d ∣ v i then (1 : ℝ) else 0) := by
    rw [Finset.prod_eq_single i]
    · simp [D]
    · intro j _ hji; simp [D, hji]
    · simp
  have hd' : (∏ j, (D j : ℝ)) = d := by simp [D, apply_ite Nat.cast]
  simp_rw [he, hd'] at hh
  exact hh

private theorem grid_two_event {ι : Type} [Fintype ι] [DecidableEq ι] {W p : ℕ} {δ t : ℝ}
    (hδ : 0 < δ) (e : ι → ℕ) (i j : ι) (hp : 0 < p) :
    (∑ v ∈ grid ι (rough W t), gridWeight δ e v *
      (if i ≠ j ∧ p ∣ v i ∧ p ∣ v j then (1 : ℝ) else 0)) ≤
      (∑ v ∈ grid ι (rough W t), gridWeight δ e v) / (p : ℝ) ^ 2 := by
  by_cases hij : i = j
  · simp only [hij, ne_eq, not_true_eq_false, false_and, ite_false, mul_zero, Finset.sum_const_zero]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => gridWeight_nonneg _ _ _) (sq_nonneg _)
  let D : ι → ℕ := fun a => (if a = i then p else 1) * (if a = j then p else 1)
  have hh := grid_divisor_event (W := W) (t := t) hδ e D (by
    intro l; unfold D; split_ifs <;> positivity)
  have he (v : ι → ℕ) : (∏ a, if D a ∣ v a then (1 : ℝ) else 0) =
      (if i ≠ j ∧ p ∣ v i ∧ p ∣ v j then (1 : ℝ) else 0) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Finset.prod_eq_single j]
    · by_cases h : p ∣ v i <;> simp [D, hij, Ne.symm hij, h]
    · intro a ha haj
      have hai := (Finset.mem_erase.mp ha).1
      simp [D, hai, haj]
    · simp [Ne.symm hij]
  have hd' : (∏ l, (D l : ℝ)) = (p : ℝ) ^ 2 := by
    simp only [D, Nat.cast_mul, Finset.prod_mul_distrib, apply_ite Nat.cast, Nat.cast_one]
    simp [sq]
  simp_rw [he, hd'] at hh
  exact hh

private theorem collisions_nonneg {ι : Type} [Fintype ι] [DecidableEq ι]
    (k p : ℕ) (v : ι → ℕ) : 0 ≤ collisions k p v := by
  unfold collisions penalty
  exact add_nonneg (Finset.sum_nonneg fun i _ => by split_ifs <;> positivity)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> norm_num)

private theorem collisions_bound {ι : Type} [Fintype ι] [DecidableEq ι] {W p : ℕ} {δ t : ℝ}
    (hδ : 0 < δ) (e : ι → ℕ) (k : ℕ) (hp : 0 < p) :
    let S := grid ι (rough W t)
    ∑ v ∈ S, gridWeight δ e v * collisions k p v ≤
      (∑ v ∈ S, gridWeight δ e v) *
        (Fintype.card ι * (1 + 2 * (k : ℝ) + Fintype.card ι)) / (p : ℝ) ^ 2 := by
  intro S
  let G := ∑ v ∈ S, gridWeight δ e v
  have hsingle (i : ι) : ∑ v ∈ S, gridWeight δ e v * penalty k p (v i) ≤
      G / (p : ℝ) ^ 2 + G / p * (2 * k / (p : ℝ)) := by
    have he (r : ℕ) : penalty k p r = (if p ^ 2 ∣ r then (1 : ℝ) else 0) +
        (if p ∣ r then (1 : ℝ) else 0) * (2 * k / (p : ℝ)) := by simp [penalty, ite_mul]
    simp_rw [he, mul_add, ← mul_assoc]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_right (grid_one_event hδ e i hp) (by positivity))
    simpa only [S, G, Nat.cast_pow] using grid_one_event (W := W) (t := t) hδ e i (pow_pos hp 2)
  simp only [collisions, mul_add, Finset.mul_sum]
  rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := S)]
  have hsingle' := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hsingle i)
  have hpair (i : ι) : (∑ v ∈ S, ∑ j, gridWeight δ e v *
      (if i ≠ j ∧ p ∣ v i ∧ p ∣ v j then (1 : ℝ) else 0)) ≤
      ∑ _j : ι, G / (p : ℝ) ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun j _ => grid_two_event hδ e i j hp
  refine (add_le_add hsingle' (Finset.sum_le_sum fun i _ => hpair i)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, G]
  ring

private theorem prime_loss_bound {D : ℕ} (hD : 0 < D) (P : Finset ℕ)
    (hP : ∀ p ∈ P, D < p) : (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ≤ 1 / (D : ℝ) := by
  have hsub : P ⊆ Finset.Ioc D (max D (P.sup id)) := fun p hp => Finset.mem_Ioc.mpr
    ⟨hP p hp, (Finset.le_sup (f := id) hp).trans (le_max_right _ _)⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
  simp only [one_div]
  exact (sum_Ioc_inv_sq_le_sub hD.ne' (le_max_left _ _)).trans (sub_le_self _ (by positivity))

private theorem total_collisions_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    {W D k : ℕ} {δ t : ℝ} (hδ : 0 < δ) (e : ι → ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, D < p)
    (hD : 0 < D) (hsize : 4 * Fintype.card ι * (1 + 2 * k + Fintype.card ι) ≤ D) :
    let S := grid ι (rough W t)
    ∑ v ∈ S, gridWeight δ e v * (∑ p ∈ P, collisions k p v) ≤
      (∑ v ∈ S, gridWeight δ e v) / 4 := by
  intro S
  let G := ∑ v ∈ S, gridWeight δ e v
  let C := (Fintype.card ι : ℝ) * (1 + 2 * (k : ℝ) + Fintype.card ι)
  have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ => gridWeight_nonneg _ _ _
  have hC : 0 ≤ C := by unfold C; positivity
  have hC' : 4 * C ≤ D := by unfold C; rw [← mul_assoc]; exact_mod_cast hsize
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ p ∈ P, G * C / (p : ℝ) ^ 2 := Finset.sum_le_sum fun p hp =>
      collisions_bound hδ e k (hD.trans (hP p hp))
    _ = G * C * (∑ p ∈ P, 1 / (p : ℝ) ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ G * C * (1 / (D : ℝ)) :=
      mul_le_mul_of_nonneg_left (prime_loss_bound hD P hP) (by positivity)
    _ ≤ _ := by
      change _ ≤ G / 4
      rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [mul_le_mul_of_nonneg_left hC' hG]

private def clean {ι : Type} (P : Finset ℕ) (v : ι → ℕ) : Prop :=
  ∀ p ∈ P, (∀ i, ¬p ^ 2 ∣ v i) ∧ ∀ i j, i ≠ j → p ∣ v i → ¬p ∣ v j

private noncomputable def discount {ι : Type} [Fintype ι] (k p : ℕ) (v : ι → ℕ) : ℝ :=
  if ∃ i, p ∣ v i then (1 - (k : ℝ) / p) ^ 2 else 1

private noncomputable def totalCost {ι : Type} [Fintype ι] (v : ι → ℕ) := ∑ i, Real.log (v i)

private theorem penalty_nonneg (k p r : ℕ) : 0 ≤ penalty k p r := by
  unfold penalty
  split_ifs <;> positivity

private theorem loss_one {ι : Type} [Fintype ι] [DecidableEq ι] (k p : ℕ) (v : ι → ℕ) (i : ι) :
    penalty k p (v i) ≤ collisions k p v := by
  refine (Finset.single_le_sum (f := fun j => penalty k p (v j))
    (fun j _ => penalty_nonneg _ _ _) (Finset.mem_univ i)).trans ?_
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => by split <;> norm_num)

private theorem not_clean_loss {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : Finset ℕ} (k : ℕ) {v : ι → ℕ} (h : ¬clean P v) :
    1 ≤ ∑ p ∈ P, collisions k p v := by
  unfold clean at h
  push Not at h
  obtain ⟨p, hp, hbad⟩ := h
  refine le_trans ?_ (Finset.single_le_sum (f := fun q => collisions k q v)
    (fun q _ => collisions_nonneg _ _ _) hp)
  by_cases hsq : ∀ i, ¬p ^ 2 ∣ v i
  · obtain ⟨i, j, hne, hi, hj⟩ := hbad hsq
    let bad (a b : ι) : ℝ := if a ≠ b ∧ p ∣ v a ∧ p ∣ v b then 1 else 0
    have hpos (a b : ι) : 0 ≤ bad a b := by unfold bad; split <;> norm_num
    have h1 : bad i j = 1 := ite_eq_left ⟨hne, hi, hj⟩
    rw [← h1]
    refine (Finset.single_le_sum (f := bad i) (fun _ _ => hpos _ _)
      (Finset.mem_univ j)).trans ?_
    refine (Finset.single_le_sum (f := fun a => ∑ b, bad a b)
      (fun _ _ => Finset.sum_nonneg fun _ _ => hpos _ _) (Finset.mem_univ i)).trans ?_
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => penalty_nonneg _ _ _)
  · push Not at hsq
    obtain ⟨i, hi⟩ := hsq
    refine le_trans ?_ (loss_one k p v i)
    rw [penalty, ite_eq_left hi]
    exact le_add_of_nonneg_right (by split <;> positivity)

private theorem discount_loss {ι : Type} [Fintype ι] [DecidableEq ι] {P : Finset ℕ} (v : ι → ℕ)
    {k : ℕ} (hP : ∀ p ∈ P, k < p) :
    1 - ∑ p ∈ P, collisions k p v ≤ ∏ p ∈ P, discount k p v := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    have hk := hP p (Finset.mem_insert_self _ _)
    have hpos : 0 < p := by omega
    have hu : (k : ℝ) / p ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hk.le)
    have hnon : 0 ≤ (k : ℝ) / p := by positivity
    have hle : discount k p v ≤ 1 := by
      unfold discount
      split
      · exact pow_le_one₀ (by linarith) (by linarith)
      · exact le_rfl
    have hlo : 0 ≤ discount k p v := by unfold discount; split <;> positivity
    have hloss : 1 - collisions k p v ≤ discount k p v := by
      rw [discount]
      split
      · rename_i he
        obtain ⟨i, hi⟩ := he
        have h := loss_one k p v i
        rw [penalty, ite_eq_left hi, mul_div_assoc] at h
        have hz : 0 ≤ (if p ^ 2 ∣ v i then (1 : ℝ) else 0) := by split <;> norm_num
        nlinarith [sq_nonneg ((k : ℝ) / p)]
      · linarith [collisions_nonneg k p v]
    have hsum : 0 ≤ ∑ r ∈ P, collisions k r v :=
      Finset.sum_nonneg fun _ _ => collisions_nonneg _ _ _
    rw [Finset.sum_insert hp, Finset.prod_insert hp]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (ih (fun q hq => hP q (Finset.mem_insert_of_mem hq))) hlo)
    linarith only [hloss, mul_le_mul_of_nonneg_right hle hsum]

private theorem grid_cost {ι : Type} [Fintype ι] [DecidableEq ι] (S : Finset ℕ)
    (e : ι → ℕ) (δ : ℝ) (b : ι → ℝ)
    (hcost : ∀ i, (∑ r ∈ S, Real.log r * gridMass δ (e i) r) ≤ b i *
        (∑ r ∈ S, gridMass δ (e i) r)) :
    (∑ v ∈ grid ι S, gridWeight δ e v * totalCost v) ≤
      (∑ i, b i) * ∑ v ∈ grid ι S, gridWeight δ e v := by
  simp only [totalCost, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  let f (j : ι) (r : ℕ) := gridMass δ (e j) r * (if j = i then Real.log r else 1)
  have he (v : ι → ℕ) : gridWeight δ e v * Real.log (v i) = ∏ j, f j (v j) := by
    unfold f
    rw [Finset.prod_mul_distrib]
    simp [gridWeight]
  simp_rw [he]
  rw [gridWeight_sum, grid, Finset.sum_prod_piFinset _ f,
    show b i = ∏ j : ι, if j = i then b i else 1 by simp, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun r _ => mul_nonneg
    (gridMass_nonneg _ _ _) (by
      split
      · exact Real.log_natCast_nonneg _
      · norm_num)) ?_
  intro j _
  by_cases h : j = i
  · subst j
    simpa only [f, ite_true, mul_comm (gridMass δ (e i) _) _] using hcost i
  · simp [f, h]

open Classical in
private theorem clean_mass {ι : Type} [Fintype ι] [DecidableEq ι]
    {W D k : ℕ} {δ t R : ℝ} (hδ : 0 < δ) (e : ι → ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, D < p)
    (hD : 0 < D) (hk : k ≤ D) (hsize : 4 * Fintype.card ι * (1 + 2 * k + Fintype.card ι) ≤ D)
    (hR : 0 < R) (b : ι → ℝ) (hb : ∑ i, b i ≤ R / 2)
    (hcost : ∀ i, (∑ r ∈ rough W t, Real.log r * gridMass δ (e i) r) ≤ b i *
        (∑ r ∈ rough W t, gridMass δ (e i) r)) :
    let S := grid ι (rough W t)
    (∏ i, ∑ r ∈ rough W t, gridMass δ (e i) r) / 4 ≤
      ∑ v ∈ S with clean P v ∧ totalCost v ≤ R, gridWeight δ e v * ∏ p ∈ P, discount k p v := by
  intro S
  let G := ∑ v ∈ S, gridWeight δ e v
  have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ => gridWeight_nonneg _ _ _
  have ht := total_collisions_bound (W := W) (t := t) hδ e P hP hD hsize
  have hc := (grid_cost (rough W t) e δ b hcost).trans (mul_le_mul_of_nonneg_right hb hG)
  have hc' : (∑ v ∈ S, gridWeight δ e v * totalCost v) / R ≤ G / 2 := by
    rw [div_le_iff₀ hR]
    exact hc.trans_eq (by ring)
  rw [← gridWeight_sum, Finset.sum_filter]
  calc
    _ ≤ ∑ v ∈ S, (gridWeight δ e v - gridWeight δ e v * (∑ p ∈ P, collisions k p v) -
        gridWeight δ e v * totalCost v / R) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
      unfold G S at *
      linarith only [ht, hc']
    _ ≤ _ := by
      refine Finset.sum_le_sum fun v _ => ?_
      have h := gridWeight_nonneg δ e v
      have hcost' : 0 ≤ totalCost v := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
      have hc0 : 0 ≤ ∑ p ∈ P, collisions k p v :=
        Finset.sum_nonneg fun _ _ => collisions_nonneg _ _ _
      split
      · refine (sub_le_self _ (div_nonneg (mul_nonneg h hcost') hR.le)).trans ?_
        rw [← mul_one (gridWeight δ e v)]
        simpa only [mul_one, mul_sub] using mul_le_mul_of_nonneg_left
          (discount_loss v (fun p hp => hk.trans_lt (hP p hp))) h
      · rename_i hbad
        rcases not_and_or.mp hbad with hbad | hbad
        · linarith only [mul_le_mul_of_nonneg_left (not_clean_loss k hbad) h,
            div_nonneg (mul_nonneg h hcost') hR.le]
        · have hle : gridWeight δ e v ≤ gridWeight δ e v * totalCost v / R := by
            rw [le_div_iff₀ hR]
            exact mul_le_mul_of_nonneg_left (not_le.mp hbad).le h
          linarith only [hle, mul_nonneg h hc0]

section Residues

variable {k : ℕ} {h : Fin k → ℕ} {p : ℕ}

private def separates (h : Fin k → ℕ) (p : ℕ) :=
  p.Prime ∧ k < p ∧ Function.Injective h ∧ ∀ i, 0 < h i ∧ h i < p

private def mark (h : Fin k → ℕ) (p : ℕ) (i : Fin k) := p - h i

private def marked (h : Fin k → ℕ) (p : ℕ) := Finset.univ.image (mark h p)

private theorem mark_inj (hp : separates h p) : Function.Injective (mark h p) := by
  intro i j hij
  apply hp.2.2.1
  have hi := (hp.2.2.2 i).2
  have hj := (hp.2.2.2 j).2
  unfold mark at hij
  omega

private theorem mark_lt (hp : separates h p) (i : Fin k) : mark h p i < p :=
  Nat.sub_lt hp.1.pos (hp.2.2.2 i).1

private theorem mark_dvd (hp : separates h p) (i : Fin k) (n : ℕ) :
    p ∣ n + h i ↔ n % p = mark h p i := by
  have he : mark h p i + h i = p := Nat.sub_add_cancel (hp.2.2.2 i).2.le
  have hm : mark h p i + h i ≡ 0 [MOD p] := by rw [he]; exact Nat.modulus_modEq_zero
  rw [← Nat.modEq_zero_iff_dvd]
  have hi : n % p = mark h p i ↔ n ≡ mark h p i [MOD p] := by
    rw [Nat.ModEq, Nat.mod_eq_of_lt (mark_lt hp i)]
  rw [hi]
  exact ⟨fun h' => Nat.ModEq.add_right_cancel' _ (h'.trans hm.symm),
    fun h' => (h'.add_right _).trans hm⟩

private theorem sum_marked (hp : separates h p) (f : ℕ → ℝ) (c : ℝ)
    (hf : ∀ a ∈ Finset.range p, a ∉ marked h p → f a = c) :
    ∑ a ∈ Finset.range p, f a = ((p : ℝ) - k) * c + ∑ i, f (mark h p i) := by
  have hsub : marked h p ⊆ Finset.range p := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_range.mpr (mark_lt hp i)
  have hc : (marked h p).card = k := by
    rw [marked, Finset.card_image_of_injective _ (mark_inj hp), Finset.card_univ, Fintype.card_fin]
  have he : ∑ a ∈ Finset.range p \ marked h p, f a = ((p : ℝ) - k) * c := by
    rw [Finset.sum_congr rfl (g := fun _ => c) (fun a ha =>
      hf a (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp ha).2), Finset.sum_const,
      nsmul_eq_mul, Finset.card_sdiff_of_subset hsub, Finset.card_range, hc, Nat.cast_sub hp.2.1.le]
  rw [← Finset.sum_sdiff hsub, he, marked, Finset.sum_image (mark_inj hp).injOn]

private noncomputable def reservoir (k p : ℕ) := (p : ℝ) - k

-- Label none is constant. Label i has mean zero and vanishes at the marks for j ≠ i.
-- This keeps the Gram entries nonnegative even after excluding one marked residue.
private noncomputable def basis (h : Fin k → ℕ) (p : ℕ) (i : Option (Fin k)) (n : ℕ) : ℝ :=
  match i with
  | none => 1
  | some j => if n % p = mark h p j then -reservoir k p / p
      else if n % p ∈ marked h p then 0 else 1 / p

private theorem basis_mark (hp : separates h p) (i j : Fin k) :
    basis h p (some i) (mark h p j) = if j = i then -reservoir k p / p else 0 := by
  have hm : mark h p j ∈ marked h p := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  simp only [basis, Nat.mod_eq_of_lt (mark_lt hp j), (mark_inj hp).eq_iff, hm, ite_true]

private theorem basis_unmarked (i : Fin k) {a : ℕ} (ha : a ∈ Finset.range p)
    (hu : a ∉ marked h p) : basis h p (some i) a = 1 / p := by
  have he : a ≠ mark h p i := fun e => hu (e ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
  simp [basis, Nat.mod_eq_of_lt (Finset.mem_range.mp ha), hu, he]

private theorem reservoir_pos (hp : separates h p) : 0 < reservoir k p :=
  sub_pos.mpr (Nat.cast_lt.mpr hp.2.1)

private theorem basis_sum (hp : separates h p) (i : Fin k) :
    ∑ a ∈ Finset.range p, basis h p (some i) a = 0 := by
  rw [sum_marked hp _ _ (fun _ ha hu => basis_unmarked i ha hu)]
  simp_rw [basis_mark hp]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), reservoir]
  ring

private theorem basis_abs (hp : separates h p) (i : Fin k) :
    ∑ a ∈ Finset.range p, |basis h p (some i) a| ≤ 2 := by
  have hp' := hp.1.pos
  have hr := reservoir_pos hp
  rw [sum_marked hp _ (1 / p) (fun _ ha hu => by rw [basis_unmarked i ha hu,
    abs_of_nonneg (by positivity)])]
  simp_rw [basis_mark hp, apply_ite abs, abs_zero, abs_div, abs_neg, abs_of_pos hr,
    abs_of_pos (by positivity : (0 : ℝ) < p)]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), reservoir]
  field_simp
  linarith [Nat.cast_nonneg (α := ℝ) k]

private noncomputable def gram (h : Fin k → ℕ) (p : ℕ) (i j : Option (Fin k)) :=
  ∑ a ∈ Finset.range p, basis h p i a * basis h p j a

private theorem gram_some (hp : separates h p) (i j : Fin k) :
    gram h p (some i) (some j) = reservoir k p * (1 / p) ^ 2 +
      if i = j then (reservoir k p / p) ^ 2 else 0 := by
  rw [gram, sum_marked hp _ ((1 / (p : ℝ)) ^ 2) (by
    intro a ha hu; rw [basis_unmarked i ha hu, basis_unmarked j ha hu, sq])]
  simp_rw [basis_mark hp, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  unfold reservoir
  split <;> ring

private theorem gram_none (hp : separates h p) (j : Option (Fin k)) :
    gram h p none j = if j = none then (p : ℝ) else 0 := by
  cases j with
  | none => simp [gram, basis]
  | some j => simpa only [gram, show ∀ a, basis h p none a = 1 from fun _ => rfl, one_mul,
      reduceCtorEq, ite_false] using basis_sum hp j

private theorem gram_comm (h : Fin k → ℕ) (p : ℕ) (i j : Option (Fin k)) :
    gram h p i j = gram h p j i := Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem gram_nonneg (hp : separates h p) (i j : Option (Fin k)) :
    0 ≤ gram h p i j := by
  have hr := reservoir_pos hp
  cases i with
  | none => rw [gram_none hp]; split <;> positivity
  | some i =>
    cases j with
    | none => rw [gram_comm, gram_none hp]; split <;> positivity
    | some j => rw [gram_some hp]; split <;> positivity

private theorem gram_row (hp : separates h p) (i : Fin k) :
    ∑ j : Fin k, gram h p (some i) (some j) ≤ 1 := by
  have hp' := hp.1.pos
  simp_rw [gram_some hp]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, reservoir]
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) p]

private noncomputable def localDensity (h : Fin k → ℕ) (b : Option (Fin k)) (q n : ℕ) :=
  match b with
  | none => (q : ℝ)⁻¹
  | some m => density q (n + h m)

private noncomputable def kernel (h : Fin k → ℕ) (b : Option (Fin k)) (p : ℕ)
    (i j : Option (Fin k)) :=
  ∑ a ∈ Finset.range p, basis h p i a * basis h p j a * localDensity h b p a

private theorem kernel_none (h : Fin k → ℕ) (p : ℕ) (i j : Option (Fin k)) :
    kernel h none p i j = gram h p i j / p := by
  rw [kernel, gram, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => (div_eq_mul_inv _ _).symm

private theorem kernel_comm (h : Fin k → ℕ) (b : Option (Fin k)) (p : ℕ)
    (i j : Option (Fin k)) : kernel h b p i j = kernel h b p j i := by
  exact Finset.sum_congr rfl fun a _ => by rw [mul_comm (basis h p i a)]

private theorem kernel_some (hp : separates h p) (m : Fin k) (i j : Option (Fin k)) :
    kernel h (some m) p i j =
      (gram h p i j - basis h p i (mark h p m) * basis h p j (mark h p m)) / ((p : ℝ) - 1) := by
  have hφ : (p.totient : ℝ) = p - (1 : ℝ) := by
    rw [Nat.totient_prime hp.1, Nat.cast_sub hp.1.one_le, Nat.cast_one]
  let a := mark h p m
  have ha : a ∈ Finset.range p := Finset.mem_range.mpr (mark_lt hp m)
  rw [kernel, gram, ← Finset.sum_erase_eq_sub ha, Finset.sum_div,
    ← Finset.sum_erase_add _ _ ha]
  have hzero : localDensity h (some m) p a = 0 := by
    have hd := (mark_dvd hp m a).mpr (Nat.mod_eq_of_lt (mark_lt hp m))
    exact ite_eq_right (show ¬(a + h m).Coprime p by
      rw [Nat.coprime_comm, hp.1.coprime_iff_not_dvd]; exact not_not.mpr hd)
  rw [hzero, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨hne, hn⟩ := Finset.mem_erase.mp hn
  have hd : ¬p ∣ n + h m := fun hd => hne ((Nat.mod_eq_of_lt
    (Finset.mem_range.mp hn)).symm.trans ((mark_dvd hp m n).mp hd))
  rw [localDensity, density, ite_eq_left (hp.1.coprime_iff_not_dvd.mpr hd).symm, hφ, div_eq_mul_inv]

private theorem kernel_one (hp : separates h p) (b : Option (Fin k)) :
    kernel h b p none none = 1 := by
  have h0 : (1 : ℝ) < p := by exact_mod_cast hp.1.one_lt
  cases b with
  | none => rw [kernel_none, gram_none hp, ite_eq_left rfl, div_self (by linarith)]
  | some m =>
    rw [kernel_some hp, gram_none hp, ite_eq_left rfl]
    simp only [basis, mul_one]
    exact div_self (by linarith)

private theorem kernel_nonneg (hp : separates h p) (b i j : Option (Fin k)) :
    0 ≤ kernel h b p i j := by
  have h0 : (1 : ℝ) < p := by exact_mod_cast hp.1.one_lt
  have hp' := hp.1.pos
  have hr := reservoir_pos hp
  cases b with
  | none => rw [kernel_none]; exact div_nonneg (gram_nonneg hp _ _) (by positivity)
  | some m =>
    rw [kernel_some hp]
    refine div_nonneg ?_ (by linarith)
    cases i with
    | none =>
      cases j with
      | none => simp [gram_none hp, basis, h0.le]
      | some j =>
        rw [gram_none hp, basis_mark hp, show basis h p none _ = 1 from rfl]
        simp only [reduceCtorEq, ite_false, one_mul]
        split <;> simp [neg_div, div_nonneg hr.le (Nat.cast_nonneg p)]
    | some i =>
      cases j with
      | none =>
        rw [gram_comm, gram_none hp, basis_mark hp, show basis h p none _ = 1 from rfl]
        simp only [reduceCtorEq, ite_false, mul_one]
        split <;> simp [neg_div, div_nonneg hr.le (Nat.cast_nonneg p)]
      | some j =>
        rw [gram_some hp, basis_mark hp, basis_mark hp]
        have hpos : 0 ≤ reservoir k p * (1 / p : ℝ) ^ 2 := by positivity
        by_cases hmi : m = i
        · subst i
          by_cases hmj : m = j
          · subst j
            rw [ite_eq_left rfl, ite_eq_left rfl, neg_div, neg_mul_neg, ← sq, add_sub_cancel_right]
            exact hpos
          · simp only [hmj, ite_false, mul_zero, sub_zero, add_zero]; exact hpos
        · rw [ite_eq_right hmi, zero_mul, sub_zero]
          split <;> positivity

private theorem kernel_diag (hp : separates h p) (m i : Fin k) (hi : i ≠ m) :
    (1 - (k : ℝ) / p) ^ 2 / p ≤ kernel h (some m) p (some i) (some i) := by
  have h0 : (1 : ℝ) < p := by exact_mod_cast hp.1.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hr := reservoir_pos hp
  rw [kernel_some hp, gram_some hp, basis_mark hp, ite_eq_left rfl,
    ite_eq_right (Ne.symm hi), mul_zero, sub_zero]
  have he : 1 - (k : ℝ) / p = reservoir k p / p := by unfold reservoir; field_simp
  rw [he]
  exact div_le_div₀ (by positivity) (le_add_of_nonneg_left (by positivity))
    (by linarith) (by linarith)

private theorem kernel_marked (hp : separates h p) (m : Fin k) :
    (1 - (k : ℝ) / p) ^ 2 / p ≤ kernel h (some m) p none (some m) := by
  have h0 : (1 : ℝ) < p := by exact_mod_cast hp.1.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hr := reservoir_pos hp
  have he : 1 - (k : ℝ) / p = reservoir k p / p := by unfold reservoir; field_simp
  have hu : reservoir k p / p ≤ 1 := (div_le_one hp0).mpr
    (sub_le_self _ (Nat.cast_nonneg k))
  rw [kernel_some hp, gram_none hp, basis_mark hp, ite_eq_left rfl,
    show basis h p none _ = 1 from rfl, one_mul, neg_div, ite_eq_right (by simp : some m ≠ none),
    zero_sub, neg_neg]
  rw [he]
  refine div_le_div₀ (by positivity) ?_ (by linarith) (by linarith)
  rw [sq]
  exact mul_le_of_le_one_left (by positivity) hu

private theorem kernel_row (hp : separates h p) (i : Option (Fin k)) :
    ∑ j, kernel h none p i j ≤ if i = none then (1 : ℝ) else 1 / p := by
  have hp' := hp.1.pos
  rw [Fintype.sum_option]
  cases i with
  | none =>
    rw [kernel_one hp, ite_eq_left rfl]
    simp [kernel_none, gram_none hp]
  | some i =>
    rw [kernel_comm, kernel_none, gram_none hp]
    simp only [reduceCtorEq, ite_false, zero_div, zero_add]
    simp_rw [kernel_none, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right (gram_row hp i) (Nat.cast_nonneg _)

private theorem localDensity_periodic (h : Fin k → ℕ) (b : Option (Fin k)) (d n : ℕ) :
    localDensity h b d (n % d) = localDensity h b d n := by
  cases b with
  | none => rfl
  | some m =>
    have hh : n % d + h m ≡ n + h m [MOD d] := (Nat.mod_modEq _ _).add_right _
    have he : (n % d + h m).Coprime d ↔ (n + h m).Coprime d := by
      rw [← ZMod.isUnit_iff_coprime, ← ZMod.isUnit_iff_coprime,
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr hh]
    simp only [localDensity, density, he]

private theorem localDensity_mul (h : Fin k → ℕ) (b : Option (Fin k)) {d q : ℕ}
    (hd : d.Coprime q) (n : ℕ) :
    localDensity h b (d * q) n = localDensity h b d (n % d) * localDensity h b q (n % q) := by
  rw [localDensity_periodic, localDensity_periodic]
  cases b with
  | none => simp only [localDensity, Nat.cast_mul, mul_inv]
  | some m =>
    simp only [localDensity, density, Nat.coprime_mul_iff_right, Nat.totient_mul hd,
      Nat.cast_mul, mul_inv]
    split_ifs <;> simp_all

private def pack (W : ℕ) (P : Finset ℕ) := W * ∏ p ∈ P, p

private def primeSet (W : ℕ) (P : Finset ℕ) : Prop :=
  0 < W ∧ ∀ p ∈ P, p.Prime ∧ ¬p ∣ W

private theorem primeSet.mono {W : ℕ} {P R : Finset ℕ} (h : primeSet W P) (hr : R ⊆ P) :
    primeSet W R := ⟨h.1, fun p hp => h.2 p (hr hp)⟩

private theorem pack_pos {W : ℕ} {P : Finset ℕ} (h : primeSet W P) : 0 < pack W P :=
  Nat.mul_pos h.1 (Finset.prod_pos fun p hp => (h.2 p hp).1.pos)

private theorem dvd_pack {W p : ℕ} {P : Finset ℕ} (hp : p ∈ P) : p ∣ pack W P :=
  dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hp) _

private theorem pack_mono (W : ℕ) {P R : Finset ℕ} (hr : R ⊆ P) : pack W R ∣ pack W P :=
  Nat.mul_dvd_mul_left W (Finset.prod_dvd_prod_of_subset _ _ _ hr)

private theorem pack_lcm {W : ℕ} {P R : Finset ℕ} (h : primeSet W (P ∪ R)) :
    Nat.lcm (pack W P) (pack W R) = pack W (P ∪ R) := by
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd (pack_mono W Finset.subset_union_left) (pack_mono W Finset.subset_union_right)
  · let L := Nat.lcm (pack W P) (pack W R)
    have hL := Nat.lcm_pos (pack_pos (h.mono Finset.subset_union_left))
      (pack_pos (h.mono Finset.subset_union_right))
    have hw : W ∣ L := (dvd_mul_right W _).trans (Nat.dvd_lcm_left _ _)
    have hs : P ∪ R ⊆ L.primeFactors := by
      intro p hp
      refine Nat.mem_primeFactors.mpr ⟨(h.2 p hp).1, ?_, hL.ne'⟩
      rcases Finset.mem_union.mp hp with hp | hp
      · exact (dvd_pack hp).trans (Nat.dvd_lcm_left _ _)
      · exact (dvd_pack hp).trans (Nat.dvd_lcm_right _ _)
    have hc : W.Coprime (∏ p ∈ P ∪ R, p) := Nat.coprime_prod_right_iff.mpr fun p hp =>
      ((h.2 p hp).1.coprime_iff_not_dvd.mpr (h.2 p hp).2).symm
    exact hc.mul_dvd_of_dvd_of_dvd hw ((Finset.prod_dvd_prod_of_subset _ _ _ hs).trans
      (Nat.prod_primeFactors_dvd L))

private theorem crt_sum {d p : ℕ} (hd : 0 < d) (hp : 0 < p) (h : d.Coprime p)
    (f g : ℕ → ℝ) :
    (∑ n ∈ Finset.range (d * p), f (n % d) * g (n % p)) =
      (∑ a ∈ Finset.range d, f a) * ∑ b ∈ Finset.range p, g b := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun n => (n % d, n % p))
    (fun x => (Nat.chineseRemainder h x.1 x.2).val) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun n _ => Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hd),
      Finset.mem_range.mpr (Nat.mod_lt n hp)⟩
  · exact fun x _ => Finset.mem_range.mpr (Nat.chineseRemainder_lt_mul h _ _ hd.ne' hp.ne')
  · intro n hn
    let t := Nat.chineseRemainder h (n % d) (n % p)
    have hm : (t : ℕ) ≡ n [MOD d * p] := Nat.modEq_and_modEq_iff_modEq_mul h |>.mp
      ⟨t.2.1.trans (Nat.mod_modEq _ _), t.2.2.trans (Nat.mod_modEq _ _)⟩
    exact hm.eq_of_lt_of_lt (Nat.chineseRemainder_lt_mul h _ _ hd.ne' hp.ne')
      (Finset.mem_range.mp hn)
  · intro x hx
    let t := Nat.chineseRemainder h x.1 x.2
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hx
    exact Prod.ext (Eq.trans t.2.1 (Nat.mod_eq_of_lt (Finset.mem_range.mp ha)) : t.val % d = x.1)
      (Eq.trans t.2.2 (Nat.mod_eq_of_lt (Finset.mem_range.mp hb)) : t.val % p = x.2)

private theorem pack_insert {W : ℕ} {P : Finset ℕ} (hp : p ∉ P) (hP : primeSet W (insert p P)) :
    primeSet W P ∧ (pack W P).Coprime p ∧ pack W (insert p P) = pack W P * p := by
  obtain ⟨hpr, hW⟩ := hP.2 p (Finset.mem_insert_self _ _)
  have hr := hP.mono (Finset.subset_insert p P)
  refine ⟨hr, ?_, by rw [pack, pack, Finset.prod_insert hp]; ring⟩
  rw [pack, Nat.coprime_mul_iff_left]
  exact ⟨(hpr.coprime_iff_not_dvd.mpr hW).symm, Nat.coprime_prod_left_iff.mpr
    (fun q hq => (Nat.coprime_primes (hr.2 q hq).1 hpr).mpr (fun e => hp (e ▸ hq)))⟩

private theorem crt_many {W : ℕ} {P : Finset ℕ} (hP : primeSet W P)
    (f : ℕ → ℝ) (g : ℕ → ℕ → ℝ) :
    (∑ n ∈ Finset.range (pack W P), f (n % W) * ∏ p ∈ P, g p (n % p)) =
      (∑ a ∈ Finset.range W, f a) * ∏ p ∈ P, ∑ b ∈ Finset.range p, g p b := by
  induction P using Finset.induction_on with
  | empty =>
    simp only [pack, Finset.prod_empty, mul_one]
    exact Finset.sum_congr rfl fun a ha => by rw [Nat.mod_eq_of_lt (Finset.mem_range.mp ha)]
  | @insert p P hp ih =>
    obtain ⟨hr, hc, he⟩ := pack_insert hp hP
    rw [he, Finset.prod_insert hp, mul_left_comm, ← ih hr,
      mul_comm (∑ b ∈ Finset.range p, g p b)]
    refine Eq.trans ?_ (crt_sum (pack_pos hr) (hP.2 p (Finset.mem_insert_self _ _)).1.pos hc
      (fun n => f (n % W) * ∏ q ∈ P, g q (n % q)) (g p))
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Nat.mod_mod_of_dvd _ (show W ∣ pack W P from dvd_mul_right _ _), Finset.prod_insert hp]
    have ht : (∏ q ∈ P, g q (n % pack W P % q)) = ∏ q ∈ P, g q (n % q) :=
      Finset.prod_congr rfl fun q hq => by rw [Nat.mod_mod_of_dvd _ (dvd_pack hq)]
    rw [ht]; ring

private theorem density_pack (h : Fin k → ℕ) (b : Option (Fin k)) {W : ℕ} {P : Finset ℕ}
    (hP : primeSet W P) (n : ℕ) : localDensity h b (pack W P) n =
      localDensity h b W (n % W) * ∏ p ∈ P, localDensity h b p (n % p) := by
  induction P using Finset.induction_on with
  | empty => simp [pack, localDensity_periodic]
  | @insert p P hp ih =>
    obtain ⟨hr, hc, he⟩ := pack_insert hp hP
    rw [he, localDensity_mul h b hc, localDensity_periodic, ih hr, Finset.prod_insert hp]
    ring

private def active (P : Finset ℕ) (u : Fin k → ℕ) :=
  P.filter fun p => ∃ i, p ∣ u i

private noncomputable def colour (u : Fin k → ℕ) (p : ℕ) : Option (Fin k) :=
  if h : ∃ i, p ∣ u i then some h.choose else none

private theorem colour_some {u : Fin k → ℕ} {P : Finset ℕ} (hu : clean P u)
    (hp : p ∈ P) (i : Fin k) : colour u p = some i ↔ p ∣ u i := by
  unfold colour
  split
  · rename_i he
    rw [Option.some.injEq]
    exact ⟨fun h => h ▸ he.choose_spec, fun hi =>
      by_contra fun hne => (hu p hp).2 _ _ hne he.choose_spec hi⟩
  · rename_i hn
    exact iff_of_false (by simp) (fun hi => hn ⟨i, hi⟩)

private theorem colour_none {u : Fin k → ℕ} : colour u p = none ↔ ¬∃ i, p ∣ u i := by
  unfold colour
  split <;> simp_all

private theorem active_iff {P : Finset ℕ} (u : Fin k → ℕ) (hp : p ∈ P) :
    p ∈ active P u ↔ colour u p ≠ none := by
  simp [active, hp, colour_none]

private def modulus (W : ℕ) (P : Finset ℕ) (u : Fin k → ℕ) := pack W (active P u)

private noncomputable def atom (h : Fin k → ℕ) (W v : ℕ) (P : Finset ℕ) (u : Fin k → ℕ)
    (n : ℕ) : ℝ :=
  (if n % W = v % W then (1 : ℝ) else 0) * ∏ p ∈ P, basis h p (colour u p) (n % p)

private theorem atom_subset {W v n : ℕ} {P Q : Finset ℕ} {u : Fin k → ℕ}
    (hsub : active P u ⊆ Q) (hQ : Q ⊆ P) : atom h W v P u n = atom h W v Q u n := by
  unfold atom
  congr 1
  refine (Finset.prod_subset hQ ?_).symm
  intro p hp hn
  have hc : colour u p = none := by
    by_contra hne
    exact hn (hsub ((active_iff u hp).mpr hne))
  rw [hc]; rfl

private theorem atom_periodic (h : Fin k → ℕ) (W v n : ℕ) (P : Finset ℕ) (u : Fin k → ℕ) :
    atom h W v P u (n % modulus W P u) = atom h W v P u n := by
  have hsub : active P u ⊆ P := Finset.filter_subset _ _
  rw [atom_subset (Finset.Subset.refl _) hsub, atom_subset (n := n) (Finset.Subset.refl _) hsub]
  unfold atom
  rw [Nat.mod_mod_of_dvd _ (show W ∣ modulus W P u from dvd_mul_right _ _)]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun p hp => by
    rw [Nat.mod_mod_of_dvd _ (show p ∣ modulus W P u from dvd_pack hp)])

private theorem atom_abs {W : ℕ} {P : Finset ℕ} (hP : primeSet W P)
    (hsep : ∀ p ∈ P, separates h p) (v : ℕ) (u : Fin k → ℕ) :
    ∑ n ∈ Finset.range (modulus W P u), |atom h W v P u n| ≤ (2 : ℝ) ^ (active P u).card := by
  have hsub : active P u ⊆ P := Finset.filter_subset _ _
  have hW := hP.1
  let f (a : ℕ) : ℝ := if a = v % W then 1 else 0
  let g (p a : ℕ) := |basis h p (colour u p) a|
  have he (n : ℕ) : |atom h W v P u n| = f (n % W) * ∏ p ∈ active P u, g p (n % p) := by
    rw [atom_subset (Finset.Subset.refl _) hsub, atom, abs_mul, Finset.abs_prod]
    simp [f, g, apply_ite abs]
  simp_rw [he]
  rw [modulus, crt_many (hP.mono hsub) f g, show (∑ a ∈ Finset.range W, f a) = 1 by
    simp [f, Nat.mod_lt v hW], one_mul, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) ?_
  intro p hp
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp ((active_iff u (hsub hp)).mp hp)
  unfold g
  rw [hi]
  exact basis_abs (hsep p (hsub hp)) i

private theorem atom_product {W : ℕ} {P : Finset ℕ} (hP : primeSet W P)
    (hsep : ∀ p ∈ P, separates h p) (v : ℕ) (b : Option (Fin k)) (u w : Fin k → ℕ) :
    (∑ n ∈ Finset.range (Nat.lcm (modulus W P u) (modulus W P w)),
      atom h W v P u n * atom h W v P w n *
        localDensity h b (Nat.lcm (modulus W P u) (modulus W P w)) n) =
      localDensity h b W v * ∏ p ∈ P, kernel h b p (colour u p) (colour w p) := by
  let S := active P u ∪ active P w
  have hS : S ⊆ P := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hW := hP.1
  let f (a : ℕ) := if a = v % W then localDensity h b W a else 0
  let g (p a : ℕ) := basis h p (colour u p) a * basis h p (colour w p) a * localDensity h b p a
  have he (n : ℕ) : atom h W v P u n * atom h W v P w n * localDensity h b (pack W S) n =
      f (n % W) * ∏ p ∈ S, g p (n % p) := by
    rw [atom_subset Finset.subset_union_left hS, atom_subset (u := w) Finset.subset_union_right hS,
      density_pack h b (hP.mono hS)]
    unfold atom f g
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    split <;> ring
  have ht : (∑ a ∈ Finset.range W, f a) = localDensity h b W v := by
    unfold f
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (Nat.mod_lt _ hW)),
      localDensity_periodic]
  rw [modulus, modulus, pack_lcm (hP.mono hS)]
  refine Eq.trans (Finset.sum_congr rfl (fun n _ => he n)) ?_
  rw [crt_many (hP.mono hS) f g, ht]
  change localDensity h b W v * (∏ p ∈ S, kernel h b p (colour u p) (colour w p)) = _
  congr 1
  refine Finset.prod_subset hS ?_
  intro p hp hn
  have hu : colour u p = none := by
    by_contra he
    exact hn (Finset.mem_union_left _ ((active_iff u hp).mpr he))
  have hw : colour w p = none := by
    by_contra he
    exact hn (Finset.mem_union_right _ ((active_iff w hp).mpr he))
  rw [hu, hw, kernel_one (hsep _ hp)]

private structure SieveData (h : Fin k → ℕ) (W : ℕ) (P : Finset ℕ) (t : ℝ) : Prop where
  primes : primeSet W P
  sep : ∀ p ∈ P, separates h p
  cover : ∀ r ∈ rough W t, ∀ p : ℕ, p.Prime → p ∣ r → p ∈ P

open Classical in
private noncomputable def valid (ι : Type) [Fintype ι] [DecidableEq ι] (W : ℕ) (P : Finset ℕ)
    (t R : ℝ) := (grid ι (rough W t)).filter fun v => clean P v ∧ totalCost v ≤ R

private theorem valid_mem {ι : Type} [Fintype ι] [DecidableEq ι] {W : ℕ} {P : Finset ℕ}
    {t R : ℝ} {v : ι → ℕ} : v ∈ valid ι W P t R ↔
      (∀ i, v i ∈ rough W t) ∧ clean P v ∧ totalCost v ≤ R := by
  classical
  simp only [valid, Finset.mem_filter, grid, Fintype.mem_piFinset]

private theorem factor_recover {ι : Type} [Fintype ι] [DecidableEq ι] {W : ℕ} {P : Finset ℕ}
    {t R : ℝ} {v : ι → ℕ} (hd : SieveData h W P t) (hv : v ∈ valid ι W P t R) (i : ι) :
    (∏ p ∈ P, if p ∣ v i then p else 1) = v i := by
  obtain ⟨hmem, hc, _⟩ := valid_mem.mp hv
  have hs : Squarefree (v i) := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hpp
    have hpP := hd.cover _ (hmem i) p hp (dvd_of_mul_right_dvd hpp)
    exact (hc p hpP).1 i (by rwa [sq])
  have he : P.filter (fun p => p ∣ v i) = (v i).primeFactors := by
    ext p
    rw [Finset.mem_filter, Nat.mem_primeFactors]
    exact ⟨fun e => ⟨(hd.primes.2 p e.1).1, e.2, hs.ne_zero⟩,
      fun e => ⟨hd.cover _ (hmem i) p e.1 e.2.1, e.2.1⟩⟩
  rw [← Finset.prod_filter, he, Nat.prod_primeFactors_of_squarefree hs]

private theorem factor_product {ι : Type} [Fintype ι] [DecidableEq ι] {W : ℕ} {P : Finset ℕ}
    {t R : ℝ} {v : ι → ℕ} (hd : SieveData h W P t) (hv : v ∈ valid ι W P t R) :
    (∏ p ∈ P, if ∃ i, p ∣ v i then p else 1) = ∏ i, v i := by
  have hh (p : ℕ) (hp : p ∈ P) : (if ∃ i, p ∣ v i then p else 1) =
      ∏ i, if p ∣ v i then p else 1 := by
    split
    · rename_i he
      obtain ⟨i, hi⟩ := he
      rw [Finset.prod_eq_single i, ite_eq_left hi]
      · intro j _ hne
        exact ite_eq_right (((valid_mem.mp hv).2.1 p hp).2 i j (Ne.symm hne) hi)
      · simp
    · rename_i he
      push Not at he
      exact (Finset.prod_eq_one fun i _ => ite_eq_right (he i)).symm
  rw [Finset.prod_congr rfl hh, Finset.prod_comm]
  exact Finset.prod_congr rfl fun i _ => factor_recover hd hv i

variable {W : ℕ} {P : Finset ℕ} {u w : Fin k → ℕ}

private theorem modulus_eq {t R : ℝ} (hd : SieveData h W P t) (hu : u ∈ valid (Fin k) W P t R) :
    modulus W P u = W * ∏ i, u i := by
  rw [modulus, pack, active, Finset.prod_filter]
  congr 1
  refine Eq.trans (Finset.prod_congr rfl ?_) (factor_product hd hu)
  intro p _
  split <;> simp_all

private theorem valid_inj {t R : ℝ} (hd : SieveData h W P t) (hu : u ∈ valid (Fin k) W P t R)
    (hw : w ∈ valid (Fin k) W P t R) (he : ∀ p ∈ P, colour u p = colour w p) : u = w := by
  funext i
  rw [← factor_recover hd hu i, ← factor_recover hd hw i]
  refine Finset.prod_congr rfl fun p hp => ?_
  simp only [← colour_some (valid_mem.mp hu).2.1 hp i, ← colour_some (valid_mem.mp hw).2.1 hp i,
    he p hp]

private noncomputable def interaction (h : Fin k → ℕ) (P : Finset ℕ) (b : Option (Fin k))
    (u w : Fin k → ℕ) := ∏ p ∈ P, kernel h b p (colour u p) (colour w p)

private theorem interaction_nonneg {t : ℝ} (hd : SieveData h W P t) (b : Option (Fin k))
    (u w : Fin k → ℕ) : 0 ≤ interaction h P b u w :=
  Finset.prod_nonneg fun p hp => kernel_nonneg (hd.sep p hp) _ _ _

private theorem interaction_comm (h : Fin k → ℕ) (P : Finset ℕ) (b : Option (Fin k))
    (u w : Fin k → ℕ) : interaction h P b u w = interaction h P b w u :=
  Finset.prod_congr rfl fun p _ => kernel_comm h b p _ _

private theorem interaction_row {t R : ℝ} (hd : SieveData h W P t)
    (hu : u ∈ valid (Fin k) W P t R) :
    ∑ w ∈ valid (Fin k) W P t R, interaction h P none u w ≤ 1 / (∏ i, (u i : ℝ)) := by
  classical
  let lab : (Fin k → ℕ) → (P → Option (Fin k)) := fun w p => colour w p.val
  let f (p : P) (j : Option (Fin k)) := kernel h none p (colour u p) j
  have hi : Set.InjOn lab (valid (Fin k) W P t R) := by
    intro a ha b hb he
    exact valid_inj hd ha hb (fun p hp => congrFun he ⟨p, hp⟩)
  calc
    _ ≤ ∑ y : P → Option (Fin k), ∏ p : P, f p (y p) := by
      refine Finset.sum_le_sum_of_injOn lab hi (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro w _
        rw [interaction]
        exact le_of_eq (Finset.prod_attach _ _).symm
      · exact fun y _ _ => Finset.prod_nonneg fun p _ => kernel_nonneg (hd.sep _ p.2) _ _ _
    _ ≤ ∏ p : P, if colour u p = none then (1 : ℝ) else 1 / (p : ℕ) := by
      rw [← Fintype.prod_sum f]
      exact Finset.prod_le_prod₀ (fun p _ => Finset.sum_nonneg fun _ _ =>
        kernel_nonneg (hd.sep _ p.2) _ _ _) fun p _ => kernel_row (hd.sep _ p.2) _
    _ = _ := by
      rw [← Nat.cast_prod, ← factor_product hd hu, Nat.cast_prod, one_div,
        ← Finset.prod_inv_distrib]
      refine Eq.trans ?_ (Finset.prod_attach _ _)
      change (∏ p : P, _) = ∏ p : P, _
      exact Finset.prod_congr rfl fun p _ => by
        by_cases he : ∃ i, (p : ℕ) ∣ u i <;> simp [colour_none, he]

private noncomputable def amplitude (δ : ℝ) (u : Fin k → ℕ) := ∏ i, profile δ (u i)

private theorem amplitude_bounds (δ : ℝ) (u : Fin k → ℕ) :
    0 ≤ amplitude δ u ∧ amplitude δ u ≤ 1 :=
  ⟨Finset.prod_nonneg fun _ _ => (profile_bounds _ _).1.le,
    Finset.prod_le_one₀ (fun _ _ => (profile_bounds _ _).1.le) (fun _ _ => (profile_bounds _ _).2)⟩

private noncomputable def score (h : Fin k → ℕ) (W : ℕ) (P : Finset ℕ) (t R δ : ℝ)
    (b : Option (Fin k)) :=
  ∑ u ∈ valid (Fin k) W P t R, ∑ w ∈ valid (Fin k) W P t R,
    amplitude δ u * amplitude δ w * interaction h P b u w

private theorem score_upper {t : ℝ} (hd : SieveData h W P t) (δ R : ℝ) :
    score h W P t R δ none ≤ (∑ r ∈ rough W t, squareMass δ r) ^ k := by
  let S := valid (Fin k) W P t R
  let f (u w : Fin k → ℕ) := amplitude δ u ^ 2 * interaction h P none u w
  have hsum : (∑ u ∈ S, ∑ w ∈ S, f u w) ≤ (∑ r ∈ rough W t, squareMass δ r) ^ k := by
    rw [← vector_sum]
    have hsub : S ⊆ vectors k (rough W t) := fun u hu =>
      Fintype.mem_piFinset.mpr (valid_mem.mp hu).1
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ hu _ =>
      vector_nonneg (fun _ _ => by unfold squareMass; positivity) hu))
    refine Finset.sum_le_sum fun u hu => ?_
    unfold f
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (interaction_row hd hu) (sq_nonneg _)).trans_eq (by
      rw [vectorMass, amplitude]; simp only [squareMass, Finset.prod_div_distrib,
        Finset.prod_pow, ← mul_div_assoc, mul_one])
  have hsym : (∑ u ∈ S, ∑ w ∈ S, f w u) = ∑ u ∈ S, ∑ w ∈ S, f u w := Finset.sum_comm
  calc
    _ ≤ ∑ u ∈ S, ∑ w ∈ S, (f u w + f w u) / 2 := by
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ => ?_
      unfold f
      rw [interaction_comm h P none w u]
      linarith only [mul_nonneg (sq_nonneg (amplitude δ u - amplitude δ w))
        (interaction_nonneg hd none u w)]
    _ ≤ _ := by
      simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
      linarith only [hsym, hsum]

-- For the lower bound at shift m, keep pairs with all slots except m shared.
-- The extra slot none is the second copy of m, independent before the clean cut.
private def secondSlot (m i : Fin k) : Option (Fin k) := if i = m then none else some i

private def multiplicity (m : Fin k) (i : Option (Fin k)) : ℕ :=
  match i with
  | none => 1
  | some j => if j = m then 1 else 2

private theorem secondSlot_inj (m : Fin k) : Function.Injective (secondSlot m) := by
  intro i j he
  unfold secondSlot at he
  split_ifs at he <;> simp_all

private theorem valid_projection {ι : Type} [Fintype ι] [DecidableEq ι] {t R : ℝ}
    {a : ι → ℕ} (ha : a ∈ valid ι W P t R) {j : Fin k → ι} (hj : Function.Injective j) :
    a ∘ j ∈ valid (Fin k) W P t R := by
  obtain ⟨hm, hc, ht⟩ := valid_mem.mp ha
  refine valid_mem.mpr ⟨fun i => hm (j i), fun p hp =>
    ⟨fun i => (hc p hp).1 (j i), fun i l hil => (hc p hp).2 _ _ (hj.ne hil)⟩, ?_⟩
  refine le_trans ?_ ht
  simp only [totalCost, Function.comp_apply]
  rw [← Finset.sum_image (f := fun i => Real.log (a i)) hj.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => Real.log_natCast_nonneg _)

private theorem left_right_amp (m : Fin k) (a : Option (Fin k) → ℕ) (δ : ℝ) :
    amplitude δ (a ∘ some) * amplitude δ (a ∘ secondSlot m) =
      ∏ i, profile δ (a i) ^ multiplicity m i := by
  rw [Fintype.prod_option, amplitude, amplitude, ← Finset.prod_mul_distrib,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ m),
    ← Finset.mul_prod_erase Finset.univ (fun i => profile δ (a (some i)) ^
      multiplicity m (some i)) (Finset.mem_univ m)]
  have he : (∏ i ∈ Finset.univ.erase m,
      profile δ ((a ∘ some) i) * profile δ ((a ∘ secondSlot m) i)) =
      ∏ i ∈ Finset.univ.erase m, profile δ (a (some i)) ^ multiplicity m (some i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    simp [secondSlot, multiplicity, (Finset.mem_erase.mp hi).1, sq]
  rw [he]
  simp [secondSlot, multiplicity, mul_assoc, mul_comm]

private theorem discounted_entry {a : Option (Fin k) → ℕ} (ha : clean P a)
    (m : Fin k) (hp : p ∈ P) (hsep : separates h p) :
    discount k p a / ↑(if ∃ i, p ∣ a i then p else 1 : ℕ) ≤
      kernel h (some m) p (colour (a ∘ some) p) (colour (a ∘ secondSlot m) p) := by
  classical
  have hc (j : Fin k → Option (Fin k)) (hj : Function.Injective j) : clean P (a ∘ j) :=
    fun q hq => ⟨fun i => (ha q hq).1 (j i), fun _ _ hne => (ha q hq).2 _ _ (hj.ne hne)⟩
  have h1 := hc some (Option.some_injective _)
  have h2 := hc (secondSlot m) (secondSlot_inj m)
  by_cases hex : ∃ i, p ∣ a i
  · rw [discount, ite_eq_left hex, ite_eq_left hex]
    obtain ⟨i, hi⟩ := hex
    cases i with
    | none =>
      have hl : colour (a ∘ some) p = none := colour_none.mpr (by
        rintro ⟨i, h⟩; exact (ha p hp).2 none (some i) (by simp) hi h)
      have hr : colour (a ∘ secondSlot m) p = some m :=
        (colour_some h2 hp m).mpr (by simpa [secondSlot] using hi)
      rw [hl, hr]
      exact kernel_marked hsep m
    | some i =>
      rw [(colour_some h1 hp i).mpr hi]
      by_cases him : i = m
      · subst i
        have hr : colour (a ∘ secondSlot m) p = none := by
          refine colour_none.mpr ?_
          rintro ⟨j, hj⟩
          have he : some m ≠ secondSlot m j := by
            by_cases hm : j = m <;> simp [secondSlot, hm, Ne.symm]
          exact (ha p hp).2 _ _ he hi hj
        rw [hr, kernel_comm]
        exact kernel_marked hsep m
      · have hr : colour (a ∘ secondSlot m) p = some i :=
          (colour_some h2 hp i).mpr (by simpa [secondSlot, him] using hi)
        rw [hr]
        exact kernel_diag hsep m i him
  · have he (j : Fin k → Option (Fin k)) : colour (a ∘ j) p = none :=
      colour_none.mpr fun ⟨i, hi⟩ => hex ⟨j i, hi⟩
    rw [he, he, kernel_one hsep, discount, ite_eq_right hex, ite_eq_right hex]
    simp

private theorem discounted_weight {t R : ℝ} (hd : SieveData h W P t)
    {a : Option (Fin k) → ℕ} (ha : a ∈ valid (Option (Fin k)) W P t R) (m : Fin k) (δ : ℝ) :
    gridWeight δ (multiplicity m) a * (∏ p ∈ P, discount k p a) ≤
      amplitude δ (a ∘ some) * amplitude δ (a ∘ secondSlot m) *
        interaction h P (some m) (a ∘ some) (a ∘ secondSlot m) := by
  have he : gridWeight δ (multiplicity m) a =
      (amplitude δ (a ∘ some) * amplitude δ (a ∘ secondSlot m)) / (∏ i, (a i : ℝ)) := by
    rw [left_right_amp, gridWeight]
    simp only [gridMass, Finset.prod_div_distrib]
  rw [he, div_mul_eq_mul_div, mul_div_assoc, ← Nat.cast_prod, ← factor_product hd ha,
    Nat.cast_prod, ← Finset.prod_div_distrib]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (amplitude_bounds _ _).1 (amplitude_bounds _ _).1)
  refine Finset.prod_le_prod₀ (fun p _ => div_nonneg ?_ (by positivity)) ?_
  · unfold discount; split <;> positivity
  · exact fun p hp => discounted_entry (valid_mem.mp ha).2.1 m hp (hd.sep p hp)

private theorem score_lower {t R : ℝ} (hd : SieveData h W P t) (m : Fin k) (δ : ℝ) :
    (∑ a ∈ valid (Option (Fin k)) W P t R,
      gridWeight δ (multiplicity m) a * ∏ p ∈ P, discount k p a) ≤ score h W P t R δ (some m) := by
  rw [score, ← Finset.sum_product']
  refine Finset.sum_le_sum_of_injOn (fun a : Option (Fin k) → ℕ =>
    (a ∘ some, a ∘ secondSlot m)) ?_ ?_ ?_ ?_
  · intro a _ b _ hab
    have he := Prod.mk.inj hab
    funext i
    cases i with
    | none => simpa [secondSlot] using congrFun he.2 m
    | some i => exact congrFun he.1 i
  · intro y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_product.mpr ⟨valid_projection ha (Option.some_injective _),
      valid_projection ha (secondSlot_inj m)⟩
  · exact fun _ ha => discounted_weight hd ha m δ
  · exact fun _ _ _ => mul_nonneg (mul_nonneg (amplitude_bounds _ _).1
      (amplitude_bounds _ _).1) (interaction_nonneg hd _ _ _)

private theorem score_pos {t R : ℝ} (hd : SieveData h W P t) (ht : 0 ≤ t) (hR : 0 ≤ R) (δ : ℝ) :
    1 ≤ score h W P t R δ none := by
  let u : Fin k → ℕ := fun _ => 1
  have hdiv (p : ℕ) (hp : p ∈ P) : ¬p ∣ 1 := (hd.primes.2 p hp).1.not_dvd_one
  have hu : u ∈ valid (Fin k) W P t R := by
    refine valid_mem.mpr ⟨fun _ => mem_rough.mpr (by simp [u, ht]), fun p hp =>
      ⟨fun _ hh => hdiv _ hp (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hh),
        fun _ _ _ hh => (hdiv _ hp hh).elim⟩, by simp [totalCost, u, hR]⟩
  have hsum (a b : Fin k → ℕ) : 0 ≤ amplitude δ a * amplitude δ b * interaction h P none a b :=
    mul_nonneg (mul_nonneg (amplitude_bounds _ _).1 (amplitude_bounds _ _).1)
      (interaction_nonneg hd _ _ _)
  unfold score
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => hsum _ _) hu)
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => hsum _ _) hu)
  have hi : interaction h P none u u = 1 := by
    refine Finset.prod_eq_one fun p hp => ?_
    rw [show colour u p = none from colour_none.mpr (fun ⟨_, hh⟩ => hdiv p hp hh)]
    exact kernel_one (hd.sep p hp) _
  simp [hi, amplitude, u, profile, bin]

private noncomputable def combined (h : Fin k → ℕ) (W v : ℕ) (P : Finset ℕ)
    (t R δ : ℝ) (d n : ℕ) :=
  ∑ u ∈ (valid (Fin k) W P t R).filter (fun u => modulus W P u = d),
    amplitude δ u * atom h W v P u n

private theorem combined_support {t R δ : ℝ} {g v : ℕ} (hg : g ∣ W) (hv : g ∣ v) (n N : ℕ)
    (hn : (∑ d ∈ roots N, combined h W v P t R δ d (n % d)) ≠ 0) : g ∣ n := by
  obtain ⟨d, _, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨u, hu, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hdW : W ∣ d := (Finset.mem_filter.mp hu).2 ▸ (show W ∣ modulus W P u from dvd_mul_right _ _)
  have he : n % d % W = v % W := by by_contra hne; simp [atom, hne] at ha
  rw [Nat.mod_mod_of_dvd n hdW] at he
  exact Nat.modEq_zero_iff_dvd.mp (((show n ≡ v [MOD W] from he).of_dvd hg).trans hv.modEq_zero_nat)

private theorem active_card_le {d : ℕ} (hP : primeSet W P) (hd : modulus W P u = d) :
    2 ^ (active P u).card ≤ d.divisors.card := by
  have hsub : active P u ⊆ P := Finset.filter_subset _ _
  have hd0 : d ≠ 0 := hd ▸ (pack_pos (hP.mono hsub)).ne'
  let f := fun s : Finset ℕ => ∏ p ∈ s, p
  have hf (s : Finset ℕ) (hs : s ∈ (active P u).powerset) : (f s).primeFactors = s :=
    Nat.primeFactors_prod fun p hp => (hP.2 p (hsub (Finset.mem_powerset.mp hs hp))).1
  have hi : Set.InjOn f (active P u).powerset := fun s hs r hr he =>
    (hf s hs).symm.trans ((congrArg Nat.primeFactors he).trans (hf r hr))
  rw [← Finset.card_powerset, ← Finset.card_image_of_injOn hi]
  refine Finset.card_le_card fun n hn => ?_
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hn
  refine Nat.mem_divisors.mpr ⟨?_, hd0⟩
  rw [← hd]
  exact dvd_mul_of_dvd_right (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp hs)) _

private theorem combined_mass {t : ℝ} (hd : SieveData h W P t) (v d : ℕ) (R δ : ℝ) :
    mass (combined h W v P t R δ) d ≤ (d.divisors.card : ℝ) ^ (k + 1) := by
  let S := (valid (Fin k) W P t R).filter fun u => modulus W P u = d
  have hsub : S ⊆ vectors k d.divisors := by
    intro u hu
    obtain ⟨hu, hdu⟩ := Finset.mem_filter.mp hu
    rw [← hdu]
    refine Fintype.mem_piFinset.mpr fun i => Nat.mem_divisors.mpr ⟨?_, ?_⟩
    · rw [modulus_eq hd hu]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
    · exact (pack_pos (hd.primes.mono (Finset.filter_subset _ _))).ne'
  have hcard : S.card ≤ d.divisors.card ^ k := by
    simpa [vectors] using Finset.card_le_card hsub
  unfold mass combined
  refine (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_comm, pow_succ]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hcard)
    (Nat.cast_nonneg d.divisors.card) |>.trans_eq (by rw [Nat.cast_pow]))
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun u hu => ?_
  have he := (Finset.mem_filter.mp hu).2
  have hh := atom_abs hd.primes hd.sep v u
  rw [he] at hh
  simp_rw [abs_mul, abs_of_nonneg (amplitude_bounds δ u).1, ← Finset.mul_sum]
  exact (mul_le_of_le_one_left (by positivity) (amplitude_bounds _ _).2).trans
    (hh.trans (by exact_mod_cast active_card_le hd.primes he))

private theorem modulus_mem {N : ℕ} {t R : ℝ} (hd : SieveData h W P t)
    (hr : (W : ℝ) * Real.exp R ≤ (cutoff N).sqrt) (hu : u ∈ valid (Fin k) W P t R) :
    modulus W P u ∈ roots N := by
  have hpos (i : Fin k) : 0 < u i := (mem_rough.mp ((valid_mem.mp hu).1 i)).1
  have he : ((∏ i, u i : ℕ) : ℝ) = Real.exp (totalCost u) := by
    rw [totalCost, Real.exp_sum, Nat.cast_prod]
    exact Finset.prod_congr rfl fun i _ => (Real.exp_log (Nat.cast_pos.mpr (hpos i))).symm
  refine Finset.mem_Icc.mpr ⟨pack_pos (hd.primes.mono (Finset.filter_subset _ _)), ?_⟩
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [modulus_eq hd hu, Nat.cast_mul, he]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (valid_mem.mp hu).2.2)
    (Nat.cast_nonneg _)).trans hr

private theorem combined_fibre {N : ℕ} {t R : ℝ} (hd : SieveData h W P t)
    (hr : (W : ℝ) * Real.exp R ≤ (cutoff N).sqrt) (f : ℕ → (Fin k → ℕ) → ℝ) :
    (∑ d ∈ roots N, ∑ u ∈ (valid (Fin k) W P t R).filter (fun u => modulus W P u = d), f d u) =
      ∑ u ∈ valid (Fin k) W P t R, f (modulus W P u) u := by
  refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to (fun _ hu => modulus_mem hd hr hu)
    (fun u => f (modulus W P u) u))
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun u hu => by
    rw [(Finset.mem_filter.mp hu).2]

private theorem combined_eval {N : ℕ} {t R : ℝ} (hd : SieveData h W P t)
    (hr : (W : ℝ) * Real.exp R ≤ (cutoff N).sqrt) (v : ℕ) (δ : ℝ) (b : Option (Fin k)) :
    localForm N (combined h W v P t R δ) (localDensity h b) =
      localDensity h b W v * score h W P t R δ b := by
  let S := valid (Fin k) W P t R
  let F := fun d => S.filter (fun u => modulus W P u = d)
  let A := fun d e (u w : Fin k → ℕ) => ∑ n ∈ Finset.range (Nat.lcm d e),
    amplitude δ u * atom h W v P u n * (amplitude δ w * atom h W v P w n) *
      localDensity h b (Nat.lcm d e) n
  have hcross (d e : ℕ) :
      (∑ n ∈ Finset.range (period (d,e)), crossTerm (combined h W v P t R δ) (d,e) n *
        localDensity h b (period (d,e)) n) = ∑ u ∈ F d, ∑ w ∈ F e, A d e u w := by
    unfold crossTerm combined period
    simp only [Finset.sum_mul_sum]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w hw => Finset.sum_congr rfl fun n _ => ?_
    have hdu : modulus W P u = d := (Finset.mem_filter.mp hu).2
    have hew : modulus W P w = e := (Finset.mem_filter.mp hw).2
    rw [← hdu, ← hew, atom_periodic, atom_periodic]
  rw [localForm, Finset.sum_product]
  simp_rw [hcross]
  have heq (d : ℕ) : (∑ e ∈ roots N, ∑ u ∈ F d, ∑ w ∈ F e, A d e u w) =
      ∑ u ∈ F d, ∑ w ∈ S, A d (modulus W P w) u w := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => combined_fibre hd hr (fun e w => A d e u w)
  simp_rw [heq]
  rw [combined_fibre hd hr (fun d u => ∑ w ∈ S, A d (modulus W P w) u w), score,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hh := atom_product hd.primes hd.sep v b u w
  unfold interaction
  rw [show ∀ a c d e : ℝ, a * (c * d * e) = c * d * (a * e) by intros; ring,
    ← hh, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => by ring

private noncomputable def slotCost (m : Fin k) (δ : ℝ) (i : Option (Fin k)) :=
  if multiplicity m i = 1 then (k : ℝ) * δ else 4 * δ * harmonic k

private theorem slot_budget (m : Fin k) {δ X : ℝ} (hδ : 0 < δ) (hH : 1 ≤ (harmonic k : ℝ))
    (hx : X = 1000 * k * (harmonic k : ℝ) * δ) :
    ∑ i, slotCost m δ i ≤ X / 40 / 2 := by
  have hu (i : Fin k) : slotCost m δ (some i) ≤
      (if i = m then k * δ else 0) + 4 * δ * harmonic k := by
    by_cases he : i = m
    · have hh : 0 ≤ (harmonic k : ℝ) := by linarith
      simp only [slotCost, multiplicity, he, ite_true]
      exact le_add_of_nonneg_right (by positivity)
    · simp [slotCost, multiplicity, he]
  rw [Fintype.sum_option, show slotCost m δ none = k * δ from rfl]
  refine (add_le_add_right (Finset.sum_le_sum fun i _ => hu i) _).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hx]
  linarith only [mul_le_mul_of_nonneg_right hH (by positivity : 0 ≤ (k : ℝ) * δ),
    show 0 ≤ (k : ℝ) * δ by positivity]

private theorem slot_cost_control {δ : ℝ} (hW : 0 < W) (hk : 1 ≤ k) (hδ : 0 < δ)
    (hlarge : 4 * ((W : ℝ) + 1) ≤ proportion W * δ) (m : Fin k) (i : Option (Fin k)) :
    let S := rough W (k * δ)
    (∑ r ∈ S, Real.log r * gridMass δ (multiplicity m i) r) ≤ slotCost m δ i *
      (∑ r ∈ S, gridMass δ (multiplicity m i) r) := by
  intro S
  rw [slotCost]
  split
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_right (mem_rough.mp hr).2.2
      (gridMass_nonneg _ _ _)
  · rename_i hne
    have he : multiplicity m i = 2 := by
      cases i with
      | none => exact (hne rfl).elim
      | some i => by_cases h : i = m <;> simp_all [multiplicity]
    rw [he]
    obtain ⟨ha, _, _, hc⟩ := profile_bounds_sums hW hk hδ hlarge
    refine hc.trans ?_
    have hh : 0 ≤ (harmonic k : ℝ) := (Real.log_natCast_nonneg _).trans (log_add_one_le_harmonic k)
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left ha
      (by positivity : 0 ≤ 4 * δ * harmonic k))

private theorem slot_product (m : Fin k) (δ : ℝ) (S : Finset ℕ) :
    (∏ i, ∑ r ∈ S, gridMass δ (multiplicity m i) r) =
      (∑ r ∈ S, squareMass δ r) ^ (k - 1) * (∑ r ∈ S, linearMass δ r) ^ 2 := by
  let A := ∑ r ∈ S, squareMass δ r
  let B := ∑ r ∈ S, linearMass δ r
  have h1 : ∑ r ∈ S, gridMass δ 1 r = B := by simp [gridMass, B, linearMass]
  rw [Fintype.prod_option, ← Finset.mul_prod_erase _ _ (Finset.mem_univ m)]
  have he : (∏ i ∈ Finset.univ.erase m, ∑ r ∈ S, gridMass δ (multiplicity m (some i)) r) =
      A ^ (k - 1) := by
    have hh (i : Fin k) (hi : i ∈ Finset.univ.erase m) :
        (∑ r ∈ S, gridMass δ (multiplicity m (some i)) r) = A := by
      rw [show multiplicity m (some i) = 2 from ite_eq_right (Finset.mem_erase.mp hi).1]
      rfl
    rw [Finset.prod_congr rfl hh, Finset.prod_const, Finset.card_erase_of_mem
      (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin]
  rw [he, show multiplicity m none = 1 from rfl,
    show multiplicity m (some m) = 1 from ite_eq_left rfl, h1]
  unfold A B
  ring

private theorem score_estimate {D : ℕ} {δ X : ℝ} (hδ : 0 < δ) (hX : 0 < X)
    (hH : 1 ≤ (harmonic k : ℝ)) (hx : X = 1000 * k * (harmonic k : ℝ) * δ)
    (hd : SieveData h W P (k * δ)) (hP : ∀ p ∈ P, D < p) (hD : 0 < D) (hk : k ≤ D)
    (hsize : 4 * (k + 1) * (1 + 2 * k + (k + 1)) ≤ D)
    (hlarge : 4 * ((W : ℝ) + 1) ≤ proportion W * δ) (m : Fin k) :
    let S := rough W (k * δ)
    (∑ r ∈ S, squareMass δ r) ^ (k - 1) * (∑ r ∈ S, linearMass δ r) ^ 2 / 4 ≤
      score h W P (k * δ) (X / 40) δ (some m) := by
  intro S
  have hk' : 1 ≤ k := Nat.zero_lt_of_lt m.isLt
  rw [← slot_product m]
  refine le_trans ?_ (score_lower hd m δ)
  exact clean_mass hδ (multiplicity m) P hP hD hk (by simpa using hsize)
    (by positivity) (slotCost m δ) (slot_budget m hδ hH hx)
      (slot_cost_control hd.primes.1 hk' hδ hlarge m)

private theorem numerical_gain {G α X A B δ H : ℝ} (hG : 1 ≤ G) (hα : 0 < α) (hX : 0 < X)
    (hδ : 0 < δ) (hH : 64000 * G ≤ H) (hx : X = 1000 * k * H * δ) (ha : A ≤ 4 * α * δ)
    (hb : α * δ / 2 * H ≤ B) : 4 * G * X * α * A ≤ k * B ^ 2 := by
  have hh : 0 ≤ H := by linarith
  have hb2 := pow_le_pow_left₀ (by positivity) hb 2
  calc
    _ ≤ 4 * G * X * α * (4 * α * δ) := mul_le_mul_of_nonneg_left ha (by positivity)
    _ ≤ k * (α * δ / 2 * H) ^ 2 := by
      rw [hx]
      linarith only [mul_le_mul_of_nonneg_left hH
        (by positivity : 0 ≤ (k : ℝ) * α ^ 2 * δ ^ 2 * H)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hb2 (Nat.cast_nonneg _)

private theorem sum_scores {D : ℕ} {G δ X : ℝ} (hG : 1 ≤ G) (hδ : 0 < δ) (hX : 0 < X)
    (hk0 : 1 ≤ k) (hH : 64000 * G ≤ (harmonic k : ℝ)) (hx : X = 1000 * k * (harmonic k : ℝ) * δ)
    (hd : SieveData h W P (k * δ)) (hP : ∀ p ∈ P, D < p) (hD : 0 < D) (hk : k ≤ D)
    (hsize : 4 * (k + 1) * (1 + 2 * k + (k + 1)) ≤ D)
    (hlarge : 4 * ((W : ℝ) + 1) ≤ proportion W * δ) :
    G * X * proportion W * score h W P (k * δ) (X / 40) δ none ≤
      ∑ m : Fin k, score h W P (k * δ) (X / 40) δ (some m) := by
  let S := rough W (k * δ)
  let A := ∑ r ∈ S, squareMass δ r
  let B := ∑ r ∈ S, linearMass δ r
  obtain ⟨ha, ha', hb, _⟩ := profile_bounds_sums hd.primes.1 hk0 hδ hlarge
  have hα := (proportion_bounds hd.primes.1).1
  have hA : 0 ≤ A := (by positivity : 0 ≤ proportion W * δ / 2).trans ha
  have hnum := numerical_gain hG hα hX hδ hH hx ha' hb
  refine (mul_le_mul_of_nonneg_left (score_upper hd δ (X / 40)) (by positivity)).trans ?_
  refine le_trans ?_ (Finset.sum_le_sum fun m _ => score_estimate hδ hX (by linarith) hx hd hP
    hD hk hsize hlarge m)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change G * X * proportion W * A ^ k ≤ (k : ℝ) * (A ^ (k - 1) * B ^ 2 / 4)
  rw [show A ^ k = A ^ (k - 1) * A by rw [← pow_succ, Nat.sub_add_cancel hk0]]
  change 4 * G * X * proportion W * A ≤ (k : ℝ) * B ^ 2 at hnum
  linarith only [mul_le_mul_of_nonneg_left hnum (pow_nonneg hA (k - 1))]

private theorem enough_room (W : ℕ) (hW : 0 < W) : ∀ᶠ N : ℕ in atTop,
    (W : ℝ) * Real.exp (Real.log N / 40) ≤ (cutoff N).sqrt := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hlog.eventually (eventually_ge_atTop
    (160 * Real.log (2 * W)))] with N hN hlarge
  change 160 * Real.log (2 * W) ≤ Real.log N at hlarge
  let y := (W : ℝ) * Real.exp (Real.log N / 40)
  have hy : 1 ≤ y := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hW)
    (Real.one_le_exp_iff.mpr (div_nonneg (Real.log_natCast_nonneg _) (by norm_num)))
  have hpow : (2 * y) ^ 32 ≤ (N : ℝ) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
    unfold y
    rw [← mul_assoc, Real.log_mul (by positivity) (by positivity), Real.log_exp]
    norm_num
    linarith
  have hceil : (⌈y⌉₊ : ℝ) ≤ 2 * y := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ y)]
  have hc : ⌈y⌉₊ ^ 32 ≤ N := by
    exact_mod_cast (pow_le_pow_left₀ (Nat.cast_nonneg _) hceil 32).trans hpow
  rw [← Nat.ceil_le, cutoff, Nat.le_sqrt', Nat.le_sqrt', Nat.le_sqrt', Nat.le_sqrt',
    Nat.le_sqrt', ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
  exact hc

private theorem choose_primes {D : ℕ} (hW : 0 < W) (hdiv : primorial D ∣ W)
    (hh : Function.Injective h) (hk : k ≤ D) (hsize : ∀ i, 0 < h i ∧ h i ≤ D) (t : ℝ) :
    ∃ P : Finset ℕ, SieveData h W P t ∧ ∀ p ∈ P, D < p := by
  let S := (Finset.Icc 1 ⌊Real.exp t⌋₊).filter (fun p => p.Prime ∧ ¬p ∣ W)
  have hs : ∀ p ∈ S, D < p := by
    intro p hp
    obtain ⟨hp', hn⟩ := (Finset.mem_filter.mp hp).2
    exact lt_of_not_ge fun he => hn ((hp'.dvd_primorial_iff.mpr he).trans hdiv)
  refine ⟨S, ⟨⟨hW, fun p hp => (Finset.mem_filter.mp hp).2⟩, ?_, ?_⟩, hs⟩
  · intro p hp
    exact ⟨(Finset.mem_filter.mp hp).2.1, hk.trans_lt (hs p hp), hh,
      fun i => ⟨(hsize i).1, (hsize i).2.trans_lt (hs p hp)⟩⟩
  · intro r hr p hp hdr
    obtain ⟨hr', hc⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr0, hr1⟩ := Finset.mem_Icc.mp hr'
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, (Nat.le_of_dvd hr0 hdr).trans hr1⟩,
      hp, fun hpw => Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpw hdr hc⟩

private theorem unnormalised_gain {N v : ℕ} {G t R δ : ℝ} {H : Finset ℕ}
    (e : Fin k ≃ H) (he : ∀ i, h i = (e i : ℕ)) (hd : SieveData h W P t)
    (hr : (W : ℝ) * Real.exp R ≤ (cutoff N).sqrt) (hv : ∀ b ∈ H, (v + b).Coprime W)
    (hs : G * Real.log N * proportion W * score h W P t R δ none ≤
      ∑ m : Fin k, score h W P t R δ (some m)) :
    let a := combined h W v P t R δ
    G * Real.log N * localForm N a (fun q _ => (q : ℝ)⁻¹) ≤
      ∑ b ∈ H, localForm N a (fun q n => density q (n + b)) := by
  intro a
  have hw := hd.primes.1
  have hφ : (W.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hw).ne'
  have hmean : localForm N a (fun q _ => (q : ℝ)⁻¹) =
      (W : ℝ)⁻¹ * score h W P t R δ none := combined_eval hd hr v δ none
  have hsum : (∑ b ∈ H, localForm N a (fun q n => density q (n + b))) =
      (W.totient : ℝ)⁻¹ * ∑ m : Fin k, score h W P t R δ (some m) := by
    rw [Finset.mul_sum, ← Finset.sum_attach]
    refine Fintype.sum_equiv e.symm _ _ ?_
    intro b
    have hh : h (e.symm b) = b.val := by rw [he, e.apply_symm_apply]
    have hres := combined_eval hd hr v δ (some (e.symm b))
    have hf : localDensity h (some (e.symm b)) = fun q n => density q (n + b.val) := by
      funext q n; rw [localDensity, hh]
    have hdens : density W (v + b.val) = (W.totient : ℝ)⁻¹ := by
      rw [density, ite_eq_left (hv _ b.2)]
    rw [hf] at hres
    exact hres.trans (congrArg (· * score h W P t R δ (some (e.symm b))) hdens)
  rw [hmean, hsum]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ (W.totient : ℝ)⁻¹))
  unfold proportion
  field_simp

private theorem normalise {N g : ℕ} {G : ℝ} {H : Finset ℕ} {a : ℕ → ℕ → ℝ}
    (hW : 0 < W) (hN : (W : ℝ) ≤ Real.log N)
    (hsize : ∀ d, mass a d ≤ (d.divisors.card : ℝ) ^ (k + 1))
    (hs : ∀ n, (∑ d ∈ roots N, a d (n % d)) ≠ 0 → g ∣ n)
    (hm : (W : ℝ)⁻¹ ≤ localForm N a (fun q _ => (q : ℝ)⁻¹))
    (hg : G * Real.log N * localForm N a (fun q _ => (q : ℝ)⁻¹) ≤
      ∑ b ∈ H, localForm N a (fun q n => density q (n + b))) :
    ∃ u : ℕ → ℕ → ℝ,
      (∀ d ∈ roots N, mass u d ≤ (d.divisors.card : ℝ) ^ (k + 1) * Real.log N ^ (k + 1)) ∧
      (∀ n, (∑ d ∈ roots N, u d (n % d)) ≠ 0 → g ∣ n) ∧
      localForm N u (fun q _ => (q : ℝ)⁻¹) = 1 ∧
      G * Real.log N ≤ ∑ b ∈ H, localForm N u (fun q n => density q (n + b)) := by
  let M := localForm N a (fun q _ => (q : ℝ)⁻¹)
  let s := (Real.sqrt M)⁻¹
  have hM : 0 < M := (by positivity : 0 < (W : ℝ)⁻¹).trans_le hm
  have hw : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hnorm : s ^ 2 * M = 1 := by
    unfold s; rw [inv_pow, Real.sq_sqrt hM.le, inv_mul_cancel₀ hM.ne']
  have hbound : |s| ≤ Real.log N ^ (k + 1) := by
    have hs' : |s| ^ 2 ≤ (W : ℝ) := by
      rw [sq_abs, show s = (Real.sqrt M)⁻¹ from rfl, inv_pow, Real.sq_sqrt hM.le]
      exact (inv_anti₀ (by positivity) hm).trans_eq (inv_inv _)
    have hsW := le_of_sq_le_sq (hs'.trans (le_self_pow₀ hw (by decide : 2 ≠ 0)))
      (Nat.cast_nonneg W)
    exact (hsW.trans hN).trans (le_self_pow₀ (hw.trans hN) (Nat.succ_ne_zero _))
  refine ⟨fun d n => s * a d n, ?_, ?_, ?_, ?_⟩
  · intro d _
    simp only [mass, abs_mul, ← Finset.mul_sum]
    rw [mul_comm]
    exact mul_le_mul (hsize _) hbound (abs_nonneg _) (by positivity)
  · intro n hn
    apply hs n
    rw [← Finset.mul_sum] at hn
    exact right_ne_zero_of_mul hn
  · rw [localForm_scale]; exact hnorm
  · simp_rw [localForm_scale, ← Finset.mul_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (sq_nonneg s))
    rw [← mul_assoc, mul_comm (s ^ 2), mul_assoc, hnorm, mul_one]

private theorem discrete_amplifier {g : ℕ} {G : ℝ} {H : Finset ℕ} (hg : 0 < g) (hG : 1 ≤ G)
    (hH : 64000 * G ≤ (harmonic H.card : ℝ)) (hpos : ∀ b ∈ H, 0 < b)
    (hadm : ∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ h ∈ H, ¬ p ∣ g * n + h) :
    ∃ C : ℕ, ∀ᶠ N in atTop, ∃ u : ℕ → ℕ → ℝ,
      (∀ d ∈ roots N, mass u d ≤ (d.divisors.card : ℝ) ^ C * Real.log N ^ C) ∧
      (∀ n, (∑ d ∈ roots N, u d (n % d)) ≠ 0 → g ∣ n) ∧
      localForm N u (fun q _ => (q : ℝ)⁻¹) = 1 ∧
      G * Real.log N ≤ ∑ b ∈ H, localForm N u (fun q n => density q (n + b)) := by
  let k := H.card
  have hk : 1 ≤ k := by
    by_contra! h'
    have hz : H.card = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h')
    have h0 : (harmonic H.card : ℝ) = 0 := by rw [hz]; simp
    linarith
  let D := H.sup id + k + 4 * (k + 1) * (1 + 2 * k + (k + 1))
  let W := g * primorial D
  let e : Fin k ≃ H := H.equivFin.symm
  let h := fun i => (e i : ℕ)
  have hh : Function.Injective h := Subtype.val_injective.comp e.injective
  have hsize : ∀ i, 0 < h i ∧ h i ≤ D := by
    intro i
    have hu : h i ≤ H.sup id := Finset.le_sup (f := id) (e i).2
    exact ⟨hpos _ (e i).2, hu.trans (by unfold D; omega)⟩
  have hW : 0 < W := Nat.mul_pos hg (primorial_pos _)
  obtain ⟨v, hv, hcop⟩ := residue_class hW.ne' hadm
  let Z := 1000 * (k : ℝ) * (harmonic k : ℝ)
  have hh0 : 0 < (harmonic k : ℝ) := by change 64000 * G ≤ (harmonic k : ℝ) at hH; linarith
  have hz : 0 < Z := by unfold Z; positivity
  have hα := (proportion_bounds hW).1
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨k + 1, ?_⟩
  filter_upwards [enough_room W hW, hlog.eventually (eventually_ge_atTop (W : ℝ)),
    hlog.eventually (eventually_ge_atTop (4 * ((W : ℝ) + 1) * Z / proportion W))]
    with N hr hl hthreshold
  change (W : ℝ) ≤ Real.log N at hl
  have hl0 : 0 < Real.log N := (Nat.cast_pos.mpr hW).trans_le hl
  let δ := Real.log N / Z
  have hδ : 0 < δ := div_pos hl0 hz
  have hbig : 4 * ((W : ℝ) + 1) ≤ proportion W * δ := by
    rw [show δ = Real.log N / Z from rfl, ← mul_div_assoc, le_div_iff₀ hz, mul_comm (proportion W)]
    exact (div_le_iff₀ hα).mp hthreshold
  have hkD : k ≤ D := by unfold D; omega
  obtain ⟨P, hd, hP⟩ := choose_primes hW (dvd_mul_left _ _) hh hkD hsize (k * δ)
  have hgain := sum_scores hG hδ hl0 hk hH (show Real.log N = Z * δ by
    unfold δ; rw [mul_div_cancel₀ _ hz.ne']) hd hP (hk.trans hkD) hkD (by unfold D; omega) hbig
  let a := combined h W v P (k * δ) (Real.log N / 40) δ
  have hmean : (W : ℝ)⁻¹ ≤ localForm N a (fun q _ => (q : ℝ)⁻¹) := by
    refine le_trans ?_ (combined_eval hd hr v δ none).symm.le
    exact le_mul_of_one_le_right (by change 0 ≤ (W : ℝ)⁻¹; positivity)
      (score_pos hd (by positivity) (by positivity) δ)
  exact normalise (k := k) hW hl (fun d => combined_mass hd v d _ _)
    (fun n => combined_support (dvd_mul_right g (primorial D)) hv n N) hmean
    (unnormalised_gain e (fun _ => rfl) hd hr hcop hgain)

end Residues

end DiscreteProfile

end Sieve

private theorem sieve_packet {g : ℕ} {G : ℝ} {H : Finset ℕ} (hg : 0 < g) (hG : 1 ≤ G)
    (hk : 64000 * G ≤ (harmonic H.card : ℝ)) (hpos : ∀ b ∈ H, 0 < b)
    (hadm : ∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ h ∈ H, ¬ p ∣ g * n + h) :
    ∃ C : ℕ, ∀ᶠ N in atTop, ∃ c, Packet N g H C G c := by
  obtain ⟨C, hC⟩ := discrete_amplifier hg hG hk hpos hadm
  obtain ⟨A, hA⟩ := square_size C
  refine ⟨A, ?_⟩
  filter_upwards [hC, hA] with N hN hsize
  obtain ⟨u, hm, hs, hmean, hgain⟩ := hN
  refine ⟨squareCoeffs N u, fun n => ?_, fun n hn => hs n ?_, ?_, hsize u hm, ?_⟩
  · rw [square_weight]
    exact sq_nonneg _
  · rw [square_weight] at hn
    exact fun hz => hn (by rw [hz, zero_pow (by decide : 2 ≠ 0)])
  · simpa only [div_eq_mul_inv] using
      (square_average N u (fun q _ => (q : ℝ)⁻¹)).trans hmean
  · refine hgain.trans_eq (Finset.sum_congr rfl fun h _ => ?_)
    exact (square_average N u (fun q a => density q (a + h))).symm

private theorem card_block (N : ℕ) : N.primeCounting + (block N).card = (2 * N).primeCounting := by
  have h : Finset.range (N + 1) ∪ Finset.Ioc N (2 * N) = Finset.range (2 * N + 1) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ioc]
    omega
  unfold block Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range, ← h, Finset.filter_union,
    Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun x hx hy => by
    have := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    have := Finset.mem_Ioc.mp (Finset.mem_filter.mp hy).1
    omega

private theorem block_lower : ∀ᶠ N : ℕ in atTop,
    (N : ℝ) ≤ 2 * (block N).card * Real.log N := by
  have hpnt := PrimeNumberTheoremWanted.prime_number_theorem
  have hratio := (Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop 1] with n hn
    have : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    exact (div_pos (by positivity) this).ne')).mp hpnt
  have hpi : Tendsto (fun n : ℕ => (n.primeCounting : ℝ) * Real.log n / n) atTop (nhds 1) := by
    change Tendsto (fun n : ℕ => (n.primeCounting : ℝ) / (n / Real.log n)) atTop (nhds 1) at hratio
    simpa only [div_div_eq_mul_div] using hratio
  have hd : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by decide : 0 < 2)) tendsto_id
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 1, hlog.eventually (eventually_ge_atTop (10 * Real.log 2)),
    hpi.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 11 / 10)),
    (hpi.comp hd).eventually (lt_mem_nhds (by norm_num : (9 : ℝ) / 10 < 1))]
    with N hN hL hu hl
  have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  change 10 * Real.log 2 ≤ Real.log N at hL
  change (N.primeCounting : ℝ) * Real.log N / N < 11 / 10 at hu
  change 9 / 10 < ((2 * N).primeCounting : ℝ) * Real.log (↑(2 * N : ℕ)) / ↑(2 * N : ℕ) at hl
  rw [div_lt_iff₀ hN'] at hu
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hN'.ne',
    lt_div_iff₀ (by positivity), ← card_block, Nat.cast_add] at hl
  have hmul := mul_le_mul_of_nonneg_left hL
    (show (0 : ℝ) ≤ N.primeCounting + (block N).card by positivity)
  linarith only [hu, hl, hmul, hN']

private theorem weight_expansion {s : Finset ℕ} {h : ℕ} (hs : ∀ p ∈ s, h ≤ p)
    (N : ℕ) (c : ℕ → ℕ → ℝ) :
    ∑ p ∈ s, weight N c (p - h) = ∑ q ∈ moduli N, ∑ a ∈ Finset.range q,
      c q a * ((s.filter fun p => p ≡ a + h [MOD q]).card : ℝ) := by
  unfold weight
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq0 := (Finset.mem_Icc.mp hq).1
  simp_rw [← Finset.sum_boole, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm (s := Finset.range q)]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hint : ∀ a ∈ Finset.range q, p ≡ a + h [MOD q] ↔ (p - h) % q = a := by
    intro a ha
    have hmod := Nat.mod_eq_of_lt (Finset.mem_range.mp ha)
    have hiff : p ≡ a + h [MOD q] ↔ p - h ≡ a [MOD q] := by
      rw [← Nat.sub_add_cancel (hs p hp)]
      simp only [Nat.add_sub_cancel]
      exact ⟨Nat.ModEq.add_right_cancel' h, Nat.ModEq.add_right h⟩
    rw [hiff, Nat.ModEq, hmod]
  calc
    _ = ∑ a ∈ Finset.range q, if (p - h) % q = a then c q a else 0 := by
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (Nat.mod_lt _ hq0))]
    _ = _ := Finset.sum_congr rfl fun a ha => by simp only [hint a ha]

private theorem weighted_cauchy (N : ℕ) (m e : ℕ → ℝ) :
    (∑ q ∈ moduli N, m q * e q) ^ 2 ≤ (∑ q ∈ moduli N, m q ^ 2 / q) *
      ∑ q ∈ moduli N, (q : ℝ) * e q ^ 2 := by
  have hprod : (∑ q ∈ moduli N, m q * e q) =
      ∑ q ∈ moduli N, m q / Real.sqrt q * (Real.sqrt q * e q) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq0 : 0 < q := (Finset.mem_Icc.mp hq).1
    rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  rw [hprod]
  simpa only [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] using
    Finset.sum_mul_sq_le_sq_mul_sq (moduli N) (fun q => m q / Real.sqrt q)
      (fun q => Real.sqrt q * e q)

private theorem compare_weight {s : Finset ℕ} {N g C h : ℕ} {G : ℝ} {H : Finset ℕ}
    {c : ℕ → ℕ → ℝ} (hc : Packet N g H C G c) (hs : ∀ p ∈ s, h ≤ p) (d : ℕ → ℕ → ℝ) (e : ℕ → ℝ)
    (he : ∀ q ∈ moduli N, ∀ a : ℕ,
      |((s.filter fun p => p ≡ a + h [MOD q]).card : ℝ) - d q a| ≤ e q) :
    ((∑ p ∈ s, weight N c (p - h)) - ∑ q ∈ moduli N, ∑ a ∈ Finset.range q, c q a * d q a) ^ 2 ≤
      (Real.log N ^ C) ^ 2 * ∑ q ∈ moduli N, (q : ℝ) * e q ^ 2 := by
  rw [weight_expansion hs, ← Finset.sum_sub_distrib]
  refine le_trans ?_ ((weighted_cauchy N (mass c) e).trans
    (mul_le_mul_of_nonneg_right hc.size (by positivity)))
  rw [← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
  rw [← Finset.sum_sub_distrib, mass, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (he q hq a) (abs_nonneg _)

private theorem range_discrepancy (M q a : ℕ) (hq : 0 < q) :
    |(((Finset.range M).filter fun n => n ≡ a [MOD q]).card : ℝ) - (M : ℝ) / q| ≤ 1 := by
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card M hq]
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hlo : ((M / q : ℕ) : ℝ) ≤ M / (q : ℝ) := by
    rw [le_div_iff₀ hq']
    exact_mod_cast Nat.div_mul_le_self M q
  have hhi : (M : ℝ) / q < (M / q : ℕ) + 1 := by
    rw [div_lt_iff₀ hq']
    exact_mod_cast (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self (M / q))
  split <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

private theorem sum_moduli_le (N : ℕ) : ∑ q ∈ moduli N, (q : ℝ) * (1 : ℝ) ^ 2 ≤ N := by
  simp only [one_pow, mul_one]
  rw [← Nat.cast_sum (R := ℝ) (moduli N) (fun q => q), Nat.cast_le]
  let Q := cutoff N
  calc
    _ ≤ ∑ _q ∈ moduli N, Q := Finset.sum_le_sum fun _ hq => (Finset.mem_Icc.mp hq).2
    _ = Q * Q := by simp [moduli, Nat.card_Icc, Q]
    _ ≤ N := (Nat.sqrt_le _).trans
      ((Nat.sqrt_le_self _).trans ((Nat.sqrt_le_self _).trans (Nat.sqrt_le_self _)))

private theorem weight_upper (C : ℕ) : ∀ᶠ N in atTop,
    ∀ {g H G c}, Packet N g H C G c →
      ∑ n ∈ Finset.range (2 * N + 1), weight N c n ≤ 4 * (N : ℝ) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n ^ (C * 2) / n) atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 (C * 2) one_ne_zero).comp
        tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hlog.eventually (gt_mem_nhds zero_lt_one)]
    with N hn hl g H G c hc
  have hn' : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hL : (Real.log N ^ C) ^ 2 ≤ N := by
    rw [← pow_mul]
    exact ((div_lt_iff₀ (by linarith : (0 : ℝ) < N)).mp hl).le.trans (by simp)
  let M := 2 * N + 1
  have he := compare_weight hc (s := Finset.range M) (h := 0) (fun _ _ => Nat.zero_le _)
    (fun q _ => (M : ℝ) / q) (fun _ => 1)
    (fun q hq a => range_discrepancy M q a (Finset.mem_Icc.mp hq).1)
  have hm : (∑ q ∈ moduli N, ∑ a ∈ Finset.range q, c q a * ((M : ℝ) / q)) = M := by
    calc
      _ = (M : ℝ) * ∑ q ∈ moduli N, ∑ a ∈ Finset.range q, c q a / q := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [hc.mean, mul_one]
  rw [hm] at he
  simp only [Nat.sub_zero] at he
  have hsq := he.trans (mul_le_mul hL (sum_moduli_le N) (by positivity) (by positivity))
  have hle : (∑ n ∈ Finset.range M, weight N c n) - M ≤ (N : ℝ) :=
    le_of_sq_le_sq (by simpa only [sq] using hsq) (by positivity)
  dsimp [M] at hle
  push_cast at hle
  linarith

private theorem weight_lower (C : ℕ) (H : Finset ℕ) : ∀ᶠ N in atTop,
    Dispersion N (C + 1) → ∀ {g G c}, Packet N g H C G c →
      (block N).card * (∑ h ∈ H, response N c h) - (N : ℝ) ≤
        ∑ h ∈ H, ∑ p ∈ block N, weight N c (p - h) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (H.sup id),
    hlog.eventually (eventually_ge_atTop (H.card : ℝ)),
    hlog.eventually (eventually_gt_atTop 0)] with N hN hL hpos hd g G c hc
  obtain ⟨e, he, hsq⟩ := hd
  change 0 < Real.log N at hpos
  change (H.card : ℝ) ≤ Real.log N at hL
  have herr : (H.card : ℝ) * ((N : ℝ) / Real.log N) ≤ N := by
    exact (mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ (N : ℝ) / Real.log N)).trans
      (by rw [mul_div_cancel₀ _ hpos.ne'])
  refine (sub_le_sub_left herr _).trans ?_
  rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun h hh => ?_
  have hsmall : ∀ p ∈ block N, h ≤ p := fun p hp =>
    (Finset.le_sup (f := id) hh).trans
      (hN.trans (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1.le)
  have hcmp := compare_weight hc hsmall (fun q a => (block N).card * density q (a + h)) e
    (fun q hq a => he q hq (a + h))
  have hm : (∑ q ∈ moduli N, ∑ a ∈ Finset.range q,
      c q a * ((block N).card * density q (a + h))) = (block N).card * response N c h := by
    unfold response
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hm] at hcmp
  have hb := hcmp.trans (mul_le_mul_of_nonneg_left hsq (sq_nonneg _))
  rw [← mul_pow, pow_succ (Real.log N) C,
    show Real.log N ^ C * ((N : ℝ) / (Real.log N ^ C * Real.log N)) =
    (N : ℝ) / Real.log N by field_simp] at hb
  rw [← neg_sq] at hb
  linarith only [le_of_sq_le_sq hb (by positivity)]

private theorem shift_sum {N h : ℕ} (hh : h ≤ N) (w : ℕ → ℝ) :
    (∑ p ∈ block N, w (p - h)) = ∑ n ∈ Finset.range (2 * N + 1),
      if n + h ∈ block N then w n else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (· - h) (· + h) ?_ (fun _ hn => (Finset.mem_filter.mp hn).2)
    ?_ (fun _ _ => Nat.add_sub_cancel _ _) (fun _ _ => rfl)
  · intro p hp
    obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rwa [Nat.sub_add_cancel
      (hh.trans hl.le)]⟩
  · intro p hp
    exact Nat.sub_add_cancel (hh.trans (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1.le)

private theorem detect {H : Finset ℕ} {N g t m : ℕ} {w : ℕ → ℝ}
    (ht : ∀ h ∈ H, g * t + h ≤ N) (hw : ∀ n, 0 ≤ w n) (hs : ∀ n, w n ≠ 0 → g ∣ n)
    (hpos : ((m - 1 : ℕ) : ℝ) * (∑ n ∈ Finset.range (2 * N + 1), w n) <
      ∑ h ∈ H, ∑ p ∈ block N, w (p - h)) :
    ∃ n, m ≤ primeShiftCount H (g * n) ∧ t < n := by
  by_contra hno
  apply hpos.not_ge
  calc
    _ = ∑ h ∈ H, ∑ n ∈ Finset.range (2 * N + 1),
        if n + h ∈ block N then w n else 0 := by
      exact Finset.sum_congr rfl fun h hh => shift_sum ((Nat.le_add_left _ _).trans (ht h hh)) w
    _ ≤ _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      by_cases hz : w n = 0
      · simp [hz]
      apply mul_le_mul_of_nonneg_right _ (hw n)
      suffices (H.filter fun h => n + h ∈ block N).card ≤ m - 1 by exact_mod_cast this
      by_contra! hb
      obtain ⟨h, hh⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hb)
      obtain ⟨hhH, hp⟩ := Finset.mem_filter.mp hh
      obtain ⟨j, rfl⟩ := hs n hz
      refine hno ⟨j, le_trans (show m ≤ (H.filter fun h => g * j + h ∈ block N).card by omega)
        (Finset.card_le_card ?_), ?_⟩
      · intro x hx
        obtain ⟨hxH, hblock⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hxH, (Finset.mem_filter.mp hblock).2⟩
      · have hlt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
        by_contra! hj
        have := Nat.mul_le_mul_left g hj
        have := ht h hhH
        omega

private theorem many_forms {g m : ℕ} {H : Finset ℕ} (hg : 0 < g)
    (hk : 512000 * ((m : ℝ) + 1) ≤ (harmonic H.card : ℝ)) (hpos : ∀ b ∈ H, 0 < b)
    (hadm : ∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ h ∈ H, ¬ p ∣ g * n + h) :
    {n : ℕ | m ≤ primeShiftCount H (g * n)}.Infinite := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  obtain ⟨C, hC⟩ := sieve_packet (G := 8 * ((m : ℝ) + 1)) hg (by linarith) (by linarith) hpos hadm
  refine Set.infinite_of_forall_exists_gt fun t => ?_
  have hlarge : ∀ᶠ N in atTop, ∀ h ∈ H, g * t + h ≤ N :=
    (eventually_ge_atTop (g * t + H.sup id)).mono fun _ hN h hh =>
      (Nat.add_le_add_left (Finset.le_sup (f := id) hh) _).trans hN
  obtain ⟨N, ⟨c, hc⟩, hd, hb, hu, hl, ht, hn⟩ := (hC.and_frequently
    ((prime_dispersion (C + 1)).and_eventually (block_lower.and ((weight_upper C).and
      ((weight_lower C H).and (hlarge.and (eventually_gt_atTop 0))))))).exists
  have hN : (0 : ℝ) < N := by exact_mod_cast hn
  refine detect ht hc.nonneg hc.support ?_
  have hgain := mul_le_mul_of_nonneg_left hc.gain (Nat.cast_nonneg (block N).card)
  have hb' := mul_le_mul_of_nonneg_left hb (by linarith : (0 : ℝ) ≤ m + 1)
  have hw := mul_le_mul (Nat.cast_le.mpr (Nat.sub_le m 1) : ((m - 1 : ℕ) : ℝ) ≤ m) (hu hc)
    (Finset.sum_nonneg fun n _ => hc.nonneg n) hm0
  linarith only [hN, hgain, hb', hw, hl hd hc]

namespace Internal

-- For every `m : ℕ`, sufficiently many distinct positive shifts `h` with common `g > 0`
-- give at least `m` primes `g * n + h` for infinitely many `n`, provided each prime `p`
-- admits an `n` for which none of the forms is divisible by `p`.
theorem exists_infinite_le_card_prime (m : ℕ) : ∃ K : ℕ, ∀ {g : ℕ} {H : Finset ℕ}, 0 < g →
    K ≤ H.card → (∀ b ∈ H, 0 < b) → (∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ h ∈ H, ¬ p ∣ g * n + h) →
    {n : ℕ | m ≤ (H.filter fun h => (g * n + h).Prime).card}.Infinite := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨K, hK⟩ := (hlog.eventually (eventually_ge_atTop (512000 * ((m : ℝ) + 1)))).exists
  exact ⟨K, fun hg hcard hpos hadm => many_forms hg (hK.trans ((log_mono_nat
    (hcard.trans (Nat.le_succ _))).trans (log_add_one_le_harmonic _))) hpos hadm⟩

end Internal

-- The product of the odd primes `p ≤ K`.
private def oddPrimeProd (K : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (K + 1)).filter (fun p => p.Prime ∧ p ≠ 2), p

private theorem oddPrimeProd_pos (K : ℕ) : 0 < oddPrimeProd K :=
  Finset.prod_pos fun _ hp => (Finset.mem_filter.mp hp).2.1.pos

private theorem not_two_dvd_oddPrimeProd (K : ℕ) : ¬ 2 ∣ oddPrimeProd K := by
  intro h
  obtain ⟨p, hp, h2p⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp h
  have hp' := (Finset.mem_filter.mp hp).2
  exact hp'.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp'.1).mp h2p).symm

private theorem dvd_oddPrimeProd {K p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpK : p ≤ K) :
    p ∣ oddPrimeProd K :=
  Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hp2⟩)

private theorem two_pow_sub_lt {a b c : ℕ} (hab : a < b) (hbc : b < c) :
    2 ^ b - 2 ^ a < 2 ^ c - 2 ^ b := by
  have h1 : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) hab
  have h2 : 2 ^ b * 2 ≤ 2 ^ c := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by norm_num) hbc
  have h0 : 0 < 2 ^ a := Nat.two_pow_pos a
  generalize 2 ^ a = x at *
  generalize 2 ^ b = y at *
  generalize 2 ^ c = z at *
  omega

-- With `P = oddPrimeProd K * n` and `n ≥ 1`, every prime in `[P + 2, P + K]` is `P + 2 ^ e`.
private theorem eq_add_two_pow_of_prime {K n r : ℕ} (hn : 0 < n) (hr : r.Prime)
    (hlo : oddPrimeProd K * n + 2 ≤ r) (hhi : r ≤ oddPrimeProd K * n + K) :
    ∃ e, r = oddPrimeProd K * n + 2 ^ e := by
  have hPpos : 0 < oddPrimeProd K * n := Nat.mul_pos (oddPrimeProd_pos K) hn
  obtain ⟨y, rfl⟩ : ∃ y, r = oddPrimeProd K * n + y := ⟨r - oddPrimeProd K * n, by omega⟩
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd y with ⟨e, rfl⟩ | ⟨q, hq, hqy, hodd⟩
  · exact ⟨e, rfl⟩
  · exfalso
    have hq2 : q ≠ 2 := by rintro rfl; exact absurd hodd (by decide)
    have hqle : q ≤ y := Nat.le_of_dvd (by omega) hqy
    have hqP : q ∣ oddPrimeProd K * n := (dvd_oddPrimeProd hq hq2 (by omega)).mul_right n
    have hqr := (Nat.prime_dvd_prime_iff_eq hq hr).mp (dvd_add hqP hqy)
    omega

-- If `[P + 2, P + K]` holds at least four primes, the three gaps after the first of them
-- increase.
private theorem gaps_increasing_of_four_le {K n : ℕ} (hn : 0 < n)
    (h4 : Nat.count Nat.Prime (oddPrimeProd K * n + 2) + 4 ≤
      Nat.count Nat.Prime (oddPrimeProd K * n + K + 1)) :
    primeGap (Nat.count Nat.Prime (oddPrimeProd K * n + 2)) <
        primeGap (Nat.count Nat.Prime (oddPrimeProd K * n + 2) + 1) ∧
      primeGap (Nat.count Nat.Prime (oddPrimeProd K * n + 2) + 1) <
        primeGap (Nat.count Nat.Prime (oddPrimeProd K * n + 2) + 2) := by
  set P := oddPrimeProd K * n with hP
  set N₀ := Nat.count Nat.Prime (P + 2) with hN₀
  have hinf := Nat.infinite_setOfPred_prime
  have hform : ∀ j, N₀ ≤ j → j ≤ N₀ + 3 → ∃ e, Nat.nth Nat.Prime j = P + 2 ^ e := by
    intro j hj1 hj2
    refine eq_add_two_pow_of_prime hn (Nat.prime_nth_prime j) ?_ ?_
    · exact (Nat.count_le_iff_le_nth hinf).mp hj1
    · have := Nat.nth_lt_of_lt_count (show j < Nat.count Nat.Prime (P + K + 1) by omega)
      omega
  obtain ⟨e0, he0⟩ := hform N₀ le_rfl (by omega)
  obtain ⟨e1, he1⟩ := hform (N₀ + 1) (by omega) (by omega)
  obtain ⟨e2, he2⟩ := hform (N₀ + 2) (by omega) (by omega)
  obtain ⟨e3, he3⟩ := hform (N₀ + 3) (by omega) (by omega)
  have hmono := Nat.nth_strictMono hinf
  have h01 : e0 < e1 := (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp <| by
    have := hmono (show N₀ < N₀ + 1 by omega)
    rw [he0, he1] at this
    omega
  have h12 : e1 < e2 := (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp <| by
    have := hmono (show N₀ + 1 < N₀ + 2 by omega)
    rw [he1, he2] at this
    omega
  have h23 : e2 < e3 := (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp <| by
    have := hmono (show N₀ + 2 < N₀ + 3 by omega)
    rw [he2, he3] at this
    omega
  simp only [primeGap, add_assoc, Nat.reduceAdd]
  rw [he0, he1, he2, he3, Nat.add_sub_add_left, Nat.add_sub_add_left, Nat.add_sub_add_left]
  exact ⟨two_pow_sub_lt h01 h12, two_pow_sub_lt h12 h23⟩

-- Every prime `p` leaves some `g * n + 2 ^ j`, `1 ≤ j ≤ k`, free of `p`: take `n = 1` for
-- `p = 2` (as `g` is odd) and `n = 0` otherwise.
private theorem admissible_two_pows (k : ℕ) (p : ℕ) (hp : p.Prime) :
    ∃ n : ℕ, ∀ h ∈ (Finset.Icc 1 k).image (2 ^ ·), ¬ p ∣ oddPrimeProd (2 ^ k) * n + h := by
  by_cases hp2 : p = 2
  · subst hp2
    refine ⟨1, fun h hh hdvd => ?_⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hh
    have h2j : 2 ∣ 2 ^ j := dvd_pow_self 2 (by have := (Finset.mem_Icc.mp hj).1; omega)
    have := (Nat.dvd_add_left h2j).mp hdvd
    rw [mul_one] at this
    exact not_two_dvd_oddPrimeProd _ this
  · refine ⟨0, fun h hh hdvd => ?_⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hh
    rw [mul_zero, zero_add] at hdvd
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd))

-- Four primes among the `g * n + 2 ^ j` give four primes in `[g * n + 2, g * n + 2 ^ k]`.
private theorem four_le_count_window {k n : ℕ}
    (h4 : 4 ≤ (((Finset.Icc 1 k).image (2 ^ ·)).filter
      fun h => (oddPrimeProd (2 ^ k) * n + h).Prime).card) :
    Nat.count Nat.Prime (oddPrimeProd (2 ^ k) * n + 2) + 4 ≤
      Nat.count Nat.Prime (oddPrimeProd (2 ^ k) * n + 2 ^ k + 1) := by
  set P := oddPrimeProd (2 ^ k) * n with hP
  set S := ((Finset.Icc 1 k).image (2 ^ ·)).filter fun h => (P + h).Prime with hS
  have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hmem : ∀ h ∈ S, 2 ≤ h ∧ h ≤ 2 ^ k ∧ (P + h).Prime := by
    intro h hh
    obtain ⟨hh1, hh2⟩ := Finset.mem_filter.mp hh
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hh1
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    exact ⟨le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hj1),
      Nat.pow_le_pow_right (by norm_num) hj2, hh2⟩
  have hinj : Set.InjOn (fun h => h - 2) S := by
    intro x hx y hy hxy
    have := (hmem x hx).1
    have := (hmem y hy).1
    simp only at hxy
    omega
  have hsub : S.image (fun h => h - 2) ⊆
      (Finset.range (2 ^ k - 1)).filter fun x => (P + 2 + x).Prime := by
    intro x hx
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨h1, h2, h3⟩ := hmem h hh
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rwa [show P + 2 + (h - 2) = P + h by omega]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at hcard
  rw [show P + 2 ^ k + 1 = P + 2 + (2 ^ k - 1) by omega,
    Nat.count_add Nat.Prime (P + 2) (2 ^ k - 1),
    Nat.count_eq_card_filter_range (fun x => (P + 2 + x).Prime)]
  omega

/--
**Erdős Problem 6 (increasing prime gaps).** Let $p_0 = 2$, $p_1 = 3$, $p_2 = 5, \dots$ be the
primes in increasing order and let $d_n = p_{n+1} - p_n$ be the prime gap at $n$. There are
infinitely many natural numbers $n$ with $d_n < d_{n+1} < d_{n+2}$.

This was proved by Banks, Freiberg and Turnage-Butterbaugh using the Maynard–Tao machinery.

Source:
William D. Banks, Tristan Freiberg, and Caroline L. Turnage-Butterbaugh, Consecutive primes in
tuples, Acta Arith. 167 (2015), 261-266; arXiv:1311.7003, https://arxiv.org/abs/1311.7003. Moved
from `OpenConjectures/NumberTheory/ErdosProblem6`.
-/
public theorem conjecture_holds : conjecture := by
  obtain ⟨k, hk⟩ := large_dimension
  have hcard : ((Finset.Icc 1 k).image (2 ^ ·)).card = k := by
    rw [Finset.card_image_of_injective _ (Nat.pow_right_injective le_rfl), Nat.card_Icc]
    omega
  have hlarge : 10000000 ≤ (harmonic ((Finset.Icc 1 k).image (2 ^ ·)).card : ℝ) := by
    rwa [hcard]
  have hpos : ∀ b ∈ (Finset.Icc 1 k).image (2 ^ ·), 0 < b := by
    intro b hb
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    exact Nat.two_pow_pos j
  have hinf := many_forms (m := 4) (oddPrimeProd_pos _) (le_trans (by norm_num) hlarge) hpos
    (admissible_two_pows k)
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  obtain ⟨n, hn, han⟩ := hinf.exists_gt (Nat.nth Nat.Prime a)
  have hn0 : 0 < n := by omega
  have hP : n ≤ oddPrimeProd (2 ^ k) * n := Nat.le_mul_of_pos_left n (oddPrimeProd_pos _)
  refine ⟨Nat.count Nat.Prime (oddPrimeProd (2 ^ k) * n + 2),
    gaps_increasing_of_four_le hn0 (four_le_count_window hn), ?_⟩
  exact (Nat.lt_nth_iff_count_lt (p := Nat.Prime) Nat.infinite_setOfPred_prime).mpr (by omega)

end MathlibExt.NumberTheory.ErdosProblem6Wanted
