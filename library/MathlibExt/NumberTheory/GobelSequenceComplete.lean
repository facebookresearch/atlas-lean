/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The logarithmic remainder argument in `GobelExpansionComplete` is adapted from:

`Mathlib/Analysis/SpecialFunctions/Log/Deriv.lean` (Mathlib):
Copyright (c) 2018 Chris Hughes. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Chris Hughes, Abhimanyu Pallavi Sudhir, Jean Lo, Calle Sönne
-/

module

public import MathlibExt.NumberTheory.GobelSequence
public import MathlibExt.NumberTheory.GobelSequenceAsymptoticExpansion
public import MathlibExt.NumberTheory.GobelSequenceError
public import MathlibExt.NumberTheory.GobelSequenceRootLimit
public import MathlibExt.NumberTheory.GobelSequenceRoots
public import MathlibExt.NumberTheory.GobelSequenceSomosBound
public import MathlibExt.NumberTheory.SomosLikeRoots
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import MathlibExt.NumberTheory.GobelSequenceGobelSequenceErrorEqTsumLe
public import MathlibExt.NumberTheory.GobelResidue
public import MathlibExt.NumberTheory.GobelSequenceGobelSequenceIntegralLeSixAndSevenIff
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Complete proofs for the $(k, l)$-Göbel sequence targets

This module proves the remaining three `theorem_wanted` statements from
`WantedExt.NumberTheory.GobelSequenceWanted` (Gima, Matsusaka, Miyazaki, and Yara,
*On Integrality and Asymptotic Behavior of the (k, l)-Göbel Sequences*,
Journal of Integer Sequences 27 (2024), Article 24.8.1):

* `MetaMathlibExt.gobelSequence_padic_key_properties` (Lemma 5)
* `MetaMathlibExt.somos_tsum_asymptotic_expansion` (Theorem 15 / Sondow–Hadjicostas)
* `MetaMathlibExt.gobelSequence_residues_singleton_or_injective` (Theorem 18)
-/

namespace MetaMathlibExt

open Filter Topology Asymptotics Finset Polynomial Set

@[expose] public section

/-! ### Part 1: $p$-adic key properties (`gobelSequence_padic_key_properties`) -/

section PadicKeyProperties

private def ValGe (p : ℕ) (s : ℤ) (x : ℚ) : Prop :=
  x = 0 ∨ s ≤ padicValRat p x

private lemma valGe_zero {p : ℕ} (s : ℤ) : ValGe p s 0 := Or.inl rfl

private lemma valGe_zero_iff {p : ℕ} (x : ℚ) : ValGe p 0 x ↔ 0 ≤ padicValRat p x := by
  constructor
  · rintro (rfl | h)
    · simp
    · exact h
  · intro h
    exact Or.inr h

private lemma valGe_mono {p : ℕ} {s t : ℤ} {x : ℚ} (hst : s ≤ t) (hx : ValGe p t x) :
    ValGe p s x :=
  hx.imp_right (le_trans hst)

private lemma valGe_neg {p : ℕ} {s : ℤ} {x : ℚ} (hx : ValGe p s x) : ValGe p s (-x) := by
  rcases hx with rfl | hx
  · exact Or.inl neg_zero
  · exact Or.inr (by simpa [padicValRat.neg] using hx)

private lemma valGe_natCast {p : ℕ} (m : ℕ) : ValGe p 0 (m : ℚ) :=
  Or.inr (zero_le_padicValRat_of_nat m)

variable {p : ℕ} [Fact p.Prime]

private lemma valGe_add {s : ℤ} {x y : ℚ} (hx : ValGe p s x) (hy : ValGe p s y) :
    ValGe p s (x + y) := by
  rcases hx with rfl | hx
  · simpa using hy
  rcases hy with rfl | hy
  · rw [add_zero]; exact Or.inr hx
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  · exact Or.inr ((le_min hx hy).trans (padicValRat.min_le_padicValRat_add hxy))

private lemma valGe_sub {s : ℤ} {x y : ℚ} (hx : ValGe p s x) (hy : ValGe p s y) :
    ValGe p s (x - y) := by
  rw [sub_eq_add_neg]
  exact valGe_add hx (valGe_neg hy)

private lemma valGe_mul {s t : ℤ} {x y : ℚ} (hx : ValGe p s x) (hy : ValGe p t y) :
    ValGe p (s + t) (x * y) := by
  rcases hx with rfl | hx
  · exact Or.inl (zero_mul y)
  rcases hy with rfl | hy
  · exact Or.inl (mul_zero x)
  by_cases hx0 : x = 0
  · exact Or.inl (by simp [hx0])
  by_cases hy0 : y = 0
  · exact Or.inl (by simp [hy0])
  exact Or.inr (by rw [padicValRat.mul hx0 hy0]; linarith)

private lemma valGe_intCast_of_dvd {r : ℕ} {z : ℤ} (h : ((p : ℤ) ^ r) ∣ z) :
    ValGe p r (z : ℚ) := by
  by_cases hz : z = 0
  · exact Or.inl (by simp [hz])
  refine Or.inr ?_
  have hp : p.Prime := Fact.out
  obtain ⟨q, rfl⟩ := h
  have hq : q ≠ 0 := right_ne_zero_of_mul hz
  have hpr : ((p : ℚ) ^ r) ≠ 0 := pow_ne_zero r (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq
  rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, padicValRat.mul hpr hq',
    padicValRat.pow (p : ℚ), padicValRat.self hp.one_lt, mul_one]
  have hqv : 0 ≤ padicValRat p (q : ℚ) := by
    rw [padicValRat.of_int]
    exact Nat.cast_nonneg _
  linarith

private lemma valGe_div_nat {s : ℤ} {x : ℚ} {m : ℕ} (hm : m ≠ 0) (hx : ValGe p s x) :
    ValGe p (s - padicValNat p m) (x / m) := by
  rcases hx with rfl | hx
  · exact Or.inl (zero_div _)
  by_cases hx0 : x = 0
  · exact Or.inl (by simp [hx0])
  have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  refine Or.inr ?_
  rw [padicValRat.div hx0 hm', padicValRat.of_nat, Nat.padicValNat_def]
  linarith

private lemma valGe_pow_zero {k : ℕ} {x : ℚ} (hx : ValGe p 0 x) : ValGe p 0 (x ^ k) := by
  induction k with
  | zero => exact Or.inr (by simp)
  | succ k ih =>
    rw [pow_succ]
    simpa using valGe_mul ih hx

private lemma valGe_sub_pow {k : ℕ} {s : ℤ} {x y : ℚ}
    (hx : ValGe p 0 x) (hy : ValGe p 0 y) (hxy : ValGe p s (x - y)) :
    ValGe p s (x ^ k - y ^ k) := by
  induction k with
  | zero => simp [valGe_zero]
  | succ k ih =>
    have hsp : x ^ (k + 1) - y ^ (k + 1) = (x - y) * x ^ k + y * (x ^ k - y ^ k) := by ring
    rw [hsp]
    have h1 : ValGe p s ((x - y) * x ^ k) := by
      simpa using valGe_mul hxy (valGe_pow_zero hx)
    have h2 : ValGe p s (y * (x ^ k - y ^ k)) := by
      simpa using valGe_mul hy ih
    exact valGe_add h1 h2

private lemma not_dvd_den_of_valGe_zero {x : ℚ} (hx : ValGe p 0 x) : ¬ p ∣ x.den := by
  have hp : p.Prime := Fact.out
  intro hd
  rcases eq_or_ne x 0 with rfl | hx0
  · exact hp.not_dvd_one hd
  have hdef : padicValRat p x = (padicValInt p x.num : ℤ) - (padicValNat p x.den : ℤ) := by
    simp only [padicValRat, Nat.padicValNat_def]
  have hcop : Nat.Coprime x.num.natAbs x.den := x.reduced
  have hndvd_num : ¬ p ∣ x.num.natAbs := fun hn =>
    hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hn hd)
  have hvn : padicValInt p x.num = 0 := by
    rw [padicValInt]
    exact multiplicity_eq_zero_of_not_dvd hndvd_num
  have hvd : 0 < padicValNat p x.den := by
    rw [Nat.padicValNat_def]
    exact one_le_multiplicity_of_dvd x.den_nz hd
  have hge : 0 ≤ padicValRat p x := (valGe_zero_iff x).mp hx
  omega

private lemma valGe_pow_sub_pow_of_modEq_totient {r k₁ k₂ : ℕ} {x : ℚ}
    (hr : 1 ≤ r) (hx : ValGe p 0 x) (hk₁ : r ≤ k₁) (hk₂ : r ≤ k₂)
    (hk : k₁ ≡ k₂ [MOD (p ^ r).totient]) :
    ValGe p r (x ^ k₁ - x ^ k₂) := by
  have hp : p.Prime := Fact.out
  by_cases hx1 : ValGe p 1 x
  · have hpow : ∀ k : ℕ, r ≤ k → ValGe p r (x ^ k) := by
      intro k hk'
      rcases hx1 with rfl | hx1
      · exact Or.inl (zero_pow (by omega))
      by_cases hx0 : x = 0
      · exact Or.inl (by rw [hx0, zero_pow (by omega)])
      refine Or.inr ?_
      rw [padicValRat.pow x]
      have hk_int : (r : ℤ) ≤ (k : ℤ) := Int.ofNat_le.mpr hk'
      nlinarith
    exact valGe_sub (hpow k₁ hk₁) (hpow k₂ hk₂)
  · have hx0 : x ≠ 0 := fun h => hx1 (Or.inl h)
    have hv0 : padicValRat p x = 0 := by
      have hge : 0 ≤ padicValRat p x := (valGe_zero_iff x).mp hx
      have hlt : padicValRat p x < 1 := by
        by_contra h
        push Not at h
        exact hx1 (Or.inr h)
      omega
    have hnum_ne : x.num ≠ 0 := Rat.num_ne_zero.mpr hx0
    have hden_ne : x.den ≠ 0 := x.den_nz
    have hdef : padicValRat p x = (padicValInt p x.num : ℤ) - (padicValNat p x.den : ℤ) := by
      simp only [padicValRat, Nat.padicValNat_def]
    rw [hv0] at hdef
    have hndvd_den : ¬ p ∣ x.den := not_dvd_den_of_valGe_zero hx
    have hndvd_num : ¬ p ∣ x.num.natAbs := by
      intro hn
      have hvd : padicValNat p x.den = 0 := by
        rw [Nat.padicValNat_def]
        exact multiplicity_eq_zero_of_not_dvd hndvd_den
      have hvn : 0 < padicValInt p x.num := by
        rw [padicValInt]
        exact one_le_multiplicity_of_dvd (Int.natAbs_ne_zero.mpr hnum_ne) hn
      omega
    have hcop_den : Nat.Coprime x.den (p ^ r) :=
      (hp.coprime_iff_not_dvd.mpr hndvd_den).symm.pow_right r
    have hcop_num : Nat.Coprime x.num.natAbs (p ^ r) :=
      (hp.coprime_iff_not_dvd.mpr hndvd_num).symm.pow_right r
    have hunit_pow : ∀ u : (ZMod (p ^ r))ˣ, (u : ZMod (p ^ r)) ^ k₁ = (u : ZMod (p ^ r)) ^ k₂ := by
      intro u
      have htot : (u : ZMod (p ^ r)) ^ (p ^ r).totient = 1 := by
        have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
        rw [← Units.val_pow_eq_pow_val, ZMod.pow_totient u, Units.val_one]
      have hstep : ∀ e : ℕ, (u : ZMod (p ^ r)) ^ e =
          (u : ZMod (p ^ r)) ^ (e % (p ^ r).totient) := by
        intro e
        conv_lhs => rw [← Nat.div_add_mod e (p ^ r).totient]
        rw [pow_add, pow_mul, htot, one_pow, one_mul]
      rw [hstep k₁, hstep k₂, hk]
    have hden_unit : IsUnit (x.den : ZMod (p ^ r)) :=
      (ZMod.isUnit_iff_coprime x.den (p ^ r)).mpr hcop_den
    have hnum_unit : IsUnit (x.num : ZMod (p ^ r)) := by
      have habs : IsUnit (x.num.natAbs : ZMod (p ^ r)) :=
        (ZMod.isUnit_iff_coprime x.num.natAbs (p ^ r)).mpr hcop_num
      rcases Int.natAbs_eq x.num with h | h
      · rw [h, Int.cast_natCast]; exact habs
      · rw [h, Int.cast_neg, Int.cast_natCast]; exact habs.neg
    obtain ⟨u_num, hu_num⟩ := hnum_unit
    obtain ⟨u_den, hu_den⟩ := hden_unit
    have hzmod : ((x.num ^ k₁ * (x.den : ℤ) ^ k₂ - x.num ^ k₂ * (x.den : ℤ) ^ k₁ : ℤ) :
        ZMod (p ^ r)) = 0 := by
      push_cast
      rw [← hu_num, ← hu_den, hunit_pow u_num, hunit_pow u_den, sub_self]
    have hdvd : ((p : ℤ) ^ r) ∣
        (x.num ^ k₁ * (x.den : ℤ) ^ k₂ - x.num ^ k₂ * (x.den : ℤ) ^ k₁) := by
      have hdvd' : ((p ^ r : ℕ) : ℤ) ∣
          (x.num ^ k₁ * (x.den : ℤ) ^ k₂ - x.num ^ k₂ * (x.den : ℤ) ^ k₁) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact hzmod
      simpa using hdvd'
    have hnum_val : ValGe p r
        ((x.num ^ k₁ * (x.den : ℤ) ^ k₂ - x.num ^ k₂ * (x.den : ℤ) ^ k₁ : ℤ) : ℚ) :=
      valGe_intCast_of_dvd hdvd
    have hden_pow_ne : x.den ^ (k₁ + k₂) ≠ 0 := pow_ne_zero _ hden_ne
    have hden_pow_val : padicValNat p (x.den ^ (k₁ + k₂)) = 0 := by
      rw [Nat.padicValNat_def, Nat.multiplicity_pow x.den (k₁ + k₂),
        multiplicity_eq_zero_of_not_dvd hndvd_den, mul_zero]
    have hxeq : x ^ k₁ - x ^ k₂ =
        ((x.num ^ k₁ * (x.den : ℤ) ^ k₂ - x.num ^ k₂ * (x.den : ℤ) ^ k₁ : ℤ) : ℚ) /
          ((x.den ^ (k₁ + k₂) : ℕ) : ℚ) := by
      have hden_q : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_ne
      conv_lhs => rw [← Rat.num_div_den x]
      push_cast
      rw [div_pow, div_pow, pow_add]
      field_simp [hden_q]
    rw [hxeq]
    simpa [hden_pow_val] using valGe_div_nat hden_pow_ne hnum_val

private lemma padicValRat_gobelSequence_nonneg_of_lt (k l n : ℕ)
    (hn : 1 ≤ n) (hnp : n < p) :
    0 ≤ padicValRat p (gobelSequence k l n) := by
  rw [← valGe_zero_iff]
  induction n, hn using Nat.le_induction with
  | base =>
    rw [gobelSequence_one]
    exact valGe_natCast l
  | succ n hn ih =>
    have hih : ValGe p 0 (gobelSequence k l n) := ih (by omega)
    have hrec := gobelSequence_succ k l n hn
    have hden : (n + 1 : ℚ) ≠ 0 := by positivity
    have hgs : gobelSequence k l (n + 1) =
        gobelSequence k l n * ((n : ℚ) + gobelSequence k l n ^ (k - 1)) / ((n + 1 : ℕ) : ℚ) := by
      push_cast
      rw [eq_div_iff hden, mul_comm]
      exact hrec
    rw [hgs]
    have hnum : ValGe p 0 (gobelSequence k l n * ((n : ℚ) + gobelSequence k l n ^ (k - 1))) := by
      simpa using valGe_mul hih (valGe_add (valGe_natCast n) (valGe_pow_zero hih))
    have hndvd : ¬ p ∣ (n + 1) := Nat.not_dvd_of_pos_of_lt (Nat.succ_pos n) hnp
    have hv0 : padicValNat p (n + 1) = 0 := by
      rw [Nat.padicValNat_def]
      exact multiplicity_eq_zero_of_not_dvd hndvd
    simpa [hv0] using valGe_div_nat (Nat.succ_ne_zero n) hnum

private lemma padicValRat_gobelSequence_succ_neg {k l n : ℕ}
    (hk : 1 ≤ k) (hn : 1 ≤ n) (hneg : padicValRat p (gobelSequence k l n) < 0) :
    padicValRat p (gobelSequence k l (n + 1)) < 0 := by
  have hrec := gobelSequence_succ k l n hn
  have hden : (n + 1 : ℚ) ≠ 0 := by positivity
  have hgs : gobelSequence k l (n + 1) =
      gobelSequence k l n * ((n : ℚ) + gobelSequence k l n ^ (k - 1)) / (n + 1 : ℚ) := by
    rw [eq_div_iff hden, mul_comm]
    exact hrec
  by_cases hk1 : k = 1
  · subst hk1
    have : gobelSequence 1 l (n + 1) = gobelSequence 1 l n := by
      rw [hgs, Nat.sub_self, pow_zero, mul_div_cancel_right₀ _ hden]
    rwa [this]
  · have hg0 : gobelSequence k l n ≠ 0 := by
      intro h0
      rw [h0, padicValRat.zero] at hneg
      exact lt_irrefl 0 hneg
    have hv_pow : padicValRat p (gobelSequence k l n ^ (k - 1)) < padicValRat p (n : ℚ) := by
      rw [padicValRat.pow (gobelSequence k l n)]
      have hnn : 0 ≤ padicValRat p (n : ℚ) := zero_le_padicValRat_of_nat n
      have hk' : (1 : ℤ) ≤ ((k - 1 : ℕ) : ℤ) := by omega
      nlinarith
    have hsum_ne : (n : ℚ) + gobelSequence k l n ^ (k - 1) ≠ 0 := by
      intro h0
      have heq : gobelSequence k l n ^ (k - 1) = -(n : ℚ) := eq_neg_of_add_eq_zero_right h0
      rw [heq, padicValRat.neg] at hv_pow
      exact lt_irrefl _ hv_pow
    have hv_sum : padicValRat p ((n : ℚ) + gobelSequence k l n ^ (k - 1)) =
        padicValRat p (gobelSequence k l n ^ (k - 1)) := by
      have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpow_ne : gobelSequence k l n ^ (k - 1) ≠ 0 := pow_ne_zero _ hg0
      rw [padicValRat.add_eq_min hsum_ne hn_ne hpow_ne (ne_of_gt hv_pow),
        min_eq_right hv_pow.le]
    rw [hgs, padicValRat.div (mul_ne_zero hg0 hsum_ne) hden, padicValRat.mul hg0 hsum_ne,
      hv_sum, padicValRat.pow (gobelSequence k l n)]
    have hden_nn : 0 ≤ padicValRat p ((n + 1 : ℕ) : ℚ) := zero_le_padicValRat_of_nat (n + 1)
    have hden_eq : padicValRat p ((n : ℚ) + 1) = padicValRat p ((n + 1 : ℕ) : ℚ) := by
      push_cast; rfl
    rw [hden_eq]
    have hk' : (1 : ℤ) ≤ ((k - 1 : ℕ) : ℤ) := by omega
    nlinarith

private lemma padic_congr_step {N r k₁ k₂ l₁ l₂ n : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : 1 ≤ n) (hnN : n < N)
    (hr_eq : r = padicValNat p N.factorial)
    (hpow_diff : ∀ x : ℚ, ValGe p 0 x → ValGe p (r - padicValNat p n.factorial) (x ^ k₁ - x ^ k₂))
    (hih_iff : 0 ≤ padicValRat p (gobelSequence k₁ l₁ n) ↔
      0 ≤ padicValRat p (gobelSequence k₂ l₂ n))
    (hih_val : 0 ≤ padicValRat p (gobelSequence k₁ l₁ n) →
      ValGe p ((r : ℤ) - padicValNat p n.factorial)
        (gobelSequence k₁ l₁ n - gobelSequence k₂ l₂ n)) :
    (0 ≤ padicValRat p (gobelSequence k₁ l₁ (n + 1)) ↔
      0 ≤ padicValRat p (gobelSequence k₂ l₂ (n + 1))) ∧
    (0 ≤ padicValRat p (gobelSequence k₁ l₁ (n + 1)) →
      ValGe p ((r : ℤ) - padicValNat p (n + 1).factorial)
        (gobelSequence k₁ l₁ (n + 1) - gobelSequence k₂ l₂ (n + 1))) := by
  have hp : p.Prime := Fact.out
  by_cases hg1 : 0 ≤ padicValRat p (gobelSequence k₁ l₁ n)
  · have hg2 : 0 ≤ padicValRat p (gobelSequence k₂ l₂ n) := hih_iff.mp hg1
    have hvg1 : ValGe p 0 (gobelSequence k₁ l₁ n) := (valGe_zero_iff _).mpr hg1
    have hvg2 : ValGe p 0 (gobelSequence k₂ l₂ n) := (valGe_zero_iff _).mpr hg2
    have hdiff_n : ValGe p ((r : ℤ) - padicValNat p n.factorial)
        (gobelSequence k₁ l₁ n - gobelSequence k₂ l₂ n) := hih_val hg1
    have hfact_le : padicValNat p (n + 1).factorial ≤ r := by
      rw [hr_eq, Nat.padicValNat_def, Nat.padicValNat_def]
      have hdvd : p ^ multiplicity p (n + 1).factorial ∣ N.factorial :=
        dvd_trans (pow_multiplicity_dvd p _) (Nat.factorial_dvd_factorial (by omega))
      exact (Nat.pow_dvd_iff_le_multiplicity hp.ne_one (Nat.factorial_ne_zero N)).mp hdvd
    have hfact_succ : padicValNat p (n + 1).factorial =
        padicValNat p n.factorial + padicValNat p (n + 1) := by
      rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def,
        Nat.factorial_succ, Nat.multiplicity_mul (Nat.succ_ne_zero n) (Nat.factorial_ne_zero n),
        add_comm]
    have hs1_nn : 0 ≤ (r : ℤ) - padicValNat p (n + 1).factorial := by omega
    have hrec1 := gobelSequence_succ k₁ l₁ n hn
    have hrec2 := gobelSequence_succ k₂ l₂ n hn
    have hden : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hpow_mul : ∀ (k : ℕ) (x : ℚ), 1 ≤ k → x * x ^ (k - 1) = x ^ k := by
      intro k x hk
      conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']
    have hsub_eq : gobelSequence k₁ l₁ (n + 1) - gobelSequence k₂ l₂ (n + 1) =
        ((n : ℚ) * (gobelSequence k₁ l₁ n - gobelSequence k₂ l₂ n) +
          ((gobelSequence k₁ l₁ n ^ k₁ - gobelSequence k₁ l₁ n ^ k₂) +
            (gobelSequence k₁ l₁ n ^ k₂ - gobelSequence k₂ l₂ n ^ k₂))) / ((n + 1 : ℕ) : ℚ) := by
      rw [eq_div_iff hden, sub_mul, mul_comm _ ((n + 1 : ℕ) : ℚ), mul_comm _ ((n + 1 : ℕ) : ℚ)]
      push_cast
      rw [hrec1, hrec2, mul_add, mul_add, hpow_mul k₁ _ hk₁, hpow_mul k₂ _ hk₂]
      ring
    have hterm1 : ValGe p ((r : ℤ) - padicValNat p n.factorial)
        ((n : ℚ) * (gobelSequence k₁ l₁ n - gobelSequence k₂ l₂ n)) := by
      simpa using valGe_mul (valGe_natCast n) hdiff_n
    have hterm2 : ValGe p ((r : ℤ) - padicValNat p n.factorial)
        (gobelSequence k₁ l₁ n ^ k₁ - gobelSequence k₁ l₁ n ^ k₂) :=
      hpow_diff (gobelSequence k₁ l₁ n) hvg1
    have hterm3 : ValGe p ((r : ℤ) - padicValNat p n.factorial)
        (gobelSequence k₁ l₁ n ^ k₂ - gobelSequence k₂ l₂ n ^ k₂) :=
      valGe_sub_pow hvg1 hvg2 hdiff_n
    have hdiff_succ : ValGe p ((r : ℤ) - padicValNat p (n + 1).factorial)
        (gobelSequence k₁ l₁ (n + 1) - gobelSequence k₂ l₂ (n + 1)) := by
      rw [hsub_eq]
      have hdiv := valGe_div_nat (Nat.succ_ne_zero n) (valGe_add hterm1 (valGe_add hterm2 hterm3))
      have heq_exp : ((r : ℤ) - padicValNat p n.factorial) - padicValNat p (n + 1) =
          (r : ℤ) - padicValNat p (n + 1).factorial := by omega
      rwa [heq_exp] at hdiv
    have hdiff_zero : ValGe p 0 (gobelSequence k₁ l₁ (n + 1) - gobelSequence k₂ l₂ (n + 1)) :=
      valGe_mono hs1_nn hdiff_succ
    refine ⟨?_, fun _ => hdiff_succ⟩
    rw [← valGe_zero_iff, ← valGe_zero_iff]
    constructor
    · intro h1
      have : gobelSequence k₂ l₂ (n + 1) = gobelSequence k₁ l₁ (n + 1) -
          (gobelSequence k₁ l₁ (n + 1) - gobelSequence k₂ l₂ (n + 1)) := by ring
      rw [this]
      exact valGe_sub h1 hdiff_zero
    · intro h2
      have : gobelSequence k₁ l₁ (n + 1) = gobelSequence k₂ l₂ (n + 1) +
          (gobelSequence k₁ l₁ (n + 1) - gobelSequence k₂ l₂ (n + 1)) := by ring
      rw [this]
      exact valGe_add h2 hdiff_zero
  · push Not at hg1
    have hg2 : padicValRat p (gobelSequence k₂ l₂ n) < 0 := by
      by_contra h
      push Not at h
      exact hg1.not_ge (hih_iff.mpr h)
    have h1 := padicValRat_gobelSequence_succ_neg hk₁ hn hg1
    have h2 := padicValRat_gobelSequence_succ_neg hk₂ hn hg2
    refine ⟨⟨fun h => (h1.not_ge h).elim, fun h => (h2.not_ge h).elim⟩,
      fun h => (h1.not_ge h).elim⟩

end PadicKeyProperties

/-- **Key $p$-adic properties of the $(k, l)$-Göbel sequences.** Let $p$ be a prime, let $N \ge 1$
be a natural number, let $r = \nu_p(N!)$, where $\nu_p$ is the $p$-adic valuation on $\mathbb{Q}$
(with $\nu_p(0) = 0$), and write $g_{k,l}$ for the $(k, l)$-Göbel sequence. Write
$\mathbb{Z}_{(p)}$ for the set of rational numbers $x$ with $\nu_p(x) \ge 0$, and for an integer
$s$ write $x \in p^s \mathbb{Z}_{(p)}$ when $x = 0$ or $\nu_p(x) \ge s$. Then:
(1) for all natural numbers $k, l \ge 1$, if $p > N$ then $g_{k,l}(N) \in \mathbb{Z}_{(p)}$;
(2) for all natural numbers $k, l \ge 1$ and $1 \le n \le N$, if
$g_{k,l}(n) \notin \mathbb{Z}_{(p)}$ then $g_{k,l}(n + 1) \notin \mathbb{Z}_{(p)}$;
(3) if $p \le N$, then for all natural numbers $k_1, k_2 \ge r$ with
$k_1 \equiv k_2 \pmod{\varphi(p^r)}$, where $\varphi$ is Euler's totient function, all $l \ge 1$
and all $1 \le n \le N$: $g_{k_1,l}(n) \in \mathbb{Z}_{(p)}$ if and only if
$g_{k_2,l}(n) \in \mathbb{Z}_{(p)}$, and in that case
$g_{k_1,l}(n) - g_{k_2,l}(n) \in p^{r - \nu_p(n!)} \mathbb{Z}_{(p)}$;
(4) if $p \le N$, then for all natural numbers $k, l_1, l_2 \ge 1$ with
$l_1 \equiv l_2 \pmod{p^r}$ and all $1 \le n \le N$: $g_{k,l_1}(n) \in \mathbb{Z}_{(p)}$ if and
only if $g_{k,l_2}(n) \in \mathbb{Z}_{(p)}$, and in that case
$g_{k,l_1}(n) - g_{k,l_2}(n) \in p^{r - \nu_p(n!)} \mathbb{Z}_{(p)}$.

Source: Gima, Matsusaka, Miyazaki, and Yara, *On Integrality and Asymptotic
Behavior of the (k, l)-Göbel Sequences*, Journal of Integer Sequences 27 (2024),
Article 24.8.1, Lemma 5 (`jis-2024-24.8.1-lem-5`). -/
public theorem gobelSequence_padic_key_properties (p : ℕ) (hp : p.Prime)
    (N : ℕ) (hN : 1 ≤ N) :
    (∀ k l : ℕ, 1 ≤ k → 1 ≤ l → N < p → 0 ≤ padicValRat p (gobelSequence k l N)) ∧
    (∀ k l n : ℕ, 1 ≤ k → 1 ≤ l → 1 ≤ n → n ≤ N →
        padicValRat p (gobelSequence k l n) < 0 →
          padicValRat p (gobelSequence k l (n + 1)) < 0) ∧
    (∀ k₁ k₂ l n : ℕ, p ≤ N → 1 ≤ l → 1 ≤ n → n ≤ N →
        padicValNat p N.factorial ≤ k₁ → padicValNat p N.factorial ≤ k₂ →
        k₁ ≡ k₂ [MOD (p ^ padicValNat p N.factorial).totient] →
        ((0 ≤ padicValRat p (gobelSequence k₁ l n) ↔
            0 ≤ padicValRat p (gobelSequence k₂ l n)) ∧
          (0 ≤ padicValRat p (gobelSequence k₁ l n) →
            gobelSequence k₁ l n - gobelSequence k₂ l n = 0 ∨
              ((padicValNat p N.factorial : ℤ) - padicValNat p n.factorial
                ≤ padicValRat p (gobelSequence k₁ l n - gobelSequence k₂ l n))))) ∧
    (∀ k l₁ l₂ n : ℕ, p ≤ N → 1 ≤ k → 1 ≤ l₁ → 1 ≤ l₂ → 1 ≤ n → n ≤ N →
        l₁ ≡ l₂ [MOD p ^ padicValNat p N.factorial] →
        ((0 ≤ padicValRat p (gobelSequence k l₁ n) ↔
            0 ≤ padicValRat p (gobelSequence k l₂ n)) ∧
          (0 ≤ padicValRat p (gobelSequence k l₁ n) →
            gobelSequence k l₁ n - gobelSequence k l₂ n = 0 ∨
              ((padicValNat p N.factorial : ℤ) - padicValNat p n.factorial
                ≤ padicValRat p (gobelSequence k l₁ n - gobelSequence k l₂ n))))) := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k l _ _ hNp
    exact padicValRat_gobelSequence_nonneg_of_lt k l N hN hNp
  · intro k l n hk _ hn _ hneg
    exact padicValRat_gobelSequence_succ_neg hk hn hneg
  · intro k₁ k₂ l n hpN _ hn hnN hk₁ hk₂ hkmod
    set r := padicValNat p N.factorial with hr_def
    have hr1 : 1 ≤ r := by
      rw [hr_def, Nat.padicValNat_def]
      exact one_le_multiplicity_of_dvd (Nat.factorial_ne_zero N)
        ((Nat.Prime.dvd_factorial hp).mpr hpN)
    induction n, hn using Nat.le_induction with
    | base =>
      refine ⟨by simp [gobelSequence_one], fun _ => Or.inl (by simp [gobelSequence_one])⟩
    | succ n hn ih =>
      obtain ⟨hih_iff, hih_val⟩ := ih (by omega)
      exact padic_congr_step (by omega) (by omega) hn (by omega) hr_def
        (fun x hx => valGe_mono (by omega)
          (valGe_pow_sub_pow_of_modEq_totient hr1 hx hk₁ hk₂ hkmod))
        hih_iff hih_val
  · intro k l₁ l₂ n hpN hk _ _ hn hnN hlmod
    set r := padicValNat p N.factorial with hr_def
    induction n, hn using Nat.le_induction with
    | base =>
      refine ⟨by simp [gobelSequence_one], fun _ => ?_⟩
      have h1 : padicValNat p (Nat.factorial 1) = 0 := by
        rw [Nat.padicValNat_def]
        exact multiplicity_eq_zero_of_not_dvd hp.not_dvd_one
      rw [gobelSequence_one, gobelSequence_one, h1, Nat.cast_zero, sub_zero]
      have hdvd : ((p : ℤ) ^ r) ∣ ((l₁ : ℤ) - (l₂ : ℤ)) := by
        rw [← Int.modEq_iff_dvd]
        exact_mod_cast hlmod.symm
      have h := valGe_intCast_of_dvd (p := p) hdvd
      simpa [ValGe] using h
    | succ n hn ih =>
      obtain ⟨hih_iff, hih_val⟩ := ih (by omega)
      exact padic_congr_step hk hk hn (by omega) hr_def
        (fun x _ => by rw [sub_self]; exact valGe_zero _)
        hih_iff hih_val

/-! ### Part 2: Sondow–Hadjicostas asymptotic expansion (`somos_tsum_asymptotic_expansion`) -/

namespace GobelExpansionComplete

private lemma log_remainder (R : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ‖Real.log (1 + x) - ∑ j ∈ range R, (-1 : ℝ) ^ j / (j + 1) * x ^ (j + 1)‖ ≤
      x ^ (R + 1) := by
  let f (y : ℝ) := Real.log (1 + y) - ∑ j ∈ range R, (-1 : ℝ) ^ j / (j + 1) * y ^ (j + 1)
  have hd (y : ℝ) (hy : y ∈ Icc 0 x) : HasDerivAt f ((-y) ^ R / (1 + y)) y := by
    have hy' : 0 < 1 + y := by linarith [hy.1]
    have hterm (j : ℕ) : HasDerivAt
        (fun z : ℝ => (-1 : ℝ) ^ j / (j + 1) * z ^ (j + 1)) ((-y) ^ j) y := by
      convert ((hasDerivAt_pow (j + 1) y).const_mul ((-1 : ℝ) ^ j / (j + 1))) using 1
      rw [Nat.cast_succ, Nat.add_sub_cancel, neg_eq_neg_one_mul y, mul_pow]
      have hj : (j : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    have hlog : HasDerivAt (fun z : ℝ => Real.log (1 + z)) (1 / (1 + y)) y := by
      simpa using ((hasDerivAt_id y).const_add 1).log hy'.ne'
    have hgeom := geom_sum_mul_neg (-y) R
    have hderiv : 1 / (1 + y) - ∑ j ∈ range R, (-y) ^ j = (-y) ^ R / (1 + y) := by
      apply (eq_div_iff hy'.ne').mpr
      rw [sub_mul, div_mul_cancel₀ _ hy'.ne']
      linarith only [hgeom]
    rw [← hderiv]
    exact hlog.sub (.fun_sum fun j _ => hterm j)
  have hb (y : ℝ) (hy : y ∈ Icc 0 x) : ‖(-y) ^ R / (1 + y)‖ ≤ x ^ R := by
    have hy' : 0 ≤ y := hy.1
    rw [norm_div, norm_pow, norm_neg, Real.norm_of_nonneg hy',
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 + y)]
    exact (div_le_self (by positivity) (by linarith)).trans (pow_le_pow_left₀ hy' hy.2 _)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy => (hd y hy).hasDerivWithinAt) hb (convex_Icc 0 x) (left_mem_Icc.mpr hx)
    (right_mem_Icc.mpr hx)
  simpa [f, Real.norm_of_nonneg hx, pow_succ] using h

private noncomputable def moment (k j : ℕ) : ℝ :=
  ∑' m : ℕ, (m + 1 : ℝ) ^ j / (k : ℝ) ^ (m + 1)

private lemma summable_moment {k : ℕ} (hk : 2 ≤ k) (j : ℕ) :
    Summable (fun m : ℕ => (m + 1 : ℝ) ^ j / (k : ℝ) ^ (m + 1)) := by
  have hk' : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hr : ‖(k : ℝ)⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ hk'
  have hs := summable_pow_mul_geometric_of_norm_lt_one j hr
  have hshift := (summable_nat_add_iff 1).mpr hs
  simpa only [Nat.cast_add, Nat.cast_one, inv_pow, div_eq_mul_inv] using hshift

private lemma moment_eq_tsum_nat {k : ℕ} (hk : 2 ≤ k) (j : ℕ) :
    moment k (j + 1) = ∑' i : ℕ, (i : ℝ) ^ (j + 1) / (k : ℝ) ^ i := by
  have hk' : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hr : ‖(k : ℝ)⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ hk'
  have hs : Summable (fun i : ℕ => (i : ℝ) ^ (j + 1) / (k : ℝ) ^ i) := by
    simpa only [inv_pow, div_eq_mul_inv] using summable_pow_mul_geometric_of_norm_lt_one (j + 1) hr
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero j), zero_div, zero_add,
    Nat.cast_add, Nat.cast_one, moment]

private lemma weight_sum {k : ℕ} (hk : 2 ≤ k) :
    (∑' m : ℕ, ((k : ℝ) ^ (m + 1))⁻¹) = 1 / ((k : ℝ) - 1) := by
  have hk' : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hr := inv_lt_one_of_one_lt₀ hk'
  simp_rw [← inv_pow, pow_succ]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by positivity) hr]
  field_simp

private noncomputable def logSeries (k : ℕ) (x : ℝ) : ℝ :=
  ∑' m : ℕ, Real.log (1 + (m + 1 : ℝ) * x) / (k : ℝ) ^ (m + 1)

private noncomputable def logPoly (k R : ℕ) : ℝ[X] :=
  ∑ j ∈ range R, monomial (j + 1) ((-1 : ℝ) ^ j / (j + 1) * moment k (j + 1))

private lemma summable_logSeries {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun m : ℕ => Real.log (1 + (m + 1 : ℝ) * x) / (k : ℝ) ^ (m + 1)) := by
  refine ((summable_moment hk 1).mul_right x).of_nonneg_of_le (fun m => ?_) (fun m => ?_)
  · exact div_nonneg (Real.log_nonneg (by linarith [show 0 ≤ (m + 1 : ℝ) * x by positivity]))
      (by positivity)
  · have h := Real.log_le_sub_one_of_pos (show 0 < 1 + (m + 1 : ℝ) * x by positivity)
    rw [pow_one, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma logPoly_remainder {k : ℕ} (hk : 2 ≤ k) (R : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ‖logSeries k x - (logPoly k R).eval x‖ ≤ moment k (R + 1) * x ^ (R + 1) := by
  let f (m : ℕ) := Real.log (1 + (m + 1 : ℝ) * x) / (k : ℝ) ^ (m + 1)
  let g (j m : ℕ) := (-1 : ℝ) ^ j / (j + 1) * ((m + 1 : ℝ) ^ (j + 1) /
    (k : ℝ) ^ (m + 1)) * x ^ (j + 1)
  have hg (j : ℕ) : Summable (g j) := ((summable_moment hk (j + 1)).mul_left _).mul_right _
  have hf : Summable f := summable_logSeries hk hx
  have hsum : (logPoly k R).eval x = ∑' m : ℕ, ∑ j ∈ range R, g j m := by
    rw [Summable.tsum_finsetSum (fun j _ => hg j)]
    simp only [logPoly, eval_finsetSum, eval_monomial, g, (summable_moment hk _).tsum_mul_left,
      ((summable_moment hk _).mul_left _).tsum_mul_right, moment]
  have hgs : Summable (fun m => ∑ j ∈ range R, g j m) :=
    (hasSum_sum fun j _ => (hg j).hasSum).summable
  rw [show logSeries k x = ∑' m, f m from rfl, hsum, ← hf.tsum_sub hgs, moment,
    ← (summable_moment hk _).tsum_mul_right]
  have hbound (m : ℕ) : ‖f m - ∑ j ∈ range R, g j m‖ ≤
      (m + 1 : ℝ) ^ (R + 1) / (k : ℝ) ^ (m + 1) * x ^ (R + 1) := by
    have heq : (∑ j ∈ range R, g j m) =
        (∑ j ∈ range R, (-1 : ℝ) ^ j / (j + 1) * ((m + 1 : ℝ) * x) ^ (j + 1)) /
          (k : ℝ) ^ (m + 1) := by
      rw [Finset.sum_div]
      apply sum_congr rfl
      intro j _
      simp only [g, mul_pow]
      ring
    rw [heq, show f m = Real.log (1 + (m + 1 : ℝ) * x) / (k : ℝ) ^ (m + 1) from rfl,
      ← sub_div, norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ (k : ℝ) ^ (m + 1)),
      div_mul_eq_mul_div, ← mul_pow]
    exact div_le_div_of_nonneg_right (log_remainder R (by positivity)) (by positivity)
  have hM := (summable_moment hk (R + 1)).mul_right (x ^ (R + 1))
  have hs := hM.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hbound hM)

private lemma logPoly_coeff (k R j : ℕ) : (logPoly k R).coeff (j + 1) =
    if j < R then (-1 : ℝ) ^ j / (j + 1) * moment k (j + 1) else 0 := by
  rw [logPoly, finsetSum_coeff]
  by_cases hj : j < R
  · rw [ite_eq_left hj, Finset.sum_eq_single_of_mem j (mem_range.mpr hj)]
    · simp
    · intro i _ hij
      rw [coeff_monomial_apply, ite_eq_right (by omega)]
  · rw [ite_eq_right hj]
    apply Finset.sum_eq_zero
    intro i hi
    rw [coeff_monomial_apply, ite_eq_right (by have := mem_range.mp hi; omega)]

private lemma logPoly_coeff_zero (k R : ℕ) : (logPoly k R).coeff 0 = 0 := by
  simp [logPoly]

private noncomputable def expTrunc (r : ℕ) (p : ℝ[X]) : ℝ[X] :=
  ∑ h ∈ range (r + 1), C (1 / (h.factorial : ℝ)) * p ^ h

private noncomputable def expPoly (k R : ℕ) : ℝ[X] :=
  expTrunc R (logPoly k R)

private lemma expPoly_coeff (k : ℕ) {r R : ℕ} (hr : r ≤ R) :
    (expPoly k R).coeff r = (expPoly k r).coeff r := by
  have hdiv : (X : ℝ[X]) ^ (r + 1) ∣ logPoly k R - logPoly k r := by
    apply X_pow_dvd_iff.mpr
    intro d hd
    rw [coeff_sub, sub_eq_zero]
    cases d with
    | zero => simp only [logPoly_coeff_zero]
    | succ j => rw [logPoly_coeff, logPoly_coeff, ite_eq_left (by omega), ite_eq_left (by omega)]
  have hX : (X : ℝ[X]) ∣ logPoly k R := X_dvd_iff.mpr (logPoly_coeff_zero k R)
  simp only [expPoly, expTrunc, finsetSum_coeff, coeff_C_mul]
  calc
    _ = ∑ h ∈ range (r + 1), 1 / (h.factorial : ℝ) * (logPoly k R ^ h).coeff r := by
      symm
      apply Finset.sum_subset (range_mono (by omega))
      intro h _ hh
      have hpow := pow_dvd_pow_of_dvd_of_le hX (show r + 1 ≤ h by simpa using hh)
      rw [X_pow_dvd_iff.mp hpow r (by omega), mul_zero]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h _
      have hd := X_pow_dvd_iff.mp (hdiv.trans (sub_dvd_pow_sub_pow _ _ h)) r (by omega)
      rw [coeff_sub, sub_eq_zero] at hd
      rw [hd]

private lemma eval_isBigO_of_X_pow_dvd {p : ℝ[X]} {N : ℕ} (hp : (X : ℝ[X]) ^ N ∣ p) :
    p.eval =O[𝓝 0] (fun x : ℝ => x ^ N) := by
  obtain ⟨q, rfl⟩ := hp
  have hq : q.eval =O[𝓝 0] (fun _ : ℝ => (1 : ℝ)) :=
    isBigO_const_of_tendsto q.continuous.continuousAt.tendsto one_ne_zero
  simpa only [eval_mul, eval_pow, eval_X, mul_one] using
    ((isBigO_refl (fun x : ℝ => x ^ N) (𝓝 0)).mul hq)

private noncomputable def coeff (k r : ℕ) : ℝ := (expPoly k r).coeff r

private lemma coeff_zero (k : ℕ) : coeff k 0 = 1 := by
  simp [coeff, expPoly, expTrunc]

private lemma expPoly_sub_truncation (k R : ℕ) :
    (fun x : ℝ => (expPoly k R).eval x - ∑ r ∈ range (R + 1), coeff k r * x ^ r)
      =O[𝓝 0] (fun x : ℝ => x ^ (R + 1)) := by
  let p : ℝ[X] := ∑ r ∈ range (R + 1), monomial r (coeff k r)
  have h : (X : ℝ[X]) ^ (R + 1) ∣ expPoly k R - p := by
    apply X_pow_dvd_iff.mpr
    intro d hd
    rw [coeff_sub, sub_eq_zero, expPoly_coeff k (by omega : d ≤ R)]
    change coeff k d = p.coeff d
    dsimp only [p]
    rw [finsetSum_coeff, Finset.sum_eq_single_of_mem d (mem_range.mpr hd)]
    · simp
    · intro r _ hr
      rw [coeff_monomial_apply, ite_eq_right hr]
  simpa only [eval_sub, p, eval_finsetSum, eval_monomial] using eval_isBigO_of_X_pow_dvd h

private lemma exp_logSeries_isBigO {k : ℕ} (hk : 2 ≤ k) (R : ℕ) :
    (fun x : ℝ => Real.exp (logSeries k x) - ∑ r ∈ range (R + 1), coeff k r * x ^ r)
      =O[𝓝[Set.Ici 0] 0] (fun x : ℝ => x ^ (R + 1)) := by
  let p := logPoly k R
  let F : Filter ℝ := 𝓝[Set.Ici 0] 0
  have hle : F ≤ 𝓝 0 := nhdsWithin_le_nhds
  have hlog : (fun x : ℝ => logSeries k x - p.eval x) =O[F] (fun x : ℝ => x ^ (R + 1)) := by
    refine IsBigO.of_bound (moment k (R + 1)) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (by simpa only [Real.norm_of_nonneg (pow_nonneg hx (R + 1))] using
      logPoly_remainder hk R hx)
  have hp : p.eval =O[F] (fun x : ℝ => x) := by
    have hX : (X : ℝ[X]) ^ 1 ∣ p := by
      rw [pow_one, X_dvd_iff]
      exact logPoly_coeff_zero k R
    simpa only [pow_one] using (eval_isBigO_of_X_pow_dvd hX).mono hle
  have hId : Tendsto (fun x : ℝ => x) F (𝓝 0) := hle
  have ht : Tendsto p.eval F (𝓝 0) := hp.trans_tendsto hId
  have hd : Tendsto (fun x => logSeries k x - p.eval x) F (𝓝 0) := by
    apply hlog.trans_tendsto
    simpa only [zero_pow (Nat.succ_ne_zero R)] using hId.pow (R + 1)
  have hexp : (fun x => Real.exp (logSeries k x) - Real.exp (p.eval x))
      =O[F] (fun x : ℝ => x ^ (R + 1)) := by
    have h := (Real.exp_sub_sum_range_isBigO_pow 1).comp_tendsto hd
    have h' : (fun x => Real.exp (logSeries k x - p.eval x) - 1)
        =O[F] (fun x : ℝ => x ^ (R + 1)) := by
      apply IsBigO.trans _ hlog
      simpa [Function.comp_def] using h
    have hbounded : (fun x => Real.exp (p.eval x)) =O[F] (fun _ : ℝ => (1 : ℝ)) :=
      isBigO_const_of_tendsto (Real.continuous_exp.continuousAt.tendsto.comp ht) one_ne_zero
    refine (hbounded.mul h').congr (fun x => ?_) (fun x => one_mul _)
    rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
  have hpoly : (fun x => Real.exp (p.eval x) - (expPoly k R).eval x)
      =O[F] (fun x : ℝ => x ^ (R + 1)) := by
    have h := (Real.exp_sub_sum_range_isBigO_pow (R + 1)).comp_tendsto ht
    simp only [Function.comp_def] at h
    have heval (x : ℝ) :
        (expPoly k R).eval x = ∑ i ∈ range (R + 1), p.eval x ^ i / (i.factorial : ℝ) := by
      simp only [expPoly, expTrunc, eval_finsetSum, eval_mul, eval_C, eval_pow, p,
        div_eq_mul_inv, one_mul]
      exact sum_congr rfl fun i _ => mul_comm _ _
    simpa only [heval] using h.trans (hp.pow (R + 1))
  refine ((hexp.add hpoly).add ((expPoly_sub_truncation k R).mono hle)).congr
    (fun x => ?_) (fun _ => rfl)
  ring

private lemma exp_log_sum_eq {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n) :
    Real.exp (∑' m : ℕ, Real.log ((m + 1 : ℝ) + n) / (k : ℝ) ^ (m + 1)) =
      (n : ℝ) ^ ((1 : ℝ) / (k - 1)) * Real.exp (logSeries k (n : ℝ)⁻¹) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hterm (m : ℕ) : Real.log ((m + 1 : ℝ) + n) / (k : ℝ) ^ (m + 1) =
      Real.log n * ((k : ℝ) ^ (m + 1))⁻¹ +
        Real.log (1 + (m + 1 : ℝ) * (n : ℝ)⁻¹) / (k : ℝ) ^ (m + 1) := by
    have he : (m + 1 : ℝ) + n = n * (1 + (m + 1 : ℝ) * (n : ℝ)⁻¹) := by
      field_simp
      ring
    rw [he, Real.log_mul hn'.ne' (by positivity), add_div, div_eq_mul_inv (Real.log n)]
  have hs : Summable (fun m : ℕ => ((k : ℝ) ^ (m + 1))⁻¹) := by
    simpa only [pow_zero, one_div] using summable_moment hk 0
  simp_rw [hterm]
  rw [(hs.mul_left (Real.log n)).tsum_add (summable_logSeries hk (by positivity)),
    hs.tsum_mul_left, weight_sum hk, Real.exp_add, Real.rpow_def_of_pos hn']
  rfl

private lemma invNat_tendsto : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[Set.Ici 0] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop
    (R := ℝ)), Eventually.of_forall (fun n => mem_Ici.mpr (by positivity))⟩

private lemma exp_log_sum_isBigO {k : ℕ} (hk : 2 ≤ k) (R : ℕ) :
    (fun n : ℕ => Real.exp (∑' m : ℕ, Real.log ((m + 1 : ℝ) + n) / (k : ℝ) ^ (m + 1)) -
      (n : ℝ) ^ ((1 : ℝ) / (k - 1)) * (1 + ∑ r ∈ Icc 1 R, coeff k r / (n : ℝ) ^ r))
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / (k - 1)) / (n : ℝ) ^ (R + 1)) := by
  have h := (exp_logSeries_isBigO hk R).comp_tendsto invNat_tendsto
  have hn := isBigO_refl (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / (k - 1))) atTop
  refine (hn.mul h).congr' ?_ (Eventually.of_forall (fun n => ?_))
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hs : (∑ r ∈ range (R + 1), coeff k r * ((n : ℝ)⁻¹) ^ r) =
        1 + ∑ r ∈ Icc 1 R, coeff k r / (n : ℝ) ^ r := by
      rw [show Finset.Icc 1 R = (range (R + 1)).erase 0 by
        ext r
        simp only [Finset.mem_Icc, mem_erase, Finset.mem_range]
        omega, ← sum_erase_add _ _ (mem_range.mpr (Nat.succ_pos R))]
      simp only [coeff_zero, pow_zero, mul_one, inv_pow, div_eq_mul_inv]
      exact add_comm _ _
    simp only [Function.comp_def, hs, exp_log_sum_eq hk hn, mul_sub]
  · simp only [Function.comp_def, inv_pow, div_eq_mul_inv]

private lemma expTrunc_add_dvd (r : ℕ) {p q : ℝ[X]}
    (hp : (X : ℝ[X]) ∣ p) (hq : (X : ℝ[X]) ∣ q) :
    (X : ℝ[X]) ^ (r + 1) ∣ expTrunc r (p + q) - expTrunc r p * expTrunc r q := by
  have hadd : expTrunc r (p + q) =
      ∑ h ∈ range (r + 1), ∑ i ∈ range (h + 1),
        (C (1 / (i.factorial : ℝ)) * p ^ i) * (C (1 / ((h - i).factorial : ℝ)) * q ^ (h - i)) := by
    simp only [expTrunc]
    apply Finset.sum_congr rfl
    intro h _
    rw [add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hih : i ≤ h := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hch : (h.choose i : ℝ) * (i.factorial : ℝ) * ((h - i).factorial : ℝ) =
        (h.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hih
    have hfac : (1 / (h.factorial : ℝ)) * (h.choose i : ℝ) =
        (1 / (i.factorial : ℝ)) * (1 / ((h - i).factorial : ℝ)) := by
      have hi0 : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hhi0 : ((h - i).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (h - i))
      have hch0 : (h.choose i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hih).ne'
      rw [← hch]
      field_simp [hi0, hhi0, hch0]
    have hC : C (1 / (h.factorial : ℝ)) * (h.choose i : ℝ[X]) =
        C (1 / (i.factorial : ℝ)) * C (1 / ((h - i).factorial : ℝ)) := by
      rw [← map_natCast C, ← map_mul, ← map_mul, hfac]
    calc C (1 / (h.factorial : ℝ)) * (p ^ i * q ^ (h - i) * ↑(h.choose i))
        = (C (1 / (h.factorial : ℝ)) * ↑(h.choose i)) * (p ^ i * q ^ (h - i)) := by ring
      _ = (C (1 / (i.factorial : ℝ)) * C (1 / ((h - i).factorial : ℝ))) *
          (p ^ i * q ^ (h - i)) := by rw [hC]
      _ = (C (1 / (i.factorial : ℝ)) * p ^ i) *
          (C (1 / ((h - i).factorial : ℝ)) * q ^ (h - i)) := by ring
  let term (a b : ℕ) : ℝ[X] :=
    (C (1 / (a.factorial : ℝ)) * p ^ a) * (C (1 / (b.factorial : ℝ)) * q ^ b)
  have hmul : expTrunc r p * expTrunc r q =
      ∑ x ∈ range (r + 1) ×ˢ range (r + 1), term x.1 x.2 := by
    rw [Finset.sum_product]
    simp only [expTrunc, Finset.sum_mul, Finset.mul_sum, term]
    rw [Finset.sum_comm]
  have hsum_le : expTrunc r (p + q) =
      ∑ x ∈ (range (r + 1) ×ˢ range (r + 1)).filter (fun x => x.1 + x.2 ≤ r), term x.1 x.2 := by
    rw [hadd, Finset.sum_sigma']
    refine Finset.sum_nbij (fun s => (s.2, s.1 - s.2)) ?_ ?_ ?_ ?_
    · intro ⟨h, i⟩ hs
      simp only [Finset.mem_sigma, Finset.mem_range] at hs
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · intro ⟨h₁, i₁⟩ hs₁ ⟨h₂, i₂⟩ hs₂ heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hs₁ hs₂
      have h1 : i₁ = i₂ := congrArg Prod.fst heq
      have h2 : h₁ - i₁ = h₂ - i₂ := congrArg Prod.snd heq
      have h12 : h₁ = h₂ := by omega
      subst h12
      exact Sigma.ext rfl (heq_of_eq h1)
    · intro ⟨a, b⟩ hab
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
      refine ⟨⟨a + b, a⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]; omega
      · ext
        · rfl
        · dsimp; omega
    · intro ⟨h, i⟩ _
      rfl
  rw [hsum_le, hmul,
    ← Finset.sum_filter_add_sum_filter_not (range (r + 1) ×ˢ range (r + 1))
      (fun x => x.1 + x.2 ≤ r)]
  rw [sub_add_cancel_left]
  refine dvd_neg.mpr (Finset.dvd_sum fun ⟨a, b⟩ hab => ?_)
  simp only [Finset.mem_filter, not_le] at hab
  have hpa : (X : ℝ[X]) ^ a ∣ p ^ a := pow_dvd_pow_of_dvd hp a
  have hqb : (X : ℝ[X]) ^ b ∣ q ^ b := pow_dvd_pow_of_dvd hq b
  have hpow : (X : ℝ[X]) ^ (r + 1) ∣ (X : ℝ[X]) ^ (a + b) := pow_dvd_pow X (by omega)
  have hmul_dvd : (X : ℝ[X]) ^ (a + b) ∣ p ^ a * q ^ b := by
    rw [pow_add]
    exact mul_dvd_mul hpa hqb
  have hre : term a b =
      (C (1 / (a.factorial : ℝ)) * C (1 / (b.factorial : ℝ))) * (p ^ a * q ^ b) := by
    dsimp only [term]; ring
  rw [hre]
  exact dvd_mul_of_dvd_right (hpow.trans hmul_dvd) _

private lemma expTrunc_sum_dvd {ι : Type*} (r : ℕ) (s : Finset ι)
    (f : ι → ℝ[X]) (hf : ∀ i ∈ s, (X : ℝ[X]) ∣ f i) :
    (X : ℝ[X]) ^ (r + 1) ∣ expTrunc r (∑ i ∈ s, f i) - ∏ i ∈ s, expTrunc r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    have h0 : expTrunc r 0 = 1 := by
      rw [expTrunc, Finset.sum_eq_single 0]
      · simp
      · intro h _ hh
        simp [zero_pow hh]
      · intro h; exact (h (mem_range.mpr (Nat.succ_pos r))).elim
    rw [h0, sub_self]
    exact dvd_zero _
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hfa : (X : ℝ[X]) ∣ f a := hf a (mem_insert_self a s)
    have hfs : (X : ℝ[X]) ∣ ∑ i ∈ s, f i :=
      Finset.dvd_sum fun i hi => hf i (mem_insert_of_mem hi)
    have h1 := expTrunc_add_dvd r hfa hfs
    have h2 := ih (fun i hi => hf i (mem_insert_of_mem hi))
    have hsp : expTrunc r (f a + ∑ i ∈ s, f i) - expTrunc r (f a) * ∏ i ∈ s, expTrunc r (f i) =
        (expTrunc r (f a + ∑ i ∈ s, f i) - expTrunc r (f a) * expTrunc r (∑ i ∈ s, f i)) +
        expTrunc r (f a) * (expTrunc r (∑ i ∈ s, f i) - ∏ i ∈ s, expTrunc r (f i)) := by ring
    rw [hsp]
    exact dvd_add h1 (dvd_mul_of_dvd_right h2 _)

private lemma prod_monomial_eq {ι : Type*} (s : Finset ι) (d : ι → ℕ) (c : ι → ℝ) :
    ∏ i ∈ s, monomial (d i) (c i) = monomial (∑ i ∈ s, d i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [monomial_zero_left]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Polynomial.monomial_mul_monomial,
      Finset.sum_insert ha, Finset.prod_insert ha]

private lemma coeff_eq_bell_sum {k : ℕ} (hk : 2 ≤ k) (r : ℕ) :
    coeff k r =
      ∑ m ∈ (Fintype.piFinset fun _ : Fin r => Finset.range (r + 1)).filter
          (fun m => ∑ j : Fin r, ((j : ℕ) + 1) * m j = r),
        ∏ j : Fin r, (1 / ((m j).factorial : ℝ)) *
          ((-1 : ℝ) ^ (j : ℕ) / ((j : ℕ) + 1) *
            ∑' i : ℕ, (i : ℝ) ^ ((j : ℕ) + 1) / (k : ℝ) ^ i) ^ (m j) := by
  let b : Fin r → ℝ := fun j => (-1 : ℝ) ^ (j : ℕ) / ((j : ℕ) + 1) * moment k ((j : ℕ) + 1)
  have hlp : logPoly k r = ∑ j : Fin r, monomial ((j : ℕ) + 1) (b j) := by
    rw [logPoly, ← Fin.sum_univ_eq_sum_range]
  have hX : ∀ j ∈ (Finset.univ : Finset (Fin r)),
      (X : ℝ[X]) ∣ monomial ((j : ℕ) + 1) (b j) := by
    intro j _
    rw [X_dvd_iff, coeff_monomial_apply, ite_eq_right (Nat.succ_ne_zero _)]
  have hdvd : (X : ℝ[X]) ^ (r + 1) ∣
      expPoly k r - ∏ j : Fin r, expTrunc r (monomial ((j : ℕ) + 1) (b j)) := by
    rw [expPoly, hlp]
    exact expTrunc_sum_dvd r (Finset.univ : Finset (Fin r))
      (fun j => monomial ((j : ℕ) + 1) (b j)) hX
  have hcoeff_eq : coeff k r =
      (∏ j : Fin r, expTrunc r (monomial ((j : ℕ) + 1) (b j))).coeff r := by
    have h0 := X_pow_dvd_iff.mp hdvd r (Nat.lt_succ_self r)
    rw [coeff_sub, sub_eq_zero] at h0
    exact h0
  have hexp_mono : ∀ j : Fin r, expTrunc r (monomial ((j : ℕ) + 1) (b j)) =
      ∑ m ∈ range (r + 1), monomial (((j : ℕ) + 1) * m) (1 / (m.factorial : ℝ) * b j ^ m) := by
    intro j
    simp only [expTrunc]
    apply Finset.sum_congr rfl
    intro m _
    rw [monomial_pow, C_mul_monomial]
  have hprod_sum : (∏ j : Fin r, ∑ m ∈ range (r + 1),
        monomial (((j : ℕ) + 1) * m) (1 / (m.factorial : ℝ) * b j ^ m)) =
      ∑ m ∈ Fintype.piFinset (fun _ : Fin r => Finset.range (r + 1)),
        ∏ j : Fin r, monomial (((j : ℕ) + 1) * m j)
          (1 / ((m j).factorial : ℝ) * b j ^ m j) :=
    (Finset.sum_prod_piFinset (Finset.range (r + 1)) fun (j : Fin r) (m : ℕ) =>
      monomial (((j : ℕ) + 1) * m) (1 / (m.factorial : ℝ) * b j ^ m)).symm
  rw [hcoeff_eq]
  simp_rw [hexp_mono]
  rw [hprod_sum, finsetSum_coeff]
  simp_rw [prod_monomial_eq, coeff_monomial_apply]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with h
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp only [b, moment_eq_tsum_nat hk]
  · rfl

end GobelExpansionComplete

/-- **Sondow–Hadjicostas asymptotic expansion.** Let $k \ge 2$ be a natural number. For $j \ge 1$
put $S_j = \sum_{i \ge 1} i^j / k^i$ and $b_j = (-1)^{j-1} S_j / j$, and for $r \ge 0$ let
$$a_r = \sum_{m_1 + 2 m_2 + \dots + r m_r = r} \ \prod_{j=1}^{r} \frac{b_j^{m_j}}{m_j!},$$
where the sum runs over the tuples $(m_1, \dots, m_r)$ of natural numbers satisfying the
constraint. For $n \in \mathbb{N}$ let $E(n) = \exp\bigl(\sum_{s \ge 1} \log(s + n) / k^s\bigr)$
and, for a natural number $R$, let $P_R(n) = 1 + \sum_{r=1}^{R} a_r / n^r$. Then for every
natural number $R$,
$$E(n) - n^{1/(k-1)} P_R(n) = O\bigl(n^{1/(k-1)} / n^{R+1}\bigr)$$
as $n \to \infty$ through the natural numbers.

In the paper $S_j$ appears as $A_j(k) / (k - 1)^{j+1}$, with $A_j$ the Eulerian polynomial.

Source: Gima, Matsusaka, Miyazaki, and Yara, *On Integrality and Asymptotic
Behavior of the (k, l)-Göbel Sequences*, Journal of Integer Sequences 27 (2024),
Article 24.8.1, Theorem 15, quoting Sondow and Hadjicostas (2007), Theorem 9 and
Lemma 1 (`jis-2024-24.8.1-thm-15`). -/
public theorem somos_tsum_asymptotic_expansion (k : ℕ) (hk : 2 ≤ k) (a : ℕ → ℝ)
    (ha : ∀ r : ℕ, a r =
      ∑ m ∈ (Fintype.piFinset fun _ : Fin r => Finset.range (r + 1)).filter
          (fun m => ∑ j : Fin r, ((j : ℕ) + 1) * m j = r),
        ∏ j : Fin r, (1 / ((m j).factorial : ℝ)) *
          ((-1 : ℝ) ^ (j : ℕ) / ((j : ℕ) + 1) *
            ∑' i : ℕ, (i : ℝ) ^ ((j : ℕ) + 1) / (k : ℝ) ^ i) ^ (m j))
    (R : ℕ) :
    (fun n : ℕ => Real.exp (∑' m : ℕ, Real.log ((m + 1 : ℝ) + n) / (k : ℝ) ^ (m + 1))
        - (n : ℝ) ^ ((1 : ℝ) / (k - 1)) * (1 + ∑ r ∈ Finset.Icc 1 R, a r / (n : ℝ) ^ r))
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / (k - 1)) / (n : ℝ) ^ (R + 1)) := by
  have heq : ∀ r, a r = GobelExpansionComplete.coeff k r := fun r =>
    (ha r).trans (GobelExpansionComplete.coeff_eq_bell_sum hk r).symm
  simpa only [heq] using GobelExpansionComplete.exp_log_sum_isBigO hk R

/-! ### Part 3: Residues modulo $p^r$ (`gobelSequence_residues_singleton_or_injective`) -/

section ResiduesModPrimePow

variable {p : ℕ} [Fact p.Prime]

private lemma ratResidue_eq_zero_of_valGe {r : ℕ} {x : ℚ} (hx : ValGe p r x) :
    ratResidue (p ^ r) x = 0 := by
  rcases hx with rfl | hx
  · simp [ratResidue]
  by_cases hx0 : x = 0
  · subst hx0; simp [ratResidue]
  have hdef : padicValRat p x = (padicValInt p x.num : ℤ) - (padicValNat p x.den : ℤ) := by
    simp only [padicValRat, Nat.padicValNat_def]
  have hndvd_den : ¬ p ∣ x.den :=
    not_dvd_den_of_valGe_zero (valGe_mono (Nat.cast_nonneg r) (Or.inr hx))
  have hvd : padicValNat p x.den = 0 := by
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd hndvd_den
  have hvn : r ≤ multiplicity p x.num.natAbs := by
    rw [padicValInt] at hdef
    omega
  have hdvd : (p ^ r : ℤ) ∣ x.num := by
    have hnat : p ^ r ∣ x.num.natAbs := (pow_dvd_pow p hvn).trans (pow_multiplicity_dvd p _)
    exact Int.natCast_dvd.mpr hnat
  have hnum0 : (x.num : ZMod (p ^ r)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast hdvd
  simp [ratResidue, hnum0]

private lemma ratResidue_natMul_eq_of_valGe {r n : ℕ} {x y : ℚ}
    (hx : ValGe p 0 x) (hy : ValGe p 0 y) (hxy : ValGe p r (n * x - y)) :
    (n : ZMod (p ^ r)) * ratResidue (p ^ r) x = ratResidue (p ^ r) y := by
  have hp : p.Prime := Fact.out
  have hxden : IsUnit (x.den : ZMod (p ^ r)) :=
    (ZMod.isUnit_iff_coprime x.den (p ^ r)).mpr
      ((hp.coprime_iff_not_dvd.mpr (not_dvd_den_of_valGe_zero hx)).symm.pow_right r)
  have hyden : IsUnit (y.den : ZMod (p ^ r)) :=
    (ZMod.isUnit_iff_coprime y.den (p ^ r)).mpr
      ((hp.coprime_iff_not_dvd.mpr (not_dvd_den_of_valGe_zero hy)).symm.pow_right r)
  have hprod : ValGe p r (((n : ℤ) * x.num * (y.den : ℤ) - y.num * (x.den : ℤ) : ℤ) : ℚ) := by
    have heq : (((n : ℤ) * x.num * (y.den : ℤ) - y.num * (x.den : ℤ) : ℤ) : ℚ) =
        (x.den : ℚ) * (y.den : ℚ) * (n * x - y) := by
      have hx_eq : (x.den : ℚ) * x = (x.num : ℚ) := by
        rw [mul_comm]; exact Rat.mul_den_eq_num x
      have hy_eq : (y.den : ℚ) * y = (y.num : ℚ) := by
        rw [mul_comm]; exact Rat.mul_den_eq_num y
      push_cast
      linear_combination -(n : ℚ) * (y.den : ℚ) * hx_eq + (x.den : ℚ) * hy_eq
    rw [heq]
    simpa using valGe_mul (valGe_mul (valGe_natCast x.den) (valGe_natCast y.den)) hxy
  have hzero : (((n : ℤ) * x.num * (y.den : ℤ) - y.num * (x.den : ℤ) : ℤ) : ZMod (p ^ r)) = 0 := by
    have h := ratResidue_eq_zero_of_valGe hprod
    rwa [ratResidue_intCast] at h
  have hz : (n : ZMod (p ^ r)) * (x.num : ZMod (p ^ r)) * (y.den : ZMod (p ^ r)) =
      (y.num : ZMod (p ^ r)) * (x.den : ZMod (p ^ r)) := by
    push_cast at hzero
    exact sub_eq_zero.mp hzero
  have hxinv : (x.den : ZMod (p ^ r)) * (x.den : ZMod (p ^ r))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ hxden
  have hyinv : (y.den : ZMod (p ^ r)) * (y.den : ZMod (p ^ r))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ hyden
  dsimp only [ratResidue]
  calc (n : ZMod (p ^ r)) * ((x.num : ZMod (p ^ r)) * (x.den : ZMod (p ^ r))⁻¹)
      = ((n : ZMod (p ^ r)) * (x.num : ZMod (p ^ r)) * (y.den : ZMod (p ^ r))) *
          ((x.den : ZMod (p ^ r))⁻¹ * (y.den : ZMod (p ^ r))⁻¹) := by
        calc _ = (n : ZMod (p ^ r)) * (x.num : ZMod (p ^ r)) * (x.den : ZMod (p ^ r))⁻¹ *
              ((y.den : ZMod (p ^ r)) * (y.den : ZMod (p ^ r))⁻¹) := by rw [hyinv, mul_one]; ring
          _ = _ := by ring
    _ = ((y.num : ZMod (p ^ r)) * (x.den : ZMod (p ^ r))) *
          ((x.den : ZMod (p ^ r))⁻¹ * (y.den : ZMod (p ^ r))⁻¹) := by rw [hz]
    _ = (y.num : ZMod (p ^ r)) * (y.den : ZMod (p ^ r))⁻¹ := by
        calc _ = (y.num : ZMod (p ^ r)) * ((x.den : ZMod (p ^ r)) * (x.den : ZMod (p ^ r))⁻¹) *
              (y.den : ZMod (p ^ r))⁻¹ := by ring
          _ = _ := by rw [hxinv, mul_one]

private lemma exists_digit_of_valGe {r : ℕ} {x : ℚ} (hr : 1 ≤ r) (hx : ValGe p (r - 1) x) :
    ∃ b : ℕ, b < p ∧ ValGe p r (x - b * (p : ℚ) ^ (r - 1)) := by
  have hp : p.Prime := Fact.out
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let y : ℚ := x / (p : ℚ) ^ (r - 1)
  have hy0 : ValGe p 0 y := by
    have hpow_ne : p ^ (r - 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
    have hdiv := valGe_div_nat hpow_ne hx
    have hvp : padicValNat p (p ^ (r - 1)) = r - 1 := by
      rw [Nat.padicValNat_def, Nat.multiplicity_pow p (r - 1),
        Nat.multiplicity_self hp.one_lt, mul_one]
    have hyeq : y = x / ((p ^ (r - 1) : ℕ) : ℚ) := by simp [y]
    rw [hyeq]
    have hexp : ((r : ℤ) - 1) - (r - 1 : ℕ) = 0 := by omega
    rw [hvp] at hdiv
    simpa [hexp] using hdiv
  let b : ℕ := (ratResidue p y).val
  have hbp : b < p := by
    have : NeZero p := ⟨hp.ne_zero⟩
    exact ZMod.val_lt _
  refine ⟨b, hbp, ?_⟩
  have hndvd_den : ¬ p ∣ y.den := not_dvd_den_of_valGe_zero hy0
  have hyden : IsUnit (y.den : ZMod p) :=
    (ZMod.isUnit_iff_coprime y.den p).mpr (hp.coprime_iff_not_dvd.mpr hndvd_den).symm
  have hb_cast : (b : ZMod p) = ratResidue p y := by
    have : NeZero p := ⟨hp.ne_zero⟩
    exact ZMod.natCast_zmod_val _
  have hzmod : ((y.num - (b : ℤ) * (y.den : ℤ) : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [hb_cast, ratResidue, mul_assoc, ZMod.inv_mul_of_unit _ hyden, mul_one, sub_self]
  have hdvd : (p : ℤ) ^ 1 ∣ (y.num - (b : ℤ) * (y.den : ℤ)) := by
    rw [pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast hzmod
  have hnum_val : ValGe p 1 ((y.num - (b : ℤ) * (y.den : ℤ) : ℤ) : ℚ) :=
    valGe_intCast_of_dvd (r := 1) hdvd
  have hyb_eq : y - (b : ℚ) = ((y.num - (b : ℤ) * (y.den : ℤ) : ℤ) : ℚ) / (y.den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den y]
    have hyn : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
    push_cast
    field_simp [hyn]
  have hyb : ValGe p 1 (y - (b : ℚ)) := by
    rw [hyb_eq]
    have hvd : padicValNat p y.den = 0 := by
      rw [Nat.padicValNat_def]
      exact multiplicity_eq_zero_of_not_dvd hndvd_den
    simpa [hvd] using valGe_div_nat y.den_nz hnum_val
  have hpow_val : ValGe p (r - 1) ((p : ℚ) ^ (r - 1)) := by
    refine Or.inr ?_
    rw [padicValRat.pow (p : ℚ), padicValRat.self hp.one_lt, mul_one]
    omega
  have hmul := valGe_mul hyb hpow_val
  have hsub_eq : (y - (b : ℚ)) * (p : ℚ) ^ (r - 1) = x - (b : ℚ) * (p : ℚ) ^ (r - 1) := by
    dsimp only [y]
    rw [sub_mul, div_mul_cancel₀ _ (pow_ne_zero _ hp_ne)]
  rw [hsub_eq] at hmul
  have hexp : (1 : ℤ) + ((r : ℤ) - 1) = (r : ℤ) := by omega
  rwa [hexp] at hmul

end ResiduesModPrimePow

/-- **Residues of the $(k, l)$-Göbel sequence modulo $p^r$.** Let $p$ be a prime, let
$k, l, r \ge 2$ be natural numbers, and let $g_{k,l}$ be the $(k, l)$-Göbel sequence. Let $I$ be
the set of natural numbers $n$ with $1 \le n < p$ such that $g_{k,l}(n) = 0$ or
$\nu_p(g_{k,l}(n)) \ge r - 1$, where $\nu_p$ is the $p$-adic valuation on $\mathbb{Q}$; that is,
$g_{k,l}(n) \equiv 0 \pmod{p^{r-1}}$ in $\mathbb{Z}_{(p)}$. Let $G$ be the set of residues of the
numbers $g_{k,l}(n)$, $n \in I$, in $\mathbb{Z}/p^r\mathbb{Z}$, the residue of a rational number
being its numerator times the inverse of its denominator. Then $G = \{0\}$ or $G$ has exactly as
many elements as $I$.

Source: Gima, Matsusaka, Miyazaki, and Yara, *On Integrality and Asymptotic
Behavior of the (k, l)-Göbel Sequences*, Journal of Integer Sequences 27 (2024),
Article 24.8.1, Theorem 18 (`jis-2024-24.8.1-thm-18`). -/
public theorem gobelSequence_residues_singleton_or_injective (p : ℕ) (hp : p.Prime)
    (k l r : ℕ) (hk : 2 ≤ k) (hl : 2 ≤ l) (hr : 2 ≤ r) :
    ((Finset.Ico 1 p).filter (fun n => gobelSequence k l n = 0 ∨
          ((r : ℤ) - 1 ≤ padicValRat p (gobelSequence k l n)))).image
        (fun n => ratResidue (p ^ r) (gobelSequence k l n)) = {0} ∨
      (((Finset.Ico 1 p).filter (fun n => gobelSequence k l n = 0 ∨
          ((r : ℤ) - 1 ≤ padicValRat p (gobelSequence k l n)))).image
        (fun n => ratResidue (p ^ r) (gobelSequence k l n))).card =
      ((Finset.Ico 1 p).filter (fun n => gobelSequence k l n = 0 ∨
          ((r : ℤ) - 1 ≤ padicValRat p (gobelSequence k l n)))).card := by
  have : Fact p.Prime := ⟨hp⟩
  set I := (Finset.Ico 1 p).filter (fun n => gobelSequence k l n = 0 ∨
      ((r : ℤ) - 1 ≤ padicValRat p (gobelSequence k l n)))
  set f : ℕ → ZMod (p ^ r) := fun n => ratResidue (p ^ r) (gobelSequence k l n)
  by_cases hI : I.Nonempty
  · set a := I.min' hI
    have ha_mem : a ∈ I := I.min'_mem hI
    have ha_ico : a ∈ Finset.Ico 1 p := (Finset.mem_filter.mp ha_mem).1
    have ha1 : 1 ≤ a := (Finset.mem_Ico.mp ha_ico).1
    have hap : a < p := (Finset.mem_Ico.mp ha_ico).2
    have ha_val : ValGe p ((r : ℤ) - 1) (gobelSequence k l a) :=
      (Finset.mem_filter.mp ha_mem).2
    obtain ⟨b, hbp, hgb⟩ := exists_digit_of_valGe (p := p) (by omega) ha_val
    have hcongr : ∀ n ∈ I,
        (n : ZMod (p ^ r)) * f n = ((a * b * p ^ (r - 1) : ℕ) : ZMod (p ^ r)) := by
      intro n hn
      have hn_ico : n ∈ Finset.Ico 1 p := (Finset.mem_filter.mp hn).1
      have hnp : n < p := (Finset.mem_Ico.mp hn_ico).2
      have han : a ≤ n := I.min'_le n hn
      have hn_val : ValGe p 0 (gobelSequence k l n) :=
        valGe_mono (by omega) (Finset.mem_filter.mp hn).2
      have hprop := gobelSequence_mul_index_congr p hp k l r a b hk hl hr ha1 hap hbp hgb
        n han hnp
      have hy : ValGe p 0 ((a * b * p ^ (r - 1) : ℕ) : ℚ) := valGe_natCast _
      have hprop' : ValGe p r (n * gobelSequence k l n - ((a * b * p ^ (r - 1) : ℕ) : ℚ)) := by
        change n * gobelSequence k l n - ((a * b * p ^ (r - 1) : ℕ) : ℚ) = 0 ∨ _
        simpa [Nat.cast_mul, Nat.cast_pow] using hprop
      have hres := ratResidue_natMul_eq_of_valGe (p := p) hn_val hy hprop'
      have hcast : ratResidue (p ^ r) ((a * b * p ^ (r - 1) : ℕ) : ℚ) =
          ((a * b * p ^ (r - 1) : ℕ) : ZMod (p ^ r)) := by
        simpa using ratResidue_intCast (p ^ r) (a * b * p ^ (r - 1) : ℕ)
      rwa [hcast] at hres
    by_cases hb0 : b = 0
    · left
      have hfn0 : ∀ n ∈ I, f n = 0 := by
        intro n hn
        have hn_ico : n ∈ Finset.Ico 1 p := (Finset.mem_filter.mp hn).1
        have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn_ico).1
        have hnp : n < p := (Finset.mem_Ico.mp hn_ico).2
        have hc := hcongr n hn
        rw [hb0, mul_zero, zero_mul, Nat.cast_zero] at hc
        have hunit : IsUnit (n : ZMod (p ^ r)) :=
          (ZMod.isUnit_iff_coprime n (p ^ r)).mpr
            ((hp.coprime_iff_not_dvd.mpr
              (Nat.not_dvd_of_pos_of_lt (by omega) hnp)).symm.pow_right r)
        exact hunit.mul_right_eq_zero.mp hc
      ext z
      simp only [Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨n, hn, rfl⟩
        exact hfn0 n hn
      · rintro rfl
        exact ⟨a, ha_mem, hfn0 a ha_mem⟩
    · right
      refine Finset.card_image_of_injOn fun n₁ hn₁ n₂ hn₂ hfeq => ?_
      have hn₁_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hn₁).1
      have hn₂_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hn₂).1
      have hc1 := hcongr n₁ hn₁
      have hc2 := hcongr n₂ hn₂
      have hsub : ((n₁ : ZMod (p ^ r)) - (n₂ : ZMod (p ^ r))) * f n₁ = 0 := by
        rw [sub_mul, hc1, hfeq, hc2, sub_self]
      have hmul : ((n₁ : ZMod (p ^ r)) - (n₂ : ZMod (p ^ r))) *
          ((a * b * p ^ (r - 1) : ℕ) : ZMod (p ^ r)) = 0 := by
        rw [← hc1]
        calc ((n₁ : ZMod (p ^ r)) - (n₂ : ZMod (p ^ r))) * ((n₁ : ZMod (p ^ r)) * f n₁)
            = (n₁ : ZMod (p ^ r)) * (((n₁ : ZMod (p ^ r)) - (n₂ : ZMod (p ^ r))) * f n₁) := by
              ring
          _ = 0 := by rw [hsub, mul_zero]
      have hdvd_pr : ((p ^ r : ℕ) : ℤ) ∣
          (((n₁ : ℤ) - n₂) * (a : ℤ) * (b : ℤ) * (p : ℤ) ^ (r - 1)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        simpa [mul_assoc] using hmul
      have hdvd_p : (p : ℤ) ∣ (((n₁ : ℤ) - n₂) * (a : ℤ) * (b : ℤ)) := by
        have hpr_eq : ((p ^ r : ℕ) : ℤ) = (p : ℤ) * (p : ℤ) ^ (r - 1) := by
          push_cast
          conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ r by omega), pow_succ']
        rw [hpr_eq] at hdvd_pr
        exact (mul_dvd_mul_iff_right (pow_ne_zero (r - 1) (Int.natCast_ne_zero.mpr hp.ne_zero))).mp
          hdvd_pr
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hndvd_a : ¬ (p : ℤ) ∣ (a : ℤ) := by
        rw [Int.natCast_dvd_natCast]
        exact Nat.not_dvd_of_pos_of_lt (by omega) hap
      have hndvd_b : ¬ (p : ℤ) ∣ (b : ℤ) := by
        rw [Int.natCast_dvd_natCast]
        exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hb0) hbp
      have hdvd_diff : (p : ℤ) ∣ ((n₁ : ℤ) - n₂) := by
        rcases hp_int.dvd_or_dvd hdvd_p with h1 | hb'
        · rcases hp_int.dvd_or_dvd h1 with hdiff | ha'
          · exact hdiff
          · exact (hndvd_a ha').elim
        · exact (hndvd_b hb').elim
      obtain ⟨q, hq⟩ := hdvd_diff
      have hq0 : q = 0 := by
        by_contra hq0
        rcases lt_or_gt_of_ne hq0 with hneg | hpos
        · nlinarith [hn₁_ico.1, hn₁_ico.2, hn₂_ico.1, hn₂_ico.2]
        · nlinarith [hn₁_ico.1, hn₁_ico.2, hn₂_ico.1, hn₂_ico.2]
      rw [hq0, mul_zero] at hq
      omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hI]
    right
    simp

end

end MetaMathlibExt
