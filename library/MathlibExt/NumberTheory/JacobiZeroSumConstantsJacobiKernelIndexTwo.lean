/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import MathlibExt.NumberTheory.JacobiAgreementChineseRemainder
public import MathlibExt.NumberTheory.JacobiAgreementUnitsLift
public import MathlibExt.NumberTheory.JacobiKernelLift
public import MathlibExt.NumberTheory.UnitWeightedZeroSumPrimePower
public import MathlibExt.NumberTheory.WeightedZeroSumCoprimeLift
public import MathlibExt.NumberTheory.QuadraticResidueWeightedZeroSumConstants
public import MathlibExt.NumberTheory.UnitSquareThreeSumset
public import MathlibExt.NumberTheory.JacobiAgreementCoprimeLift
public import MathlibExt.NumberTheory.JacobiZeroSumConstantsJacobiEqLegendreDavenportConstant
public import MathlibExt.NumberTheory.JacobiZeroSumConstantsJacobiWeightedZeroSumOfFewUnits
public import MathlibExt.NumberTheory.JacobiZeroSumConstantsJacobiConsecutiveConstant
public import MathlibExt.NumberTheory.JacobiZeroSumConstantsJacobiWeightedZeroSumOfThreeCoprime
public import MathlibExt.NumberTheory.JacobiZeroSumConstantsJacobiEqLegendreConsecutiveConstantTwoPrimes
public import MathlibExt.NumberTheory.JacobiZeroSumConstantsJacobiEqLegendreWeightedZeroSum
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# The index of the Jacobi symbol kernel

* `MetaMathlibExt.jacobi_kernel_index_two` gives the index for odd nonsquare moduli
  and the value of the Jacobi symbol on units for odd square moduli.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

private lemma jacobi_congr {a b n : ℕ} (h : a ≡ b [MOD n]) :
    jacobiSym a n = jacobiSym b n :=
  jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr h)

private lemma unit_val_gcd {n : ℕ} (u : (ZMod n)ˣ) :
    ((u : ZMod n).val : ℤ).gcd n = 1 := by
  simpa only [Int.gcd_natCast_natCast] using ZMod.val_coe_unit_coprime u

private noncomputable def jacobiUnits (n : ℕ) : (ZMod n)ˣ →* ℤˣ where
  toFun u :=
    let j := jacobiSym (u : ZMod n).val n
    have hj : j * j = 1 := by simpa only [pow_two] using jacobiSym.sq_one (unit_val_gcd u)
    ⟨j, j, hj, hj⟩
  map_one' := by
    apply Units.ext
    change jacobiSym (1 : ZMod n).val n = 1
    rw [ZMod.val_one_eq_one_mod, Int.natCast_mod, Nat.cast_one,
      ← jacobiSym.mod_left, jacobiSym.one_left]
  map_mul' u v := by
    apply Units.ext
    change jacobiSym ((u : ZMod n) * (v : ZMod n)).val n =
      jacobiSym (u : ZMod n).val n * jacobiSym (v : ZMod n).val n
    rw [ZMod.val_mul, Int.natCast_mod, Int.natCast_mul, ← jacobiSym.mod_left, jacobiSym.mul_left]

private lemma jacobi_neg_one_witness {n : ℕ} (hn : Odd n) (hs : ¬ IsSquare n) :
    ∃ a : ℕ, jacobiSym a n = -1 := by
  rw [Nat.isSquare_iff_even_factorization] at hs
  push Not at hs
  obtain ⟨p, hp, he⟩ := hs
  have heOdd : Odd (n.factorization p) := he
  have hp2 := hn.ne_two_of_dvd_nat (Nat.dvd_of_factorization_pos heOdd.pos.ne')
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨b, hb⟩ := FiniteField.exists_nonsquare ((ZMod.ringChar_zmod_n p).trans_ne hp2)
  have hb' : jacobiSym b.val p = -1 := by
    apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hb
  let a := Nat.chineseRemainder (Nat.coprime_ordCompl hp hn.pos.ne') b.val 1
  have hm := jacobiSym.mul_right' (a : ℕ) (Nat.ordProj_pos n p).ne'
    (Nat.ordCompl_pos p hn.pos.ne').ne'
  rw [Nat.ordProj_mul_ordCompl_eq_self, jacobiSym.pow_right] at hm
  refine ⟨a, ?_⟩
  rw [hm, jacobi_congr a.property.1, jacobi_congr a.property.2, hb', heOdd.neg_one_pow,
    Nat.cast_one, jacobiSym.one_left, mul_one]

private lemma jacobiUnits_surjective {n : ℕ} (hn : Odd n) (hs : ¬ IsSquare n) :
    Function.Surjective (jacobiUnits n) := by
  intro z
  rcases Int.units_eq_one_or z with rfl | rfl
  · exact ⟨1, map_one _⟩
  · let : NeZero n := ⟨hn.pos.ne'⟩
    obtain ⟨a, ha⟩ := jacobi_neg_one_witness hn hs
    have hcop : a.Coprime n := by
      by_contra h
      have hzero : jacobiSym a n = 0 := jacobiSym.eq_zero_iff_not_coprime.mpr (by
        simpa only [Int.gcd_natCast_natCast] using h)
      exact (by decide : (-1 : ℤ) ≠ 0) (ha.symm.trans hzero)
    refine ⟨ZMod.unitOfCoprime a hcop, Units.ext ?_⟩
    change jacobiSym ((ZMod.unitOfCoprime a hcop : (ZMod n)ˣ) : ZMod n).val n = -1
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Int.natCast_mod, ← jacobiSym.mod_left, ha]

end Helpers

/-- **The index of the Jacobi symbol kernel.** Let $n$ be an odd natural number, let $U(n)$
be the group of units of $\mathbb{Z}_n = \mathbb{Z}/n\mathbb{Z}$, and let
$S(n) = \{u \in U(n) : (u/n) = 1\}$, where $(u/n)$ is the Jacobi symbol $(a/n)$ of the
representative $0 \le a < n$ of $u$. If $n$ is not a perfect square, then $S(n)$ is a subgroup of
$U(n)$ of index $2$. If $n$ is a perfect square, then $S(n) = U(n)$.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *Zero-Sum Constants Related to
the Jacobi Symbol*, Journal of Integer Sequences 27 (2024), Article 24.1.7,
Proposition 11 (`jis-2024-24.1.7-prop-11`). -/
public theorem jacobi_kernel_index_two (n : ℕ) (hn : Odd n) :
    (¬ IsSquare n → ∃ H : Subgroup (ZMod n)ˣ,
      (∀ u : (ZMod n)ˣ, u ∈ H ↔ jacobiSym (((u : ZMod n).val : ℕ) : ℤ) n = 1) ∧
        H.index = 2) ∧
    (IsSquare n → ∀ u : (ZMod n)ˣ, jacobiSym (((u : ZMod n).val : ℕ) : ℤ) n = 1)
    := by
  constructor
  · intro hs
    let χ := jacobiUnits n
    refine ⟨χ.ker, fun u ↦ ?_, ?_⟩
    · exact Units.ext_iff
    · rw [Subgroup.index_ker, χ.range_eq_top_of_surjective (jacobiUnits_surjective hn hs),
        Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_units_int]
  · intro hs u
    obtain ⟨m, rfl⟩ := (isSquare_iff_exists_sq n).mp hs
    rw [jacobiSym.pow_right]
    apply jacobiSym.sq_one
    rw [Int.gcd_natCast_natCast]
    exact (ZMod.val_coe_unit_coprime u).of_dvd_right (dvd_pow_self m (by decide))

end

end MetaMathlibExt
