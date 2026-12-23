/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumOneIsBigO
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for the asymptotic count of B-free polynomials

These tests specialize the count to squarefree and cubefree polynomials over finite fields,
and to a nonconstant exponent function. The squarefree estimate also gives a relative error
that tends to zero.

Source: Habib Jaber and Matilde Lalín, *Dirichlet Convolutions and Divisor Problems over B-Free
Polynomials over Function Fields*, INTEGERS 26 (2026), Article A80, Theorem 1, first formula.
-/

open Polynomial Filter Asymptotics MetaMathlibExt

namespace MathlibExtTest.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumOneIsBigO

private instance : Fact (Nat.Prime 2) := ⟨by decide⟩

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem kappaMin_const {F : Type*} [Field F] (k : ℕ) :
    kappaMin (fun _ : F[X] => k) = k := by
  let : Nonempty {P : F[X] // P.Monic ∧ Irreducible P} :=
    ⟨⟨X, monic_X, irreducible_X⟩⟩
  exact ciInf_const

private theorem squarefree_bound :
    (fun N : ℕ => (bFreeDivisorSum (fun _ : (ZMod 2)[X] => 2) 1 N : ℝ) -
        (2 : ℝ) ^ N / (1 - 1 / 2) *
          ∏' P : {P : (ZMod 2)[X] // P.Monic ∧ Irreducible P},
            (1 - 1 / fqNorm P.val ^ 2))
      =O[atTop] fun N : ℕ => (2 : ℝ) ^ ((3 / 4 : ℝ) * N) := by
  have h := bFreeDivisorSum_one_isBigO (fun _ : (ZMod 2)[X] => 2)
    (fun _ _ _ => le_rfl) (ε := (1 / 4 : ℝ)) (by norm_num)
  simpa only [ZMod.card, kappaMin_const, Nat.cast_ofNat,
    show (1 / (2 : ℝ) + 1 / 4) = 3 / 4 by norm_num] using h

private theorem cubefree_bound :
    (fun N : ℕ => (bFreeDivisorSum (fun _ : (ZMod 5)[X] => 3) 1 N : ℝ) -
        (5 : ℝ) ^ N / (1 - 1 / 5) *
          ∏' P : {P : (ZMod 5)[X] // P.Monic ∧ Irreducible P},
            (1 - 1 / fqNorm P.val ^ 3))
      =O[atTop] fun N : ℕ => (5 : ℝ) ^ ((1 / 2 : ℝ) * N) := by
  have h := bFreeDivisorSum_one_isBigO (fun _ : (ZMod 5)[X] => 3)
    (fun _ _ _ => by norm_num) (ε := (1 / 6 : ℝ)) (by norm_num)
  simpa only [ZMod.card, kappaMin_const, Nat.cast_ofNat,
    show (1 / (3 : ℝ) + 1 / 6) = 1 / 2 by norm_num] using h

private noncomputable def mixedExponent (P : (ZMod 3)[X]) : ℕ :=
  open scoped Classical in
  if P = X then 2 else 3

private theorem mixedExponent_ge_two (P : (ZMod 3)[X]) : 2 ≤ mixedExponent P := by
  classical
  unfold mixedExponent
  split <;> omega

private theorem mixedExponent_min : kappaMin mixedExponent = 2 := by
  classical
  apply le_antisymm
  · simpa [mixedExponent] using
      kappaMin_le mixedExponent (monic_X (R := ZMod 3)) irreducible_X
  · let : Nonempty {P : (ZMod 3)[X] // P.Monic ∧ Irreducible P} :=
      ⟨⟨X, monic_X, irreducible_X⟩⟩
    exact le_ciInf fun P => mixedExponent_ge_two P

private theorem mixed_bound :
    (fun N : ℕ => (bFreeDivisorSum mixedExponent 1 N : ℝ) -
        (3 : ℝ) ^ N / (1 - 1 / 3) *
          ∏' P : {P : (ZMod 3)[X] // P.Monic ∧ Irreducible P},
            (1 - 1 / fqNorm P.val ^ mixedExponent P))
      =O[atTop] fun N : ℕ => (3 : ℝ) ^ ((2 / 3 : ℝ) * N) := by
  have h := bFreeDivisorSum_one_isBigO mixedExponent
    (fun P _ _ => mixedExponent_ge_two P) (ε := (1 / 6 : ℝ)) (by norm_num)
  simpa only [ZMod.card, mixedExponent_min, Nat.cast_ofNat,
    show (1 / (2 : ℝ) + 1 / 6) = 2 / 3 by norm_num] using h

private theorem squarefree_relative_error :
    (fun N : ℕ => (bFreeDivisorSum (fun _ : (ZMod 2)[X] => 2) 1 N : ℝ) -
        (2 : ℝ) ^ N / (1 - 1 / 2) *
          ∏' P : {P : (ZMod 2)[X] // P.Monic ∧ Irreducible P},
            (1 - 1 / fqNorm P.val ^ 2))
      =o[atTop] fun N : ℕ => (2 : ℝ) ^ N := by
  apply squarefree_bound.trans_isLittleO
  simp_rw [← Real.rpow_natCast (2 : ℝ), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply Real.isLittleO_exp_comp_exp_comp.mpr
  have hlog : 0 < Real.log 2 / 4 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  convert (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hlog using 1
  funext N
  ring

-- Specialise at the largest allowed width, with c = 3/4 and ε = 1/16.
private theorem squarefree_short_interval :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ A : (ZMod 2)[X], A.Monic → A.natDegree = N →
      |(∑ᶠ f ∈ {f : (ZMod 2)[X] | (f - A).degree ≤ ↑(N - 2) ∧ IsBFree (fun _ => 2) f},
          (monicDivisorCount 1 f : ℝ)) - (2 : ℝ) ^ (N - 2 + 1) *
            ∏' P : {P : (ZMod 2)[X] // P.Monic ∧ Irreducible P}, (1 - 1 / fqNorm P.val ^ 2)| ≤
        C * (2 : ℝ) ^ (1 + (9 / 16 : ℝ) * N) := by
  obtain ⟨C, h⟩ := bFreeDivisorSum_shortInterval_one (fun _ : (ZMod 2)[X] => 2)
    (fun _ _ _ => le_rfl) (hsymm := fun _ _ _ _ => rfl) (c := 3 / 4)
    (hc := by norm_num [kappaMin_const]) (ε := 1 / 16) (by norm_num)
  refine ⟨C, ?_⟩
  filter_upwards [h, eventually_ge_atTop 8] with N hN h8
  intro A hm hd
  have h2 : 2 ≤ N := by omega
  have hw : (3 / 4 : ℝ) * N ≤ ↑(N - 2) := by
    rw [Nat.cast_sub h2]
    have : (8 : ℝ) ≤ N := by exact_mod_cast h8
    norm_num
    linarith
  have hbound := hN A hm hd (N - 2) hw (by omega)
  simpa only [ZMod.card, kappaMin_const, Nat.cast_sub h2, Nat.cast_ofNat,
    show ((N : ℝ) - (N - 2)) / 2 = 1 by ring,
    show (1 / (2 : ℝ) + 1 / 16) = 9 / 16 by norm_num] using hbound

-- Above degree N the first term vanishes, so the bound controls the main term alone.
example (N : ℕ) : (2 : ℝ) ^ N / (1 - 1 / 2) * (2 : ℝ) ^ (-((N + 1 : ℕ) : ℝ)) ≤
    2 / (2 - 1) * (2 : ℝ) ^ ((1 / 2 : ℝ) * N) * (2 : ℝ) ^ (-(1 / 2 : ℝ) * ((N + 1 : ℕ) : ℝ)) := by
  have h := sieveTerm_error_le (q := 2) (s := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num) N (N + 1)
  rw [ite_eq_right (show ¬ N + 1 ≤ N by omega), zero_sub, abs_neg,
    abs_of_nonneg (by positivity)] at h
  exact h

-- For squarefree polynomials the sieve exponent lies strictly between 1/2 and 1.
example : ∃ s : ℝ, 1 / 2 < s ∧ s < 1 := by
  obtain ⟨s, _, hs1, hsk, _⟩ := exists_sieve_exponent (fun _ : (ZMod 2)[X] => 2)
    (fun _ _ _ => le_rfl) (ε := 1) one_pos
  rw [kappaMin_const] at hsk
  push_cast at hsk
  exact ⟨s, by linarith, hs1⟩

-- A monic polynomial has exactly one factorization into one monic factor.
example : monicDivisorCount 1 (X : (ZMod 2)[X]) = 1 :=
  monicDivisorCount_one_left monic_X

end MathlibExtTest.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumOneIsBigO
