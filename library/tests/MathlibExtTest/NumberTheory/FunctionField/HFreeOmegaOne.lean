/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import MathlibExt.NumberTheory.FunctionField.HFreeOmegaOne

/-! # Tests of simple prime factors on power-free polynomials -/

open MetaMathlibExt Polynomial Filter UniqueFactorizationMonoid

-- In degree one every monic polynomial is prime, so the second moment is one.
open scoped Classical in
example (F : Type*) [Field F] [Fintype F] (h : ℕ) (hh : 2 ≤ h) : hFreeMoment F h 1 2 1 = 1 := by
  have key (f : F[X]) (hf : f ∈ fixedDegreeMonic F 1) : f ∈ hFree F h ∧ omegaMult F 1 f = 1 := by
    obtain ⟨hm, hd⟩ := mem_fixedDegreeMonic.mp hf
    have hi : Irreducible f :=
      irreducible_of_degree_eq_one ((degree_eq_iff_natDegree_eq_of_pos one_pos).mpr hd)
    have hn : normalizedFactors f = {f} := by
      rw [normalizedFactors_irreducible hi, hm.normalize_eq_self]
    refine ⟨⟨hm, fun P hP hdvd => ?_⟩, by simp [omegaMult, hm.ne_zero, hn, Finset.filter_singleton]⟩
    have := natDegree_le_of_dvd hdvd hm.ne_zero
    rw [natDegree_pow, hd] at this
    nlinarith [hP.2.natDegree_pos]
  have hX : (X : F[X]) ∈ fixedDegreeMonic F 1 := mem_fixedDegreeMonic.mpr ⟨monic_X, natDegree_X⟩
  have hne : ((fixedDegreeMonic F 1).filter (· ∈ hFree F h)).card ≠ 0 :=
    (Finset.card_pos.mpr ⟨X, Finset.mem_filter.mpr ⟨hX, (key X hX).1⟩⟩).ne'
  rw [hFreeMoment_eq, Finset.sum_congr rfl fun f hf => by
    rw [(key f (Finset.mem_filter.mp hf).1).2]]
  simp [hne]

-- The mean grows without bound.
example (F : Type*) [Field F] [Fintype F] [DecidableEq F] (h : ℕ) (hh : 2 ≤ h) :
    Tendsto (fun n : ℕ => hFreeMoment F h 1 1 n) atTop atTop := by
  have h0 := (omegaOne_hFree_mean_asymptotic F h hh).trans_tendsto
    tendsto_one_div_atTop_nhds_zero_nat
  have h1 := tendsto_atTop_add_const_right atTop
    (functionFieldMertensConstant F - hFreeOmegaOneSum F h)
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  simpa using h0.add_atTop h1

-- The smallest field and cut-off, with a decaying error.
example : (fun n : ℕ => hFreeMoment (ZMod 2) 2 1 2 n -
    (Real.log n ^ 2 +
      (2 * (functionFieldMertensConstant (ZMod 2) - hFreeOmegaOneSum (ZMod 2) 2) + 1) * Real.log n +
      (functionFieldMertensConstant (ZMod 2) ^ 2 + functionFieldMertensConstant (ZMod 2) -
        Real.pi ^ 2 / 6 - hFreeOmegaOneSqSum (ZMod 2) 2 + hFreeOmegaOneSum (ZMod 2) 2 ^ 2 -
        (2 * functionFieldMertensConstant (ZMod 2) + 1) * hFreeOmegaOneSum (ZMod 2) 2)))
    =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-1 / 2 : ℝ)) := by
  have he := omegaOne_hFree_secondMoment_asymptotic (ZMod 2) 2 le_rfl (1 / 2) (by norm_num)
  norm_num at he ⊢
  exact he

-- The variance grows without bound.
example (F : Type*) [Field F] [Fintype F] [DecidableEq F] (h : ℕ) (hh : 2 ≤ h) :
    Tendsto (fun n : ℕ => hFreeMoment F h 1 2 n - hFreeMoment F h 1 1 n ^ 2) atTop atTop := by
  have hr : Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 / 2 : ℝ) - 1)) atTop (nhds 0) := by
    have e := (tendsto_rpow_neg_atTop (y := 1 / 2) (by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    norm_num at e ⊢
    exact e
  have h0 := (omegaOne_hFree_variance_asymptotic F h hh (1 / 2) (by norm_num)).trans_tendsto hr
  have h1 := tendsto_atTop_add_const_right atTop
    (functionFieldMertensConstant F - Real.pi ^ 2 / 6 - hFreeOmegaOneSqSum F h -
      hFreeOmegaOneSum F h) (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  simpa using h0.add_atTop h1
