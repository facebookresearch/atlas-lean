/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Economics.Finance.OverTheCounterSearch
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum

/-!
# Tests for the investor-type masses in an over-the-counter market

All four intensities positive, with `s = 1/4`, `λ = 3/4`, `ρ = 1/2` and `λ_u = λ_d = 1`: the masses
`(μ_ho, μ_hn, μ_lo, μ_ln) = (1/6, 1/3, 1/12, 5/12)` are a steady state, and the masses
`(1/4, 1/4, 0, 1/2)`, which satisfy both mass constraints, are not. Without trade (`λ = ρ = 0`) and
with `s = 1/2` and `λ_u = λ_d = 1`, the type masses `1/4 ∓ e^{-2t}/8` are a solution that is not
constant.
-/

namespace DomainsTest.Economics.Finance.OverTheCounterSearch

open Domains.Economics.Finance.OverTheCounterSearch InvestorType
open Set
open scoped NNReal

private noncomputable def p₁ : Parameters where
  supply := ⟨1 / 4, by norm_num, by norm_num⟩
  contactRate := 3 / 4
  marketmakerRate := 1 / 2
  upRate := 1
  downRate := 1

private noncomputable def m₁ : InvestorType → ℝ
  | ho => 1 / 6
  | hn => 1 / 3
  | lo => 1 / 12
  | ln => 5 / 12

-- A steady state with every intensity positive.
example : IsSteadyState p₁ m₁ := by
  intro t _
  refine ⟨fun x => ?_, by norm_num [m₁], by norm_num [m₁, p₁], ?_⟩
  · cases x <;> norm_num [m₁]
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      convert hasDerivWithinAt_const t (Ici (0 : ℝ)) _ using 1 <;>
      norm_num [m₁, p₁, min_def]

private noncomputable def m₃ : InvestorType → ℝ
  | ho => 1 / 4
  | hn => 1 / 4
  | lo => 0
  | ln => 1 / 2

-- Both mass constraints hold, but high-type owners switch down, so the low-type owner mass grows.
example : ¬ IsSteadyState p₁ m₃ := by
  intro h
  have h4 := (h 1 zero_le_one).2.2.2
  dsimp only at h4
  have h1 := (h4.1.hasDerivAt (Ici_mem_nhds zero_lt_one)).unique (hasDerivAt_const (1 : ℝ) _)
  norm_num [m₃, p₁, min_def] at h1

private noncomputable def p₂ : Parameters where
  supply := ⟨1 / 2, by norm_num, by norm_num⟩
  contactRate := 0
  marketmakerRate := 0
  upRate := 1
  downRate := 1

private noncomputable def μ₂ : InvestorType → ℝ → ℝ
  | ho, t => 1 / 4 - Real.exp (-2 * t) / 8
  | hn, t => 1 / 4 + Real.exp (-2 * t) / 8
  | lo, t => 1 / 4 + Real.exp (-2 * t) / 8
  | ln, t => 1 / 4 - Real.exp (-2 * t) / 8

-- Without trade, a solution that is not constant.
example : IsInvestorTypeMasses p₂ μ₂ := by
  intro t ht
  have hE : HasDerivAt (fun s : ℝ => Real.exp (-2 * s)) (Real.exp (-2 * t) * (-2)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-2)).exp
  have hpos := Real.exp_pos (-2 * t)
  have hle : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  refine ⟨fun x => ?_, by simp [μ₂]; ring, by simp [μ₂, p₂]; ring, ?_⟩
  · cases x <;> simp only [μ₂, mem_Icc] <;> constructor <;> linarith
  · dsimp only
    have hp : HasDerivWithinAt (fun s : ℝ => 1 / 4 + Real.exp (-2 * s) / 8)
        (Real.exp (-2 * t) * (-2) / 8) (Ici 0) t :=
      ((hE.div_const 8).const_add (1 / 4)).hasDerivWithinAt
    have hm : HasDerivWithinAt (fun s : ℝ => 1 / 4 - Real.exp (-2 * s) / 8)
        (-(Real.exp (-2 * t) * (-2) / 8)) (Ici 0) t :=
      ((hE.div_const 8).const_sub (1 / 4)).hasDerivWithinAt
    refine ⟨hp.congr_deriv ?_, hp.congr_deriv ?_, hm.congr_deriv ?_, hm.congr_deriv ?_⟩ <;>
      simp [μ₂, p₂] <;> ring

end DomainsTest.Economics.Finance.OverTheCounterSearch
