/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.NetworkBehavioralFeedbackSIR
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! Tests for the network behavioral-feedback SIR equations, including the time-zero boundary. -/

open Domains.Biology.Epidemiology.NetworkBehavioralFeedbackSIR
open Filter Matrix Real Set
open scoped Topology

namespace DomainsTest.Biology.Epidemiology.NetworkBehavioralFeedbackSIR

private noncomputable def contact (_ _ : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 0; 2, 1]

private theorem contact_nonneg (x y : Fin 2 → ℝ) (i j : Fin 2) : 0 ≤ contact x y i j := by
  fin_cases i <;> fin_cases j <;> norm_num [contact]

-- Infections from group zero contribute off the diagonal to the force in group one.
example {x y : ℝ → Fin 2 → ℝ} (h : IsSolution contact 1 x y)
    (hx : x 0 = ![1 / 2, 1 / 4]) (hy : y 0 = ![1 / 4, 1 / 2]) (i : Fin 2) :
    HasDerivWithinAt (fun s => x s i) (![0, -1 / 4] i) (Ici 0) 0 ∧
      HasDerivWithinAt (fun s => y s i) (-1 / 4) (Ici 0) 0 := by
  have hs := h.hasDerivWithinAt_susceptible 0 le_rfl i
  have hi := h.hasDerivWithinAt_infected 0 le_rfl i
  fin_cases i <;>
    norm_num [hx, hy, contact, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hs hi ⊢ <;>
    exact ⟨hs, hi⟩

-- The susceptible fraction need not have a two-sided derivative at zero.
example : IsSolution (n := 1) (fun _ _ => 0) 1
    (fun t _ => if 0 ≤ t then 1 / 2 else 1 / 2 + t) (fun _ => 0) where
  hasDerivWithinAt_susceptible t ht _ := by
    have hc : HasDerivWithinAt (fun s : ℝ => if 0 ≤ s then 1 / 2 else 1 / 2 + s)
        (0 : ℝ) (Ici 0) t :=
      (hasDerivWithinAt_const t (Ici 0) ((1 : ℝ) / 2)).congr_of_mem
        (fun _ hs => ite_eq_left (mem_Ici.mp hs)) (mem_Ici.mpr ht)
    simpa only [Matrix.mulVec_zero, Pi.zero_apply, mul_zero, neg_zero] using hc
  hasDerivWithinAt_infected t _ _ := by
    simpa using hasDerivWithinAt_const t (Ici 0) (0 : ℝ)

example : IsSolution contact 1 (fun _ => ![1 / 2, 1 / 4]) (fun _ => 0) :=
  (isSolution_const_iff one_pos _ _).2 rfl

example : ¬ IsSolution contact 1 (fun _ => ![1 / 2, 1 / 4]) (fun _ => ![1 / 4, 0]) := by
  intro h
  have he := (isSolution_const_iff one_pos _ _).1 h
  have h0 := congrFun he 0
  norm_num at h0

private noncomputable def susceptible (_ : ℝ) : Fin 2 → ℝ := ![1 / 2, 0]

private noncomputable def infected (t : ℝ) : Fin 2 → ℝ :=
  ![(1 / 4) * exp (-t), (1 / 2) * exp (-t)]

-- Both infected fractions are positive, but neither group has any new infections in this example.
private theorem decay_solution : IsSolution contact 1 susceptible infected where
  hasDerivWithinAt_susceptible t _ i := by
    fin_cases i
    · simpa [susceptible, contact, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        hasDerivWithinAt_const t (Ici 0) ((1 : ℝ) / 2)
    · simpa [susceptible] using hasDerivWithinAt_const t (Ici 0) (0 : ℝ)
  hasDerivWithinAt_infected t _ i := by
    have he (c : ℝ) :
        HasDerivWithinAt (fun s => c * exp (-s)) (-(c * exp (-t))) (Ici 0) t := by
      convert ((hasDerivAt_neg t).exp.const_mul c).hasDerivWithinAt using 1
      ring
    fin_cases i
    · simpa [susceptible, infected, contact, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        he (1 / 4)
    · simpa [susceptible, infected] using he (1 / 2)

private theorem susceptible_nonneg (t : ℝ) (_ : 0 ≤ t) : 0 ≤ susceptible t := by
  intro i
  fin_cases i <;> norm_num [susceptible]

private theorem infected_nonneg (t : ℝ) (_ : 0 ≤ t) : 0 ≤ infected t := by
  intro i
  fin_cases i <;> simp [infected] <;> positivity

example (t : ℝ) (ht : 0 ≤ t) (i : Fin 2) : susceptible t i + infected t i ≤ 1 := by
  have he : exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  fin_cases i <;> simp [susceptible, infected] <;> linarith

example (i : Fin 2) : AntitoneOn (fun t => susceptible t i) (Ici 0) :=
  decay_solution.antitoneOn_susceptible susceptible_nonneg infected_nonneg
    (fun t _ => contact_nonneg (susceptible t) (infected t)) i

example (i : Fin 2) : AntitoneOn (fun t => susceptible t i + infected t i) (Ici 0) :=
  decay_solution.antitoneOn_susceptible_add_infected zero_le_one infected_nonneg i

example {t : ℝ} (ht : 0 ≤ t) : 0 < susceptible t 0 := by
  have hle := decay_solution.susceptible_mul_exp_le (K := 0) ht 0
    (fun s hs => susceptible_nonneg s hs 0) (fun s _ => by
      simp [contact, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  exact (mul_pos (by norm_num [susceptible]) (exp_pos _)).trans_le hle

example {t : ℝ} (ht : 0 ≤ t) : 0 < infected t 1 := by
  have hle := decay_solution.infected_mul_exp_le susceptible_nonneg infected_nonneg
    (fun s _ => contact_nonneg (susceptible s) (infected s)) 1 ht
  exact (mul_pos (by norm_num [infected]) (exp_pos _)).trans_le hle

example : Tendsto infected atTop (𝓝 0) := by
  obtain ⟨_, _, _, _, h⟩ := decay_solution.tendsto_infectionFree one_pos susceptible_nonneg
    infected_nonneg (fun t _ => contact_nonneg (susceptible t) (infected t))
  exact h

example :
    HasFDerivWithinAt
      (fun y (i : Fin 2) => ![1 / 2, 1 / 4] i * (contact ![1 / 2, 1 / 4] y *ᵥ y) i - y i)
      (!![-1, 0; 1 / 2, -3 / 4] : Matrix (Fin 2) (Fin 2) ℝ).mulVecLin.toContinuousLinearMap
      (Icc 0 1) 0 := by
  have hA (i j : Fin 2) : DifferentiableWithinAt ℝ (fun y => contact ![1 / 2, 1 / 4] y i j)
      (Icc 0 1) 0 := differentiableWithinAt_const _
  have h := hasFDerivWithinAt_infected_zero (γ := 1) ![1 / 2, 1 / 4] hA
  have hB : diagonal ![1 / 2, 1 / 4] * contact ![1 / 2, 1 / 4] 0 -
      (1 : Matrix (Fin 2) (Fin 2) ℝ) = !![-1, 0; 1 / 2, -3 / 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [contact, Matrix.diagonal_mul, Matrix.one_apply]
  rw [one_smul, hB] at h
  simpa only [one_mul] using h

end DomainsTest.Biology.Epidemiology.NetworkBehavioralFeedbackSIR
