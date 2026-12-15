/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.MarkedPoisson
import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Regression tests for the finite-dimensional laws of Poisson-clocked random maps. -/

open MeasureTheory ProbabilityTheory ProbabilityTheory.IteratedRandomMap
open scoped NNReal

section

variable {Ω S D : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  [MeasurableSpace S] [DiscreteMeasurableSpace S] [Fintype S] [DecidableEq S]
  [MeasurableSpace D] {μ : Measure D} [IsProbabilityMeasure μ]
  {f : S → D → S} (hf : Measurable (fun p : S × D ↦ f p.1 p.2))
  {W : ℕ → Ω → D} (hW : ∀ k, HasLaw (W k) μ ν) (hWi : iIndepFun W ν)
  {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hN : IsPoissonProcess N r ν)
  (hind : IndepFun (fun ω t ↦ N t ω) (fun ω k ↦ W k ω) ν)

private theorem repeatGrid_mono (s : ℝ≥0) : Monotone (![0, s, s] : Fin 3 → ℝ≥0) := by
  apply Fin.monotone_iff_le_succ.2
  intro k
  fin_cases k
  · exact zero_le
  · exact le_rfl

-- Two observations at the same time cannot report distinct states, even away from time zero.
example (s : ℝ≥0) (x y z : S) (hyz : y ≠ z) :
    ν.real {ω | run f x (fun l ↦ W l ω) (N s ω) = y ∧
      run f x (fun l ↦ W l ω) (N s ω) = z} = 0 := by
  have h := measureReal_run_poisson_fdd μ hf hW hWi hN hind ![0, s, s] rfl
    (repeatGrid_mono s) ![x, y, z]
  change ν.real {ω | ∀ k : Fin 2, _} = _ at h
  rw [Fin.prod_univ_two] at h
  change ν.real {ω | ∀ k : Fin 2, _} =
    ctmcTransition ((r : ℝ) • (markTransition μ f - 1)) (↑(s - 0) : ℝ) x y *
      ctmcTransition ((r : ℝ) • (markTransition μ f - 1)) (↑(s - s) : ℝ) y z at h
  simpa only [Fin.forall_fin_two, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one,
    tsub_self, NNReal.coe_zero, ctmcTransition_zero, Matrix.one_apply_ne hyz, mul_zero] using h

-- The independently constructed Path process agrees on a nonempty cylinder with a repeated time.
example (s : ℝ≥0) (x y : S) :
    let Q := (r : ℝ) • (markTransition μ f - 1)
    let hQ := isRateMatrix_smul_markTransition_sub_one μ hf r
    ν.real {ω | run f x (fun l ↦ W l ω) (N s ω) = y} =
      (ctmcInputMeasure hQ).real {ω | ctmcPath Q x ω s = y ∧ ctmcPath Q x ω s = y} := by
  dsimp only
  have h := measureReal_run_poisson_fdd μ hf hW hWi hN hind ![0, s, s] rfl
    (repeatGrid_mono s) ![x, y, y]
  rw [Fin.prod_univ_two] at h
  change ν.real {ω | ∀ k : Fin 2, _} =
    ctmcTransition ((r : ℝ) • (markTransition μ f - 1)) (↑(s - 0) : ℝ) x y *
      ctmcTransition ((r : ℝ) • (markTransition μ f - 1)) (↑(s - s) : ℝ) y y at h
  have h₁ : ν.real {ω | run f x (fun l ↦ W l ω) (N s ω) = y} =
      ctmcTransition ((r : ℝ) • (markTransition μ f - 1)) s x y := by
    simpa only [Fin.forall_fin_two, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one,
      and_self, tsub_zero, tsub_self, NNReal.coe_zero, ctmcTransition_zero, Matrix.one_apply_eq,
      mul_one] using h
  rw [h₁]
  simp only [and_self]
  exact ((isRateMatrix_smul_markTransition_sub_one μ hf r).ctmcInputMeasure_real_ctmcPath_eq
    x y s).symm

-- A deterministic reset leaves `false` at the first clock event and never returns. Compute the
-- survival probability directly from the zero-count atom, without the matrix-series proof.
example (s : ℝ≥0) :
    ctmcTransition ((r : ℝ) • (markTransition μ (fun (_ : Bool) (_ : D) ↦ true) - 1))
      s false false = Real.exp (-((r : ℝ) * (s : ℝ))) := by
  let reset (_ : Bool) (_ : D) := true
  have hgrid : Monotone (![0, s] : Fin 2 → ℝ≥0) := by
    apply Fin.monotone_iff_le_succ.2
    intro k
    fin_cases k
    exact zero_le
  have hstep : Measurable (fun p : Bool × D ↦ reset p.1 p.2) := measurable_const
  have h := measureReal_run_poisson_fdd μ hstep hW hWi hN hind ![0, s] rfl hgrid ![false, false]
  rw [Fin.prod_univ_one] at h
  have hsurvival (w : ℕ → D) (n : ℕ) : run reset false w n = false ↔ n = 0 := by
    cases n <;> simp [reset]
  have hReal : ν.real {ω | N s ω = 0} =
      ctmcTransition ((r : ℝ) • (markTransition μ reset - 1)) s false false := by
    simpa only [Fin.forall_fin_one, Matrix.cons_val_succ, Matrix.cons_val_zero, Fin.castSucc_zero,
      tsub_zero, hsurvival] using h
  have hl : HasLaw (fun ω ↦ N s ω - N 0 ω) (poissonMeasure (r * s)) ν := by
    simpa only [tsub_zero] using hN.hasLaw_sub (show 0 ≤ s from zero_le)
  have hl' : HasLaw (N s) (poissonMeasure (r * s)) ν := hl.congr (by
    filter_upwards [hN.ae_zero] with ω hω
    simp only [hω, Nat.sub_zero])
  have hmass : ν.real {ω | N s ω = 0} = (poissonMeasure (r * s)).real {0} :=
    congrArg ENNReal.toReal (hl'.measure_eq (p := fun n ↦ n = 0) (measurableSet_singleton 0))
  change ctmcTransition ((r : ℝ) • (markTransition μ reset - 1)) s false false = _
  rw [← hReal, hmass, poissonMeasure_real_singleton]
  simp

end
