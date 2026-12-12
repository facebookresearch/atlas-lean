/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.HomogeneousTreeSIR
import Mathlib.Tactic.NormNum

/-! # Regressions for the SIR epidemic on a graph and its time to infection -/

set_option autoImplicit false

namespace Domains.Biology.Epidemiology.HomogeneousTreeSIR.Tests

open MeasureTheory
open scoped ENNReal

/-! ### Infection times on two neighbors

Vertex `0` is infected at the start; vertex `1` is not, would be infected from outside at time
`5`, and receives a germ from `0` at infection age `1`, while `0` stays infected until age `2`.
So `1` is infected by time `1`. -/

private def g : SimpleGraph (Fin 2) := ⊤

private def data : SIRData (Fin 2) Unit where
  infectedAtStart v _ := v = 0
  selfInfectionTime _ _ := 5
  recoveryTime _ _ := 2
  germDelay _ _ _ := 1

example : data.infectionTime g 0 () = 0 :=
  data.infectionTime_eq_zero g (by simp [data])

example : data.infectionTime g 1 () ≤ 1 := by
  have hadj : g.Adj 0 1 := by simp [g]
  have h := data.infectionTime_le_add hadj ()
  have h0 : data.infectionTime g 0 () = 0 := data.infectionTime_eq_zero g (by simp [data])
  have hd : data.transmissionDelay 0 1 () = 1 := by
    simp only [SIRData.transmissionDelay, data]
    norm_num
  rw [h0, hd, zero_add] at h
  exact h

example : data.infectionTime g 1 () ≤ 5 :=
  (data.infectionTime_le_seedTime g 1 ()).trans (by simp [SIRData.seedTime, data])

private noncomputable def earlyRecovery : SIRData (Fin 2) Unit :=
  { data with recoveryTime := fun _ _ => (1 / 2 : ℝ≥0∞) }

/-- A germ emitted after its sender recovered transmits nothing. -/
example : earlyRecovery.transmissionDelay 0 1 () = ∞ := by
  simp [SIRData.transmissionDelay, earlyRecovery, data]

/-! ### The quantities of the integral equation -/

example : noTransmissionProb (fun _ => 3) (Measure.dirac ∞) 2 = Real.exp (-6) := by
  rw [noTransmissionProb_dirac_top 3 (by norm_num)]
  norm_num

example : noTransmissionProb (fun _ => 3) (Measure.dirac ∞) (-1) = 1 := by
  simp [noTransmissionProb]

example : noSelfInfectionProb (fun _ => 2) 3 = Real.exp (-6) := by
  rw [noSelfInfectionProb_const 2 (by norm_num)]
  norm_num

/-- With no recovery, the infectiousness is the transmission rate. -/
example (ε t : ℝ) : infectiousness (fun _ => ε) (Measure.dirac ∞) t = ε := by
  simp [infectiousness, recoveryTail_dirac_top]

/-- With no recovery and $\varepsilon\ne0$, $\varphi_t=e^{-\varepsilon t}$ is the case $\mu=0$ of
the exponential formula. It is a probability for $\varepsilon>0$ and $t\ge0$. -/
example (ε t : ℝ) (hε : ε ≠ 0) : expRecoveryNoTransmission 0 ε t = Real.exp (-ε * t) := by
  simp [expRecoveryNoTransmission, hε]

example : expRecoveryNoTransmission 1 1 0 = 1 :=
  expRecoveryNoTransmission_zero (by norm_num)

/-- The point mass at `∞` (no recovery) is an admissible recovery law. -/
example : IsAbsContPlusDiscrete (Measure.dirac ∞) := by
  refine ⟨∅, Set.countable_empty, ?_⟩
  rw [Measure.restrict_eq_zero.mpr (by simp), Measure.map_zero, Measure.singularPart_zero]
  rfl

/-! ### The closed form with no recovery -/

example (ε lam : ℝ) : noRecoveryClosedForm ε lam 1 0 = 1 := by
  simp [noRecoveryClosedForm]

example : noRecoveryClosedForm 1 1 3 0 = 1 := by
  norm_num [noRecoveryClosedForm]

/-- For $n=1$, $\varepsilon=\lambda=1$: $s_1=\exp(-e^{-1})$. -/
example : noRecoveryClosedForm 1 1 1 1 = Real.exp (-Real.exp (-1)) := by
  norm_num [noRecoveryClosedForm]

/-- The closed form solves the integral equation, here for the binary tree ($n=2$). -/
example (t : ℝ) (ht : 0 ≤ t) :
    SolvesIntegralEquation (noTransmissionProb (fun _ => 1) (Measure.dirac ∞))
      (noSelfInfectionProb (fun _ => 2)) 2 0 (noRecoveryClosedForm 1 2 2) t :=
  noRecoveryClosedForm_integralEquation (by norm_num) (by norm_num) (by norm_num) t ht

/-- With exponential recovery, here $\mu=\varepsilon=\lambda=1$ and $p=0$, $s\equiv1$ does not
solve the equation: its derivative $0$ differs from
$-(\mu+\varepsilon)+\varepsilon(1-p)e^{-\lambda t}+\mu=e^{-t}-1$. -/
example : ¬ ∀ t, 0 ≤ t → SolvesIntegralEquation (expRecoveryNoTransmission 1 1)
    (fun u => Real.exp (-1 * u)) 2 0 (fun _ => 1) t := by
  rw [exponentialRecovery_integralEquation_iff (by norm_num) continuousOn_const]
  rintro ⟨-, h⟩
  have h1 := (h 1 one_pos).unique (hasDerivAt_const 1 (1 : ℝ))
  have : Real.exp (-1) < 1 := by
    simp
  norm_num at h1
  linarith

/-! ### The master equation with exponential recovery -/

example : infectiousness (fun _ => 2) (exponentialRecoveryLaw 3) 1 = 2 * Real.exp (-3) := by
  rw [infectiousness_exponentialRecoveryLaw 2 (by norm_num) (by norm_num)]
  norm_num

/-- With nobody susceptible lost ($S\equiv1$) the master equation holds, and the
Kermack–McKendrick identification gives $S_0+I_0=1$ and $S'=-\varepsilon SI$, here at $t=0$. -/
example (ε μ : ℝ) :
    1 + kermackMcKendrickInfected μ (fun _ => 1) 0 = 1 ∧
      HasDerivWithinAt (fun _ => (1 : ℝ)) (-ε * 1 * kermackMcKendrickInfected μ (fun _ => 1) 0)
        (Set.Ici (0 : ℝ)) 0 := by
  have h := masterEquation_kermackMcKendrick (ε := ε) (μ := μ) (S := fun _ => (1 : ℝ))
    continuousOn_const (fun _ _ => one_pos) (fun t _ => by simp)
  exact ⟨h.1, (h.2.2 0 le_rfl).1⟩

/-- The same solution, observed from time `1` on, solves the Kermack–McKendrick system. -/
example (ε μ : ℝ) :
    MathlibExt.Biology.Epidemiology.SIR.IsSolution ε μ 1 (fun _ => 1)
      (fun t => kermackMcKendrickInfected μ (fun _ => 1) (t + 1))
      (fun t => 1 - 1 - kermackMcKendrickInfected μ (fun _ => 1) (t + 1)) :=
  masterEquation_isSolution (S := fun _ => (1 : ℝ)) continuousOn_const (fun _ _ => one_pos)
    (fun t _ => by simp) one_pos

/-! ### Infected and recovered fractions for a general recovery law -/

example : recoveryTail (exponentialRecoveryLaw 2) 1 = Real.exp (-2) := by
  rw [recoveryTail_exponentialRecoveryLaw (by norm_num) (by norm_num)]
  norm_num

/-- With everybody infected at the start ($S\equiv0$, the case $p=1$) and for $t>0$, the infected
fraction is the recovery tail $\beta_t$ and the recovered fraction is $1-\beta_t$. -/
example (ρ : MeasureTheory.Measure ℝ≥0∞) (t : ℝ) (ht : 0 < t) :
    infectedFraction ρ (fun _ => 0) t = recoveryTail ρ t ∧
      recoveredFraction ρ (fun _ => 0) t = 1 - recoveryTail ρ t := by
  simp [infectedFraction, recoveredFraction, not_le.mpr ht]

/-- At time `0` the fractions take the source's initial values $I_0=1-S_0$ and $R_0=0$, whatever
the recovery law, including an atom of $H$ at `0`. -/
example (S : ℝ → ℝ) :
    infectedFraction (Measure.dirac 0) S 0 = 1 - S 0 ∧
      recoveredFraction (Measure.dirac 0) S 0 = 0 := by
  simp [infectedFraction, recoveredFraction]

/-- With no recovery, nobody is recovered and the infected fraction is $1-S$, here for
$S_t=e^{-t}$. -/
example (t : ℝ) (ht : 0 ≤ t) :
    recoveredFraction (Measure.dirac ∞) (fun u => Real.exp (-u)) t = 0 ∧
      infectedFraction (Measure.dirac ∞) (fun u => Real.exp (-u)) t = 1 - Real.exp (-t) := by
  have hac : AbsolutelyContinuousOnInterval (fun u => Real.exp (-u)) 0 t := by
    have : ContDiff ℝ 1 fun u : ℝ => Real.exp (-u) := by fun_prop
    exact this.contDiffOn.absolutelyContinuousOnInterval
  exact ⟨recoveredFraction_dirac_top _ t, infectedFraction_dirac_top ht hac⟩

/-- The three fractions add up to one and are nonnegative, here for $S_t=e^{-t}/2$ and an
exponential recovery time of rate `1`. -/
example (t : ℝ) (ht : 0 ≤ t) :
    (fun u => Real.exp (-u) / 2) t +
        infectedFraction (exponentialRecoveryLaw 1) (fun u => Real.exp (-u) / 2) t +
        recoveredFraction (exponentialRecoveryLaw 1) (fun u => Real.exp (-u) / 2) t = 1 ∧
      0 ≤ infectedFraction (exponentialRecoveryLaw 1) (fun u => Real.exp (-u) / 2) t ∧
      0 ≤ recoveredFraction (exponentialRecoveryLaw 1) (fun u => Real.exp (-u) / 2) t := by
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure (one_pos : (0 : ℝ) < 1)
  have hprob : IsProbabilityMeasure (exponentialRecoveryLaw 1) := by
    unfold exponentialRecoveryLaw
    infer_instance
  have hac : AbsolutelyContinuousOnInterval (fun u => Real.exp (-u) / 2) 0 t := by
    have : ContDiff ℝ 1 fun u : ℝ => Real.exp (-u) / 2 := by fun_prop
    exact this.contDiffOn.absolutelyContinuousOnInterval
  have hanti : AntitoneOn (fun u => Real.exp (-u) / 2) (Set.Icc 0 t) := fun a _ b _ hab => by
    have := Real.exp_le_exp.mpr (neg_le_neg hab)
    simp only
    linarith
  have hS0 : (fun u => Real.exp (-u) / 2) 0 ≤ 1 := by norm_num
  exact ⟨susceptible_add_infectedFraction_add_recoveredFraction ht hac,
    infectedFraction_nonneg _ hS0 hanti, recoveredFraction_nonneg _ hS0 hanti⟩

end Domains.Biology.Epidemiology.HomogeneousTreeSIR.Tests
