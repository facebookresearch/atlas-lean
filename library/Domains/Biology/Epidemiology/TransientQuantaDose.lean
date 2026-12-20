/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic

import Domains.Biology.Biophysics.CompartmentKinetics
import MathlibExt.Analysis.ODE.ConstantInputRelaxation
import MathlibExt.Probability.Distributions.PoissonGamma

/-!
# Transient quanta concentration and dose in a well-mixed room

In a well-mixed room of volume $V > 0$ holding a natural number $I$ of occupants, each emitting
infectious quanta at the constant rate $\mathrm{ER}_q \ge 0$, with quanta removed at the total
first-order rate $\mathrm{IVRR} > 0$ and initial concentration $n_0 \ge 0$, the concentration
relaxes monotonically to the steady state $\mathrm{ER}_q I / (\mathrm{IVRR}\, V)$, the dose inhaled
at a constant rate $\mathrm{IR} \ge 0$ over a time $T \ge 0$ has a closed form, and a Poisson
number of inhaled quanta with that mean is at least one with probability $1 - e^{-D_q}$, where
$D_q$ is the dose.
-/

public section

open Filter Topology Set MeasureTheory ProbabilityTheory
open MathlibExt.Biology.Biophysics.CompartmentKinetics

namespace Domains.Biology.Epidemiology.TransientQuantaDose

/-- **Transient quanta concentration and dose in a well-mixed room.** A room of volume $V > 0$
holds a natural number $I$ of infectious occupants, each emitting airborne infectious quanta at the
constant rate $\mathrm{ER}_q \ge 0$. Quanta are removed by first-order processes at the total rate
$\mathrm{IVRR} = \mathrm{AER} + k + \lambda > 0$, the sum of the air exchange rate $\mathrm{AER}$,
the deposition rate $k$ and the viral inactivation rate $\lambda$. Let the quanta concentration $n$
satisfy the mass balance $n'(t) = \mathrm{ER}_q I / V - \mathrm{IVRR}\, n(t)$, with a two-sided
derivative, at every $t \ge 0$, and $n(0) = n_0 \ge 0$, and put
$n_\infty = \mathrm{ER}_q I / (\mathrm{IVRR}\, V)$. Then:

1. For $t \ge 0$,
   $n(t) = n_0 e^{-\mathrm{IVRR}\, t} + n_\infty (1 - e^{-\mathrm{IVRR}\, t})$. The concentration
   is nondecreasing on $[0, \infty)$ if $n_0 \le n_\infty$ and nonincreasing there if
   $n_\infty \le n_0$, and $n(t) \to n_\infty$ as $t \to \infty$.
2. A susceptible inhaling at the constant rate $\mathrm{IR} \ge 0$ for a time $T \ge 0$ receives
   the dose $D_q = \mathrm{IR} \int_0^T n(t)\, dt
   = \mathrm{IR}\, (n_\infty T + (n_0 - n_\infty)(1 - e^{-\mathrm{IVRR}\, T}) / \mathrm{IVRR})$,
   and $D_q \ge 0$.
3. A Poisson number of inhaled quanta with mean $D_q$ is at least one with probability
   $1 - e^{-D_q}$. Reading infection as inhaling at least one quantum, this is the probability of
   infection $P_I = 1 - e^{-D_q}$.

Source: Derived here from the [transient quanta concentration and dose page](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/epidemics-on-networks/stochastic-network-spatial-and-vector-models/quanta-emission-and-airborne-infection-risk/transient-quanta-concentration-and-dose-in-a-well-mixed-room.md),
which credits [G. Buonanno, L. Morawska and L. Stabile, *Quantitative assessment of the risk of
airborne transmission of SARS-CoV-2 infection: Prospective and retrospective applications*
(Section 2.1, Eqs. (2)–(4))][buonanno2020quantitative] (not read; unverified). -/
theorem transient_quanta_concentration_and_dose {V ERq AER k lam n₀ IR T : ℝ} (I : ℕ)
    (hV : 0 < V) (hERq : 0 ≤ ERq) (hIVRR : 0 < AER + k + lam) (hn₀ : 0 ≤ n₀) (hIR : 0 ≤ IR)
    (hT : 0 ≤ T) {n : ℝ → ℝ}
    (hn : ∀ t, 0 ≤ t → HasDerivAt n (ERq * I / V - (AER + k + lam) * n t) t) (h0 : n 0 = n₀) :
    let IVRR := AER + k + lam
    let nInf := ERq * I / (IVRR * V)
    let Dq := IR * ∫ t in (0 : ℝ)..T, n t
    (∀ t, 0 ≤ t → n t = n₀ * Real.exp (-IVRR * t) + nInf * (1 - Real.exp (-IVRR * t))) ∧
      (n₀ ≤ nInf → MonotoneOn n (Ici 0)) ∧ (nInf ≤ n₀ → AntitoneOn n (Ici 0)) ∧
      Tendsto n atTop (𝓝 nInf) ∧
      Dq = IR * (nInf * T + (n₀ - nInf) * ((1 - Real.exp (-IVRR * T)) / IVRR)) ∧
      0 ≤ Dq ∧ (poissonMeasure Dq.toNNReal).real {m | 1 ≤ m} = 1 - Real.exp (-Dq) := by
  intro IVRR nInf Dq
  have hsol : IsSolution IVRR (ERq * I / V) n := hn
  have hR : 0 ≤ ERq * I / V := div_nonneg (mul_nonneg hERq (Nat.cast_nonneg I)) hV.le
  have hsteady : steadyAmount IVRR (ERq * I / V) = nInf := by
    simp only [steadyAmount, nInf, div_div, mul_comm V]
  -- On `[0, ∞)` the concentration is the constant-input relaxation started at `n₀`.
  have hamount (t : ℝ) (ht : 0 ≤ t) : n t = amount IVRR (ERq * I / V) n₀ t := by
    rw [hsol.eq_amount ht, h0]
  have hform (t : ℝ) (ht : 0 ≤ t) : n t = nInf + (n₀ - nInf) * Real.exp (-IVRR * t) := by
    rw [hamount t ht, amount_eq_of_ne_zero hIVRR.ne', ← steadyAmount, hsteady]
  have hexp : ∫ t in (0 : ℝ)..T, Real.exp (-IVRR * t) = (1 - Real.exp (-IVRR * T)) / IVRR := by
    have h := intervalIntegral.integral_comp_sub_left (fun s ↦ Real.exp (-IVRR * s))
      (a := 0) (b := T) T
    simp only [sub_self, sub_zero] at h
    rw [← h]
    exact integral_exp_neg_mul_sub hIVRR.ne' T
  have hint : ∫ t in (0 : ℝ)..T, n t =
      nInf * T + (n₀ - nInf) * ((1 - Real.exp (-IVRR * T)) / IVRR) := by
    rw [intervalIntegral.integral_congr (g := fun t ↦ nInf + (n₀ - nInf) * Real.exp (-IVRR * t))
      fun t ht ↦ hform t (by rw [uIcc_of_le hT] at ht; exact ht.1),
      intervalIntegral.integral_add intervalIntegrable_const
        ((by fun_prop : Continuous fun t ↦ (n₀ - nInf) * Real.exp (-IVRR * t)).intervalIntegrable
          _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hexp]
    simp only [sub_zero, smul_eq_mul]
    ring
  have hDq : 0 ≤ Dq := mul_nonneg hIR (intervalIntegral.integral_nonneg hT fun t ht ↦ by
    rw [hamount t ht.1]
    exact amount_nonneg hIVRR.le hR hn₀ ht.1)
  refine ⟨fun t ht ↦ by rw [hform t ht]; ring, fun h ↦ ?_, fun h ↦ ?_, ?_,
    show IR * (∫ t in (0 : ℝ)..T, n t) = _ by rw [hint], hDq, ?_⟩
  · have hm := amount_monotone hIVRR (R := ERq * I / V) (A₀ := n₀) (by rwa [hsteady])
    intro a ha b hb hab
    rw [hamount a ha, hamount b hb]
    exact hm hab
  · have hm := amount_antitone hIVRR (R := ERq * I / V) (A₀ := n₀) (by rwa [hsteady])
    intro a ha b hb hab
    rw [hamount a ha, hamount b hb]
    exact hm hab
  · have h := tendsto_amount hIVRR (ERq * I / V) n₀
    rw [hsteady] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (hamount t ht).symm
  · -- A Poisson count with mean `Dq` is zero with probability `e^{-Dq}`.
    have h := poissonMeasure_real_Ici_succ Dq.toNNReal 0
    rw [zero_add, poissonCDF_zero_right, Real.coe_toNNReal _ hDq] at h
    exact h

end Domains.Biology.Epidemiology.TransientQuantaDose
