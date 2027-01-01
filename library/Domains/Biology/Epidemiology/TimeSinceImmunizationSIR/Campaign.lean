/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.TimeSinceImmunizationSIR.AgeClasses
public import Domains.Biology.Epidemiology.VaccinationPriority

/-!
# Vaccination policies and return fluxes

`Campaign` evaluates class-specific feedback controls on a population. `Campaign.IsOptimal`
compares feasible campaigns with the same initial profiles. `IsClassSolution.mass_and_returns`
specializes the dynamics to classes without ageing, including the single-population case,
allowing some immunity windows to have elapsed while others have not.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Epidemiology.TimeSinceImmunizationSIR

open MeasureTheory Set Real

variable {n m : ℕ}

/-- **Vaccination campaign.** A trajectory for each age class and a rule for the dose of each
vaccine in each class, depending on time, susceptible population, vaccinated profiles,
infected population and recovered profile, in that order. The dynamics and supply constraints
are imposed in `Campaign.Feasible`.

Source: R. M. Colombo and M. Garavello, *Infectious Diseases Spreading Fought by Multiple
Vaccines Having a Prescribed Time Effect*, Acta Biotheoretica 71 (2023), article 1,
arXiv:2112.14626, §§3–4 (not read; unverified). -/
structure Campaign (n m : ℕ) where
  /-- Class trajectories. -/
  state : Fin n → Trajectory m
  /-- The control rule for a class and vaccine. -/
  rule : Fin n → Fin m → ℝ → ℝ → (Fin m → ℝ → ℝ) → ℝ → (ℝ → ℝ) → ℝ

/-- **Realized dose rate** of vaccine `j` in class `i` at time `t`, evaluated on that class's
current state with each immune profile zeroed outside its class window. -/
def Campaign.rate (P : Campaign n m) (M : Fin n → Model m) (i : Fin n) (j : Fin m) (t : ℝ) : ℝ :=
  let x := P.state i
  P.rule i j t (x.S t) (fun k => (Icc 0 ((M i).T k)).indicator (x.V k t)) (x.I t)
    ((Icc 0 (M i).TR).indicator (x.R t))

/-- **Feasibility with cumulative supply.** The class equations hold with nonnegative doses.
Each realized rate is integrable on every initial subinterval and the total number of doses
of each vaccine over the classes never exceeds its available stock `B j t`. This specifies a
cumulative form of the supply constraint. -/
def Campaign.Feasible (P : Campaign n m) (M : Fin n → Model m) (ν : Fin n → ℝ)
    (Tend : ℝ) (B : Fin m → ℝ → ℝ) : Prop :=
  IsClassSolution M ν (P.rate M) Tend P.state ∧
    (∀ i j, ∀ t ∈ Icc 0 Tend, IntervalIntegrable (P.rate M i j) volume 0 t) ∧
    ∀ j, ∀ t ∈ Icc 0 Tend, ∑ i, VaccinationPriority.doses (P.rate M i j) t ≤ B j t

/-- **Optimality under a given loss.** A feasible campaign minimizes `loss` over the feasible
campaigns with the same initial populations and immune profiles within each class window.
No choice of objective or existence of an optimum is assumed. -/
def Campaign.IsOptimal (P : Campaign n m) (M : Fin n → Model m) (ν : Fin n → ℝ)
    (Tend : ℝ) (B : Fin m → ℝ → ℝ) (loss : Campaign n m → ℝ) : Prop :=
  P.Feasible M ν Tend B ∧ ∀ Q : Campaign n m, Q.Feasible M ν Tend B →
    (∀ i, (Q.state i).S 0 = (P.state i).S 0 ∧ (Q.state i).I 0 = (P.state i).I 0 ∧
      EqOn ((Q.state i).R 0) ((P.state i).R 0) (Icc 0 (M i).TR) ∧
        ∀ j, EqOn ((Q.state i).V j 0) ((P.state i).V j 0) (Icc 0 ((M i).T j))) → loss P ≤ loss Q

/-- **Outflow from a finite immunity window.** At `t > T` it is the inflow at `t - T` times
the survival factor along that cohort. At `t ≤ T` the cohort comes from the initial profile
at age `T - t`, including the corner `t = T`.

Source: R. M. Colombo and M. Garavello, *Infectious Diseases Spreading Fought by Multiple
Vaccines Having a Prescribed Time Effect*, Acta Biotheoretica 71 (2023), article 1,
arXiv:2112.14626, §§2–3 (not read; unverified). -/
def windowOutflow (T : ℝ) (ρ I initial inflow : ℝ → ℝ) (t : ℝ) : ℝ :=
  if T < t then inflow (t - T) * exp (-∫ s in 0..T, ρ s * I (t - T + s))
  else initial (T - t) * exp (-∫ s in 0..t, ρ (T - t + s) * I s)

/-- **Mass and delayed returns with several vaccines.** In any class without ageing transfers
(all transfer rates zero), at an interior time, with `C¹` immune densities and continuous
residual susceptibilities, the class population has derivative `-μ I`. The susceptible
equation uses `windowOutflow` for recovery and each vaccine, even before all the windows have
elapsed. A single class gives the population without host-age structure. Derived here.

Source: R. M. Colombo and M. Garavello, *Infectious Diseases Spreading Fought by Multiple
Vaccines Having a Prescribed Time Effect*, Acta Biotheoretica 71 (2023), article 1,
arXiv:2112.14626, §§2–3 (not read; unverified). -/
theorem IsClassSolution.mass_and_returns {M : Fin n → Model m} {p : Fin n → Fin m → ℝ → ℝ}
    {Tend : ℝ} {X : Fin n → Trajectory m} (h : IsClassSolution M 0 p Tend X) (i : Fin n)
    (hR : ContDiff ℝ 1 (Function.uncurry (X i).R))
    (hV : ∀ j, ContDiff ℝ 1 (Function.uncurry ((X i).V j)))
    (hρR : Continuous (M i).ρR) (hρV : ∀ j, Continuous ((M i).ρV j))
    {t : ℝ} (ht : t ∈ Ioo 0 Tend) :
    let A := M i
    let Y := X i
    HasDerivAt (A.totalPopulation Y) (-(A.μ * Y.I t)) t ∧
    HasDerivWithinAt Y.S (-(A.ρS * Y.I t * Y.S t) +
      windowOutflow A.TR A.ρR Y.I (Y.R 0) (fun s => A.θ * Y.I s) t +
      ∑ j, windowOutflow (A.T j) (A.ρV j) Y.I (Y.V j 0) (p i j) t - ∑ j, p i j t)
      (Icc 0 Tend) t := by
  have hY := (isClassSolution_zero h.windows h.doses).mp h i
  obtain ⟨hTR, hT⟩ := h.windows i
  refine ⟨hY.hasDerivAt_totalPopulation hR hV hρR hρV hTR hT ht, ?_⟩
  refine (hY.hasDerivWithinAt_S t (Ioo_subset_Icc_self ht)).congr_deriv ?_
  congr 2
  · congr 1
    unfold windowOutflow
    split
    · exact hY.R_eq_of_lt hR hρR hTR ‹_› ht.2.le
    · exact hY.R_eq_of_le hR hρR ht.1.le (not_lt.mp ‹_›) ht.2.le
  · refine Finset.sum_congr rfl fun j _ => ?_
    unfold windowOutflow
    split
    · exact hY.V_eq_of_lt j (hV j) (hρV j) (hT j) ‹_› ht.2.le
    · exact hY.V_eq_of_le j (hV j) (hρV j) ht.1.le (not_lt.mp ‹_›) ht.2.le

end Domains.Biology.Epidemiology.TimeSinceImmunizationSIR
