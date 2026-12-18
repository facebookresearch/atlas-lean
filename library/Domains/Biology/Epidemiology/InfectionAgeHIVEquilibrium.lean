/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive equilibrium of the infection-age HIV model

Virus-to-cell and cell-to-cell transmission with logistic proliferation.

The model is defined by the following declarations:

- `WantedExt.Biology.InfectionAgeHIVEquilibriumWanted.Params`
- `WantedExt.Biology.InfectionAgeHIVEquilibriumWanted.Params.Admissible`
- `WantedExt.Biology.InfectionAgeHIVEquilibriumWanted.Params.infectivity`
- `WantedExt.Biology.InfectionAgeHIVEquilibriumWanted.Params.P`
- `WantedExt.Biology.InfectionAgeHIVEquilibriumWanted.Params.Q`
- `WantedExt.Biology.InfectionAgeHIVEquilibriumWanted.Params.totalLoad`
- `WantedExt.Biology.InfectionAgeHIVEquilibriumWanted.Params.weightedLoad`
- `WantedExt.Biology.InfectionAgeHIVEquilibriumWanted.Params.IsEquilibrium`
- `WantedExt.Biology.InfectionAgeHIVEquilibriumWanted.Params.IsPositiveEquilibrium`

## Main results

`WantedExt.Biology.InfectionAgeHIVEquilibriumWanted.exists_unique_positive_equilibrium_iff_Q_pos`:
For admissible parameters, with `P = N β₁ + c β₂` and `Q = K P (Λ P + c (r - μ)) - c² r`,
a positive equilibrium exists if and only if `Q > 0`; it is then unique, with
`T̄ = c / P`, `∫ ī = Q / (P (K (N σ β₁ + c β₂) + c r))`, `V̄ = N σ / c · ∫ ī`, and an
age profile proportional to `e^{-σa}` on `[0, ∞)`. Uniqueness of the age profile is on
the physical age domain `[0, ∞)`; the profile is unconstrained at negative ages. The
proof shows the age profile is exponential from the steady transport equation,
evaluates the total load from the exponential integral and the weighted load with the
infectivity normalization `β⋆ = σ e^{στ}`, and solves the stationary `T` and `V`
equations. The private proof lemmas are
`WantedExt.Biology.InfectionAgeHIVEquilibriumWanted.P_pos`,
`WantedExt.Biology.InfectionAgeHIVEquilibriumWanted.denomA_pos`,
`WantedExt.Biology.InfectionAgeHIVEquilibriumWanted.expForm_of_hasDerivAt`,
`WantedExt.Biology.InfectionAgeHIVEquilibriumWanted.aeEq_infectivity`,
`WantedExt.Biology.InfectionAgeHIVEquilibriumWanted.totalLoad_of_expForm`,
`WantedExt.Biology.InfectionAgeHIVEquilibriumWanted.weightedLoad_of_expForm`,
`WantedExt.Biology.InfectionAgeHIVEquilibriumWanted.values_of_posEq`,
`WantedExt.Biology.InfectionAgeHIVEquilibriumWanted.mkPosEq`, and
`WantedExt.Biology.InfectionAgeHIVEquilibriumWanted.exists_of_Q_pos`.

Sources: X. Zhang, Z. Liu, "Bifurcation Analysis of an Age Structured HIV Infection Model
with Both Virus-to-Cell and Cell-to-Cell Transmissions", Int. J. Bifurcation Chaos 28
(2018), 1850109, https://doi.org/10.1142/s0218127418501092; arXiv:1711.02739, Section 1
(model and Assumption 1.1), Section 2.1 (rescaling) and Section 2.2 (existence of
equilibria), https://doi.org/10.48550/arXiv.1711.02739.
-/

@[expose] public section

namespace WantedExt.Biology.InfectionAgeHIVEquilibriumWanted

open MeasureTheory

/-- Parameters of the infection-age HIV model: source `Λ`, death `μ` of uninfected
cells, logistic proliferation `r, K`, infection rates `β₁` (virus-to-cell) and `β₂`
(cell-to-cell), death `σ` of infected cells, burst size `N`, viral clearance `c`,
eclipse period `τ` and peak infectivity `β⋆`. -/
structure Params where
  source : ℝ
  deathU : ℝ
  prolif : ℝ
  capacity : ℝ
  betaV : ℝ
  betaC : ℝ
  deathI : ℝ
  burst : ℝ
  clear : ℝ
  eclipse : ℝ
  betaStar : ℝ

namespace Params

/-- Positivity of all parameters, with the infectivity normalization
`β⋆ = σ e^{στ}` (equivalent to `∫ β(a) e^{-σa} = 1` for the step `β` below). -/
structure Admissible (q : Params) : Prop where
  source_pos : 0 < q.source
  deathU_pos : 0 < q.deathU
  prolif_pos : 0 < q.prolif
  capacity_pos : 0 < q.capacity
  betaV_pos : 0 < q.betaV
  betaC_pos : 0 < q.betaC
  deathI_pos : 0 < q.deathI
  burst_pos : 0 < q.burst
  clear_pos : 0 < q.clear
  eclipse_pos : 0 < q.eclipse
  betaStar_eq : q.betaStar = q.deathI * Real.exp (q.deathI * q.eclipse)

/-- Age-dependent infectivity: `β⋆` for age at least `τ`, otherwise `0`. -/
noncomputable def infectivity (q : Params) (a : ℝ) : ℝ :=
  if q.eclipse ≤ a then q.betaStar else 0

/-- Combined transmission `P = N β₁ + c β₂`. -/
noncomputable def P (q : Params) : ℝ := q.burst * q.betaV + q.clear * q.betaC

/-- Threshold `Q = K P (Λ P + c (r - μ)) - c² r`. -/
noncomputable def Q (q : Params) : ℝ :=
  q.capacity * P q * (q.source * P q + q.clear * (q.prolif - q.deathU)) -
    q.clear ^ 2 * q.prolif

/-- Total infected load `∫₀^∞ i(a) da`. -/
noncomputable def totalLoad (i : ℝ → ℝ) : ℝ := ∫ a in Set.Ioi (0 : ℝ), i a ∂volume

/-- Infectivity-weighted load `∫₀^∞ β(a) i(a) da`. -/
noncomputable def weightedLoad (q : Params) (i : ℝ → ℝ) : ℝ :=
  ∫ a in Set.Ioi (0 : ℝ), q.infectivity a * i a ∂volume

/-- Steady state of the model: `L¹` age profile, continuous on `[0, ∞)`,
satisfying `di/da = -σ i` for `a > 0`, the boundary condition
`i(0) = β₁ T V + β₂ T ∫ β i`, and the stationary `T` and `V` equations.
Integrability and continuity supply the source's `L¹₊` and trace regularity. -/
def IsEquilibrium (q : Params) (T V : ℝ) (i : ℝ → ℝ) : Prop :=
  IntegrableOn i (Set.Ioi (0 : ℝ)) volume ∧
  IntegrableOn (fun a => q.infectivity a * i a) (Set.Ioi (0 : ℝ)) volume ∧
  ContinuousOn i (Set.Ici (0 : ℝ)) ∧
  (∀ a, 0 < a → HasDerivAt i (-q.deathI * i a) a) ∧
  i 0 = q.betaV * T * V + q.betaC * T * weightedLoad q i ∧
  q.source - q.deathU * T + q.prolif * T * (1 - (T + totalLoad i) / q.capacity)
    - q.betaV * T * V - q.betaC * T * totalLoad i = 0 ∧
  q.burst * q.deathI * totalLoad i - q.clear * V = 0

/-- Positive steady state: positive `T` and `V`, nonnegative profile with positive mass. -/
def IsPositiveEquilibrium (q : Params) (T V : ℝ) (i : ℝ → ℝ) : Prop :=
  0 < T ∧ 0 < V ∧ (∀ a, 0 ≤ a → 0 ≤ i a) ∧ 0 < totalLoad i ∧ IsEquilibrium q T V i

end Params

open Params

/-- `WantedExt.Biology.InfectionAgeHIVEquilibriumWanted.P_pos`.
The combined transmission rate `P = N β₁ + c β₂` is positive for admissible
parameters. -/
private theorem P_pos (q : Params) (hq : q.Admissible) : 0 < P q :=
  add_pos (mul_pos hq.burst_pos hq.betaV_pos) (mul_pos hq.clear_pos hq.betaC_pos)

/-- `WantedExt.Biology.InfectionAgeHIVEquilibriumWanted.denomA_pos`.
The denominator factor `K (N σ β₁ + c β₂) + c r` is positive for admissible
parameters. -/
private theorem denomA_pos (q : Params) (hq : q.Admissible) :
    0 < q.capacity * (q.burst * q.deathI * q.betaV + q.clear * q.betaC) +
      q.clear * q.prolif :=
  add_pos (mul_pos hq.capacity_pos (add_pos
    (mul_pos (mul_pos hq.burst_pos hq.deathI_pos) hq.betaV_pos)
    (mul_pos hq.clear_pos hq.betaC_pos))) (mul_pos hq.clear_pos hq.prolif_pos)

/-- `WantedExt.Biology.InfectionAgeHIVEquilibriumWanted.expForm_of_hasDerivAt`.
Solutions of `i' = -σ i` on `(0, ∞)` that are continuous on `[0, ∞)` are
exponential: `i a = i 0 * e^{-σa}` for `a ≥ 0`. The weighted profile
`i(a) e^{σa}` has zero derivative on `(0, ∞)`, hence is constant there, and the
exponential form extends to `a = 0` by continuity. -/
private theorem expForm_of_hasDerivAt (q : Params) (i : ℝ → ℝ)
    (hcont : ContinuousOn i (Set.Ici 0))
    (hderiv : ∀ a, 0 < a → HasDerivAt i (-q.deathI * i a) a) :
    ∀ a, 0 ≤ a → i a = i 0 * Real.exp (-q.deathI * a) := by
  have hlin : ∀ a : ℝ, HasDerivAt (fun a : ℝ => q.deathI * a) q.deathI a := fun a => by
    have h := (hasDerivAt_id a).const_mul q.deathI
    rwa [mul_one] at h
  have hderiv_g : ∀ a ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun a : ℝ => i a * Real.exp (q.deathI * a)) 0 a := by
    intro a ha
    have ha' : 0 < a := Set.mem_Ioi.mp ha
    have he : HasDerivAt (fun a : ℝ => Real.exp (q.deathI * a))
        (Real.exp (q.deathI * a) * q.deathI) a := (hlin a).exp
    have hmul := (hderiv a ha').fun_mul he
    have hval : (-q.deathI * i a) * Real.exp (q.deathI * a) +
        i a * (Real.exp (q.deathI * a) * q.deathI) = 0 := by ring
    simpa only [hval] using hmul
  have hdiff : DifferentiableOn ℝ (fun a : ℝ => i a * Real.exp (q.deathI * a))
      (Set.Ioi 0) :=
    fun x hx => ((hderiv_g x hx).differentiableAt).differentiableWithinAt
  have hderiv' : Set.EqOn (deriv (fun a : ℝ => i a * Real.exp (q.deathI * a))) 0
      (Set.Ioi 0) := fun x hx => (hderiv_g x hx).deriv
  have hconst : ∀ a ∈ Set.Ioi (0 : ℝ), i a * Real.exp (q.deathI * a) =
      i 1 * Real.exp (q.deathI * 1) := fun a ha =>
    isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi 0).isPreconnected hdiff hderiv'
      ha (Set.mem_Ioi.mpr one_pos)
  have hEqIoi : Set.EqOn i (fun a : ℝ => (i 1 * Real.exp (q.deathI * 1)) *
      Real.exp (-q.deathI * a)) (Set.Ioi 0) := by
    intro a ha
    have ha' : 0 < a := Set.mem_Ioi.mp ha
    have hadd : q.deathI * a + -q.deathI * a = 0 := by ring
    have h1 : Real.exp (q.deathI * a) * Real.exp (-q.deathI * a) = 1 := by
      rw [← Real.exp_add, hadd, Real.exp_zero]
    have hga : i a * Real.exp (q.deathI * a) = i 1 * Real.exp (q.deathI * 1) :=
      hconst a ha
    calc i a = (i a * Real.exp (q.deathI * a)) * Real.exp (-q.deathI * a) := by
            rw [mul_assoc, h1, mul_one]
        _ = (i 1 * Real.exp (q.deathI * 1)) * Real.exp (-q.deathI * a) := by
            rw [hga]
  have hphi_cont : ContinuousOn (fun a : ℝ => (i 1 * Real.exp (q.deathI * 1)) *
      Real.exp (-q.deathI * a)) (Set.Ici 0) :=
    (Continuous.const_mul (Real.continuous_exp.comp
      (continuous_id.const_mul (-q.deathI))) (i 1 * Real.exp (q.deathI * 1))).continuousOn
  have hEqIci : ∀ a ∈ Set.Ici (0 : ℝ), i a = (i 1 * Real.exp (q.deathI * 1)) *
      Real.exp (-q.deathI * a) :=
    hEqIoi.of_subset_closure hcont hphi_cont Set.Ioi_subset_Ici_self
      (by rw [closure_Ioi])
  have hexp0 : Real.exp (-q.deathI * 0) = 1 := by rw [mul_zero, Real.exp_zero]
  have hg1 : i 1 * Real.exp (q.deathI * 1) = i 0 := by
    have h0 := hEqIci 0 (le_refl 0)
    rw [hexp0, mul_one] at h0
    exact h0.symm
  intro a ha
  rw [hEqIci a ha, hg1]

/-- `WantedExt.Biology.InfectionAgeHIVEquilibriumWanted.aeEq_infectivity`.
If `i a = C e^{-σa}` for `a ≥ 0`, then on `(0, ∞)` the weighted profile `β(a) * i(a)`
agrees almost everywhere with the indicator of `(τ, ∞)` times `β⋆ C e^{-σa}`
(they differ at most at `a = τ`). -/
private theorem aeEq_infectivity (q : Params) (C : ℝ) (i : ℝ → ℝ)
    (hform : ∀ a, 0 ≤ a → i a = C * Real.exp (-q.deathI * a)) :
    ∀ᵐ a ∂(volume : Measure ℝ), a ∈ Set.Ioi 0 →
      q.infectivity a * i a = (Set.Ioi q.eclipse).indicator
        (fun a => q.betaStar * C * Real.exp (-q.deathI * a)) a := by
  have hsingle : ∀ᵐ a ∂(volume : Measure ℝ), a ≠ q.eclipse :=
    Measure.ae_ne volume q.eclipse
  filter_upwards [hsingle] with a hne ha
  have ha' : 0 < a := Set.mem_Ioi.mp ha
  by_cases h : q.eclipse < a
  · have hi : i a = C * Real.exp (-q.deathI * a) := hform a ha'.le
    have hβ : q.infectivity a = q.betaStar := by simp [infectivity, le_of_lt h]
    have hG : (Set.Ioi q.eclipse).indicator
        (fun a => q.betaStar * C * Real.exp (-q.deathI * a)) a =
        q.betaStar * C * Real.exp (-q.deathI * a) :=
      Set.indicator_of_mem (Set.mem_Ioi.mpr h) _
    rw [hβ, hi, hG]
    ring
  · have hle : ¬ q.eclipse ≤ a := fun hle => hne (le_antisymm (not_lt.mp h) hle)
    have hβ : q.infectivity a = 0 := by simp [infectivity, hle]
    have hmem : a ∉ Set.Ioi q.eclipse := fun hm => h (Set.mem_Ioi.mp hm)
    have hG : (Set.Ioi q.eclipse).indicator
        (fun a => q.betaStar * C * Real.exp (-q.deathI * a)) a = 0 :=
      Set.indicator_of_notMem hmem _
    rw [hβ, hG, zero_mul]

/-- `WantedExt.Biology.InfectionAgeHIVEquilibriumWanted.totalLoad_of_expForm`.
For `σ > 0` and an exponential profile `i a = C * e^{-σa}` on `[0, ∞)`, the total
infected load is `C / σ`. -/
private theorem totalLoad_of_expForm (q : Params) (C : ℝ) (i : ℝ → ℝ)
    (hσ : 0 < q.deathI) (hform : ∀ a, 0 ≤ a → i a = C * Real.exp (-q.deathI * a)) :
    totalLoad i = C / q.deathI := by
  have hneg : -q.deathI < 0 := by linarith
  have hbase := integral_exp_mul_Ioi hneg (0 : ℝ)
  have hval : -Real.exp (-q.deathI * 0) / -q.deathI = 1 / q.deathI := by
    rw [mul_zero, Real.exp_zero, neg_div_neg_eq]
  have hcongr : ∀ᵐ a ∂(volume : Measure ℝ), a ∈ Set.Ioi 0 →
      i a = C * Real.exp (-q.deathI * a) :=
    Filter.Eventually.of_forall fun a ha => hform a (Set.mem_Ioi.mp ha).le
  change ∫ a in Set.Ioi (0 : ℝ), i a ∂volume = C / q.deathI
  rw [setIntegral_congr_ae measurableSet_Ioi hcongr, integral_const_mul, hbase, hval]
  ring

/-- `WantedExt.Biology.InfectionAgeHIVEquilibriumWanted.weightedLoad_of_expForm`.
For admissible parameters (so `σ > 0`, `τ > 0` and `β⋆ = σ e^{στ}`) and a profile
`i a = C e^{-σa}` on `[0, ∞)`, the infectivity-weighted load equals `C`. -/
private theorem weightedLoad_of_expForm (q : Params) (hq : q.Admissible) (C : ℝ)
    (i : ℝ → ℝ)
    (hform : ∀ a, 0 ≤ a → i a = C * Real.exp (-q.deathI * a)) :
    weightedLoad q i = C := by
  have hσ : 0 < q.deathI := hq.deathI_pos
  have hτ : 0 < q.eclipse := hq.eclipse_pos
  have hσ' : q.deathI ≠ 0 := ne_of_gt hσ
  have hneg : -q.deathI < 0 := by linarith
  have hbase := integral_exp_mul_Ioi hneg q.eclipse
  have hFG := aeEq_infectivity q C i hform
  have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ioi q.eclipse = Set.Ioi q.eclipse :=
    Set.inter_eq_self_of_subset_right (Set.Ioi_subset_Ioi hτ.le)
  have hadd : q.deathI * q.eclipse + -q.deathI * q.eclipse = 0 := by ring
  have hexp : Real.exp (q.deathI * q.eclipse) * Real.exp (-q.deathI * q.eclipse) = 1 := by
    rw [← Real.exp_add, hadd, Real.exp_zero]
  have hβ := hq.betaStar_eq
  have hfin : (q.deathI * Real.exp (q.deathI * q.eclipse) * C) *
      (-Real.exp (-q.deathI * q.eclipse) / -q.deathI) =
      C * (Real.exp (q.deathI * q.eclipse) * Real.exp (-q.deathI * q.eclipse)) := by
    field_simp
  change ∫ a in Set.Ioi (0 : ℝ), q.infectivity a * i a ∂volume = C
  rw [setIntegral_congr_ae measurableSet_Ioi hFG, setIntegral_indicator measurableSet_Ioi,
    hinter, integral_const_mul, hbase, hβ, hfin, hexp, mul_one]

/-- `WantedExt.Biology.InfectionAgeHIVEquilibriumWanted.values_of_posEq`.
For admissible parameters, every positive equilibrium takes the stated values:
`T = c / P`, the total load `Q / (P (K (N σ β₁ + c β₂) + c r))`, `V = N σ / c` times
that load, and an exponential age profile. -/
private theorem values_of_posEq (q : Params) (hq : q.Admissible) (T V : ℝ) (i : ℝ → ℝ)
    (h : IsPositiveEquilibrium q T V i) :
    T = q.clear / P q ∧
      totalLoad i = Q q / (P q * (q.capacity *
        (q.burst * q.deathI * q.betaV + q.clear * q.betaC) + q.clear * q.prolif)) ∧
      V = q.burst * q.deathI / q.clear * totalLoad i ∧
      ∃ C : ℝ, 0 < C ∧ ∀ a, 0 ≤ a → i a = C * Real.exp (-q.deathI * a) := by
  obtain ⟨-, -, -, hL, -, -, hcont, hderiv, hbound, hTeq, hVeq⟩ := h
  have hσ : 0 < q.deathI := hq.deathI_pos
  have hσ' : q.deathI ≠ 0 := ne_of_gt hσ
  have hc' : q.clear ≠ 0 := ne_of_gt hq.clear_pos
  have hK' : q.capacity ≠ 0 := ne_of_gt hq.capacity_pos
  have hP : 0 < P q := P_pos q hq
  have hP' : P q ≠ 0 := ne_of_gt hP
  have hD1 : 0 < q.capacity * (q.burst * q.deathI * q.betaV + q.clear * q.betaC) +
      q.clear * q.prolif := denomA_pos q hq
  have hD1' : q.capacity * (q.burst * q.deathI * q.betaV + q.clear * q.betaC) +
      q.clear * q.prolif ≠ 0 := ne_of_gt hD1
  have hPdef : P q = q.burst * q.betaV + q.clear * q.betaC := rfl
  have hQdef : Q q = q.capacity * P q *
      (q.source * P q + q.clear * (q.prolif - q.deathU)) - q.clear ^ 2 * q.prolif := rfl
  have hPne : q.burst * q.betaV + q.clear * q.betaC ≠ 0 := by
    rw [← hPdef]
    exact hP'
  have hformC : ∀ a, 0 ≤ a → i a = i 0 * Real.exp (-q.deathI * a) :=
    expForm_of_hasDerivAt q i hcont hderiv
  have hLval : totalLoad i = i 0 / q.deathI := totalLoad_of_expForm q (i 0) i hσ hformC
  have hWval : weightedLoad q i = i 0 := weightedLoad_of_expForm q hq (i 0) i hformC
  have hC : i 0 = totalLoad i * q.deathI := by rw [hLval, div_mul_cancel₀ _ hσ']
  have hCpos : 0 < i 0 := by rw [hC]; exact mul_pos hL hσ
  have hC' : i 0 ≠ 0 := ne_of_gt hCpos
  have hVval : V = q.burst * q.deathI / q.clear * totalLoad i := by
    have h1 : q.clear * V = q.burst * q.deathI * totalLoad i := by linarith [hVeq]
    have h2 : V = q.burst * q.deathI * totalLoad i / q.clear := by
      rw [← h1]
      exact (mul_div_cancel_left₀ _ hc').symm
    rw [h2]
    ring
  have hV2 : V = q.burst * i 0 / q.clear := by
    rw [hVval, hLval]
    field_simp
  have hTval : T = q.clear / P q := by
    rw [hWval, hV2] at hbound
    have hTP : T * P q = q.clear := by
      rw [hPdef]
      field_simp at hbound
      linarith
    rw [eq_div_iff hP']
    exact hTP
  have hLformula : totalLoad i = Q q / (P q * (q.capacity *
      (q.burst * q.deathI * q.betaV + q.clear * q.betaC) + q.clear * q.prolif)) := by
    have hkey : Q q = totalLoad i * (P q * (q.capacity *
        (q.burst * q.deathI * q.betaV + q.clear * q.betaC) + q.clear * q.prolif)) := by
      rw [hTval, hVval] at hTeq
      rw [hQdef, hPdef]
      rw [hPdef] at hTeq
      field_simp at hTeq ⊢
      linarith
    have hden : P q * (q.capacity * (q.burst * q.deathI * q.betaV + q.clear * q.betaC) +
        q.clear * q.prolif) ≠ 0 := mul_ne_zero hP' hD1'
    rw [hkey]
    exact (mul_div_cancel_right₀ _ hden).symm
  exact ⟨hTval, hLformula, hVval, i 0, hCpos, hformC⟩

/-- `WantedExt.Biology.InfectionAgeHIVEquilibriumWanted.mkPosEq`.
For admissible parameters with `Q > 0`, the stated values form a positive
equilibrium, with the exponential profile `C₀ e^{-σa}`. -/
private theorem mkPosEq (q : Params) (hq : q.Admissible) (L₀ C₀ : ℝ)
    (hL₀ : L₀ = Q q / (P q * (q.capacity *
      (q.burst * q.deathI * q.betaV + q.clear * q.betaC) + q.clear * q.prolif)))
    (hC₀ : C₀ = q.deathI * L₀) :
    0 < Q q →
    IsPositiveEquilibrium q (q.clear / P q) (q.burst * q.deathI / q.clear * L₀)
      (fun a => C₀ * Real.exp (-q.deathI * a)) := by
  intro hQ
  have hσ : 0 < q.deathI := hq.deathI_pos
  have hσ' : q.deathI ≠ 0 := ne_of_gt hσ
  have hc : 0 < q.clear := hq.clear_pos
  have hc' : q.clear ≠ 0 := ne_of_gt hc
  have hP : 0 < P q := P_pos q hq
  have hP' : P q ≠ 0 := ne_of_gt hP
  have hD1 : 0 < q.capacity * (q.burst * q.deathI * q.betaV + q.clear * q.betaC) +
      q.clear * q.prolif := denomA_pos q hq
  have hD1' : q.capacity * (q.burst * q.deathI * q.betaV + q.clear * q.betaC) +
      q.clear * q.prolif ≠ 0 := ne_of_gt hD1
  have hden : 0 < P q * (q.capacity * (q.burst * q.deathI * q.betaV + q.clear * q.betaC) +
      q.clear * q.prolif) := mul_pos hP hD1
  have hden' : P q * (q.capacity * (q.burst * q.deathI * q.betaV + q.clear * q.betaC) +
      q.clear * q.prolif) ≠ 0 := ne_of_gt hden
  have hPdef : P q = q.burst * q.betaV + q.clear * q.betaC := rfl
  have hQdef : Q q = q.capacity * P q *
      (q.source * P q + q.clear * (q.prolif - q.deathU)) - q.clear ^ 2 * q.prolif := rfl
  have hL₀pos : 0 < L₀ := by rw [hL₀]; exact div_pos hQ hden
  have hC₀pos : 0 < C₀ := by rw [hC₀]; exact mul_pos hσ hL₀pos
  have hneg : -q.deathI < 0 := by linarith
  have hload : totalLoad (fun a => C₀ * Real.exp (-q.deathI * a)) = L₀ := by
    have h := totalLoad_of_expForm q C₀ (fun a => C₀ * Real.exp (-q.deathI * a)) hσ
      (fun a _ => rfl)
    rw [h, hC₀]
    exact mul_div_cancel_left₀ _ hσ'
  have hW : weightedLoad q (fun a => C₀ * Real.exp (-q.deathI * a)) = C₀ :=
    weightedLoad_of_expForm q hq C₀ _ (fun a _ => rfl)
  have hint1 : IntegrableOn (fun a => C₀ * Real.exp (-q.deathI * a)) (Set.Ioi 0)
      volume := Integrable.const_mul (integrableOn_exp_mul_Ioi hneg 0) C₀
  have hint2 : IntegrableOn (fun a => q.infectivity a * (C₀ * Real.exp (-q.deathI * a)))
      (Set.Ioi 0) volume := by
    have hFG : ∀ᵐ a ∂(volume : Measure ℝ), a ∈ Set.Ioi 0 → q.infectivity a *
        (C₀ * Real.exp (-q.deathI * a)) = (Set.Ioi q.eclipse).indicator
        (fun a => q.betaStar * C₀ * Real.exp (-q.deathI * a)) a :=
      aeEq_infectivity q C₀ _ (fun a _ => rfl)
    have hFGae : (fun a => q.infectivity a * (C₀ * Real.exp (-q.deathI * a))) =ᵐ[
        volume.restrict (Set.Ioi 0)] (Set.Ioi q.eclipse).indicator
        (fun a => q.betaStar * C₀ * Real.exp (-q.deathI * a)) :=
      (ae_restrict_iff' measurableSet_Ioi).mpr hFG
    have hH : IntegrableOn (fun a => q.betaStar * C₀ * Real.exp (-q.deathI * a))
        (Set.Ioi 0) volume :=
      Integrable.const_mul (integrableOn_exp_mul_Ioi hneg 0) _
    have hG : IntegrableOn ((Set.Ioi q.eclipse).indicator
        (fun a => q.betaStar * C₀ * Real.exp (-q.deathI * a))) (Set.Ioi 0) volume :=
      IntegrableOn.indicator hH measurableSet_Ioi
    exact (integrableOn_congr_fun_ae hFGae).mpr hG
  have hcont : ContinuousOn (fun a => C₀ * Real.exp (-q.deathI * a)) (Set.Ici 0) :=
    (Continuous.const_mul (Real.continuous_exp.comp
      (continuous_id.const_mul (-q.deathI))) C₀).continuousOn
  have hderiv : ∀ a : ℝ, 0 < a → HasDerivAt (fun a => C₀ * Real.exp (-q.deathI * a))
      (-q.deathI * (C₀ * Real.exp (-q.deathI * a))) a := by
    intro a _
    have hlin : HasDerivAt (fun a : ℝ => -q.deathI * a) (-q.deathI) a := by
      have h := (hasDerivAt_id a).const_mul (-q.deathI)
      rwa [mul_one] at h
    have he : HasDerivAt (fun a : ℝ => Real.exp (-q.deathI * a))
        (Real.exp (-q.deathI * a) * -q.deathI) a := hlin.exp
    have hmul := he.const_mul C₀
    have hval : C₀ * (Real.exp (-q.deathI * a) * -q.deathI) =
        -q.deathI * (C₀ * Real.exp (-q.deathI * a)) := by ring
    simpa only [hval] using hmul
  have hbound : (fun a => C₀ * Real.exp (-q.deathI * a)) 0 =
      q.betaV * (q.clear / P q) * (q.burst * q.deathI / q.clear * L₀) +
      q.betaC * (q.clear / P q) *
        weightedLoad q (fun a => C₀ * Real.exp (-q.deathI * a)) := by
    have hi0 : (fun a => C₀ * Real.exp (-q.deathI * a)) 0 = C₀ := by
      simp only [mul_zero, Real.exp_zero, mul_one]
    rw [hi0, hW, hC₀]
    field_simp
    rw [hPdef]
    ring
  have hVeq : q.burst * q.deathI *
      totalLoad (fun a => C₀ * Real.exp (-q.deathI * a)) -
      q.clear * (q.burst * q.deathI / q.clear * L₀) = 0 := by
    rw [hload]
    field_simp
    ring
  have hTeq : q.source - q.deathU * (q.clear / P q) +
      q.prolif * (q.clear / P q) * (1 - (q.clear / P q +
        totalLoad (fun a => C₀ * Real.exp (-q.deathI * a))) / q.capacity) -
      q.betaV * (q.clear / P q) * (q.burst * q.deathI / q.clear * L₀) -
      q.betaC * (q.clear / P q) *
        totalLoad (fun a => C₀ * Real.exp (-q.deathI * a)) = 0 := by
    have hK' : q.capacity ≠ 0 := ne_of_gt hq.capacity_pos
    rw [hload, hL₀]
    field_simp
    rw [hQdef, hPdef]
    ring
  refine ⟨?_, ?_, ?_, ?_, hint1, hint2, hcont, hderiv, hbound, hTeq, hVeq⟩
  · exact div_pos hc hP
  · exact mul_pos (div_pos (mul_pos hq.burst_pos hσ) hc) hL₀pos
  · intro a _
    exact mul_nonneg hC₀pos.le (Real.exp_pos _).le
  · rw [hload]
    exact hL₀pos

/-- `WantedExt.Biology.InfectionAgeHIVEquilibriumWanted.exists_of_Q_pos`.
A positive equilibrium exists when `Q > 0`. -/
private theorem exists_of_Q_pos (q : Params) (hq : q.Admissible) (hQ : Q q > 0) :
    ∃ T V i, IsPositiveEquilibrium q T V i :=
  ⟨_, _, _, mkPosEq q hq _ _ rfl rfl hQ⟩

/-- **Positive equilibrium of the infection-age HIV model.** With `P = N β₁ + c β₂` and
`Q = K P (Λ P + c (r - μ)) - c² r`, there is a positive equilibrium if and only if
`Q > 0`; it is then unique, with `T̄ = c / P`,
`∫ ī = Q / (P (K (N σ β₁ + c β₂) + c r))`, `V̄ = N σ / c · ∫ ī`, and
`ī(a) = C e^{-σa}` for some `C > 0`. Since `P` does not involve `τ`, `T̄` is
independent of the eclipse period. Uniqueness of the age profile is on the physical age
domain `[0, ∞)`; the profile is unconstrained at negative ages. The `L¹` and continuity
hypotheses supply the source's `i₀ ∈ L¹₊` regularity for the steady profile.

Sources: X. Zhang, Z. Liu, "Bifurcation Analysis of an Age Structured HIV Infection Model
with Both Virus-to-Cell and Cell-to-Cell Transmissions", Int. J. Bifurcation Chaos 28
(2018), 1850109, https://doi.org/10.1142/s0218127418501092; arXiv:1711.02739, Section 1
(model and Assumption 1.1), Section 2.1 (rescaling) and Section 2.2 (existence of
equilibria), https://doi.org/10.48550/arXiv.1711.02739. -/
public theorem exists_unique_positive_equilibrium_iff_Q_pos (q : Params)
    (hq : q.Admissible) :
    ((∃ T V i, IsPositiveEquilibrium q T V i) ↔ Q q > 0) ∧
    (∀ T V i, IsPositiveEquilibrium q T V i →
      T = q.clear / P q ∧
      totalLoad i = Q q / (P q * (q.capacity *
        (q.burst * q.deathI * q.betaV + q.clear * q.betaC) + q.clear * q.prolif)) ∧
      V = q.burst * q.deathI / q.clear * totalLoad i ∧
      ∃ C : ℝ, 0 < C ∧ ∀ a, 0 ≤ a → i a = C * Real.exp (-q.deathI * a)) ∧
    ∀ T₁ V₁ i₁ T₂ V₂ i₂, IsPositiveEquilibrium q T₁ V₁ i₁ →
      IsPositiveEquilibrium q T₂ V₂ i₂ → T₁ = T₂ ∧ V₁ = V₂ ∧ Set.EqOn i₁ i₂ (Set.Ici 0)
    := by
  have hvals : ∀ T V i, IsPositiveEquilibrium q T V i →
      T = q.clear / P q ∧
      totalLoad i = Q q / (P q * (q.capacity *
        (q.burst * q.deathI * q.betaV + q.clear * q.betaC) + q.clear * q.prolif)) ∧
      V = q.burst * q.deathI / q.clear * totalLoad i ∧
      ∃ C : ℝ, 0 < C ∧ ∀ a, 0 ≤ a → i a = C * Real.exp (-q.deathI * a) :=
    fun T V i h => values_of_posEq q hq T V i h
  refine ⟨?_, hvals, ?_⟩
  · constructor
    · rintro ⟨T, V, i, h⟩
      obtain ⟨-, hLform, -, -⟩ := hvals T V i h
      obtain ⟨-, -, -, hL, -⟩ := h
      have hden : 0 < P q * (q.capacity *
          (q.burst * q.deathI * q.betaV + q.clear * q.betaC) + q.clear * q.prolif) :=
        mul_pos (P_pos q hq) (denomA_pos q hq)
      have hQeq : Q q = Q q / (P q * (q.capacity *
          (q.burst * q.deathI * q.betaV + q.clear * q.betaC) + q.clear * q.prolif)) *
          (P q * (q.capacity * (q.burst * q.deathI * q.betaV + q.clear * q.betaC) +
            q.clear * q.prolif)) :=
        (div_mul_cancel₀ _ (ne_of_gt hden)).symm
      rw [hLform] at hL
      rw [hQeq]
      exact mul_pos hL hden
    · intro hQ
      exact exists_of_Q_pos q hq hQ
  · intro T₁ V₁ i₁ T₂ V₂ i₂ h₁ h₂
    obtain ⟨hT₁, hL₁, hV₁, C₁, -, hC₁form⟩ := hvals T₁ V₁ i₁ h₁
    obtain ⟨hT₂, hL₂, hV₂, C₂, -, hC₂form⟩ := hvals T₂ V₂ i₂ h₂
    have hCeq : C₁ = C₂ := by
      have hσ : 0 < q.deathI := hq.deathI_pos
      have hσ' : q.deathI ≠ 0 := ne_of_gt hσ
      have e1 : C₁ = q.deathI * totalLoad i₁ := by
        have hLL : totalLoad i₁ = C₁ / q.deathI :=
          totalLoad_of_expForm q C₁ i₁ hσ (fun a ha => hC₁form a ha)
        rw [hLL]
        field_simp
      have e2 : C₂ = q.deathI * totalLoad i₂ := by
        have hLL : totalLoad i₂ = C₂ / q.deathI :=
          totalLoad_of_expForm q C₂ i₂ hσ (fun a ha => hC₂form a ha)
        rw [hLL]
        field_simp
      rw [e1, e2, hL₁, hL₂]
    refine ⟨?_, ?_, ?_⟩
    · rw [hT₁, hT₂]
    · rw [hV₁, hV₂, hL₁, hL₂]
    · intro a ha
      have ha' : 0 ≤ a := Set.mem_Ici.mp ha
      rw [hC₁form a ha', hC₂form a ha', hCeq]

end WantedExt.Biology.InfectionAgeHIVEquilibriumWanted
