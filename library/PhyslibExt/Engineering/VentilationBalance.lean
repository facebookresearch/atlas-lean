/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.ODE.ConstantInputRelaxation
import Mathlib.Tactic.FieldSimp

/-!
# Well-mixed ventilation balance

## i. Overview

A well-mixed room of constant volume `V` with volumetric flow `Q`,
outdoor concentration `c_out`, constant indoor source `G`, and no
reactive sink is a one-compartment balance: with the canonical
compartment `amount` from
`MathlibExt.Analysis.ODE.ConstantInputRelaxation`, the indoor
concentration at time `t` from initial concentration `c0` is
`amount (Q / V) ((Q * c_out + G) / V) c0 t`. Its
equilibrium is `c_out + G / Q` (meaningful for `Q > 0`).
Concentrations are mass per volume in one consistent unit; a ppm
figure is not a mass concentration and must be converted with the
gas density first (see the companion tests). This module
transports the compartment explicit solution, balance, envelope,
sign, and limit facts under that parameter mapping; it proves no
new ODE solution and states no health threshold, reactive sink,
or variable-volume model.

## ii. Key results

- `Engineering.VentilationBalance.ventilationConcentration`: the
  well-mixed concentration as a compartment amount.
- `Engineering.VentilationBalance.steadyAmount_eq_ventilationEquilibrium`:
  for `V > 0` and `Q > 0`, the compartment steady amount at the
  mapped parameters is the ventilation equilibrium.
- `Engineering.VentilationBalance.ventilationConcentration_eq_explicit` and
  `ventilationConcentration_hasDerivAt`: the exponential profile for
  `V > 0` and `Q > 0`, and the CSTR-form balance
  `c' = (Q / V) (c_out - c) + G / V` for `V ≠ 0`.
- `Engineering.VentilationBalance.ventilationConcentration_le_equilibrium`,
  `ventilationConcentration_ge_equilibrium`, and
  `ventilationConcentration_tendsto_equilibrium`: for `V > 0` and `Q > 0`,
  if `c0` is at or below (respectively, at or above) equilibrium, so
  is the concentration at every time. In either case it tends to
  equilibrium as time tends to infinity.
- `Engineering.VentilationBalance.ventilationConcentration_nonneg`:
  for `V > 0` and nonnegative `Q`, `c_out`, `G`, `c0`, and `t`, the
  concentration is nonnegative.

## iii. Table of contents

- A. Ventilation equilibrium
- B. Ventilation concentration from the canonical amount

## iv. References

- `MathlibExt.Analysis.ODE.ConstantInputRelaxation` for the
  compartment amount, steady amount, explicit formula, envelope,
  and limit facts.
- `PhyslibExt.EarthScience.Reactors` for the CSTR balance whose
  zero-reaction form this matches.
- Standard well-mixed ventilation balance: `V c' = Q (c_out - c) + G`.
-/

@[expose] public section

open Real Filter Topology
open MathlibExt.Biology.Biophysics.CompartmentKinetics

namespace Engineering.VentilationBalance

/-! ## A. Ventilation equilibrium -/

/-- Well-mixed ventilation equilibrium concentration for outdoor
concentration `c_out`, constant indoor source strength `G` (mass per
time), and volumetric flow `Q`: `c_out + G / Q`. Concentrations are
in one consistent unit (mass per volume); a ppm figure must be
converted before it is used here. -/
noncomputable def ventilationEquilibrium (Q c_out G : ℝ) : ℝ :=
  c_out + G / Q

private lemma equilibrium_bridge {V Q : ℝ} (hV : 0 < V) (hQ : 0 < Q)
    (c_out G : ℝ) :
    ((Q * c_out + G) / V) / (Q / V) = ventilationEquilibrium Q c_out G := by
  have hV' : V ≠ 0 := ne_of_gt hV
  have hQ' : Q ≠ 0 := ne_of_gt hQ
  unfold ventilationEquilibrium
  field_simp

/-- With positive flow and no indoor source, the equilibrium
is the outdoor concentration. (At zero flow every constant
concentration is an equilibrium of the balance, so the
positive-flow domain is part of the claim.) -/
theorem ventilationEquilibrium_zero_source {Q : ℝ} (_hQ : 0 < Q)
    (c_out : ℝ) :
    ventilationEquilibrium Q c_out 0 = c_out := by
  simp [ventilationEquilibrium]

/-! ## B. Ventilation concentration from the canonical amount -/

/-- Well-mixed ventilation concentration: the canonical
one-compartment amount at exchange rate `Q / V` and input rate
`(Q * c_out + G) / V`. -/
noncomputable def ventilationConcentration (V Q c_out G c0 t : ℝ) : ℝ :=
  amount (Q / V) ((Q * c_out + G) / V) c0 t


/-- The compartment steady amount at the mapped parameters is
the ventilation equilibrium. -/
theorem steadyAmount_eq_ventilationEquilibrium {V Q : ℝ}
    (hV : 0 < V) (hQ : 0 < Q) (c_out G : ℝ) :
    steadyAmount (Q / V) ((Q * c_out + G) / V)
      = ventilationEquilibrium Q c_out G :=
  equilibrium_bridge hV hQ c_out G

/-- Explicit exponential form: the concentration is the
equilibrium plus the initial excess decayed at rate `Q / V`. -/
theorem ventilationConcentration_eq_explicit {V Q : ℝ}
    (hV : 0 < V) (hQ : 0 < Q) (c_out G c0 t : ℝ) :
    ventilationConcentration V Q c_out G c0 t
      = ventilationEquilibrium Q c_out G
        + (c0 - ventilationEquilibrium Q c_out G)
          * Real.exp (-(Q / V) * t) := by
  rw [ventilationConcentration, amount_eq_of_ne_zero (div_ne_zero hQ.ne' hV.ne'),
    equilibrium_bridge hV hQ c_out G]

/-- The ventilation balance in CSTR form: the rate of change is
the flow term `(Q / V) * (c_out - c)` plus the indoor source
term `G / V`. -/
theorem ventilationConcentration_hasDerivAt {V : ℝ} (hV : V ≠ 0)
    (Q c_out G c0 t : ℝ) :
    HasDerivAt (ventilationConcentration V Q c_out G c0)
      ((Q / V) * (c_out - ventilationConcentration V Q c_out G c0 t)
        + G / V) t := by
  unfold ventilationConcentration
  refine (hasDerivAt_amount (Q / V) ((Q * c_out + G) / V) c0 t).congr_deriv ?_
  field_simp
  ring

/-- Initial value of the ventilation concentration. -/
theorem ventilationConcentration_zero (V Q c_out G c0 : ℝ) :
    ventilationConcentration V Q c_out G c0 0 = c0 :=
  amount_zero (Q / V) ((Q * c_out + G) / V) c0

/-- Starting at the equilibrium keeps the concentration at the
equilibrium. -/
theorem ventilationConcentration_at_equilibrium {V Q : ℝ}
    (hV : 0 < V) (hQ : 0 < Q) (c_out G t : ℝ) :
    ventilationConcentration V Q c_out G
        (ventilationEquilibrium Q c_out G) t
      = ventilationEquilibrium Q c_out G := by
  simp [ventilationConcentration_eq_explicit hV hQ]

/-- Starting below the equilibrium stays below it. -/
theorem ventilationConcentration_le_equilibrium
    {V Q c_out G c0 : ℝ} (hV : 0 < V) (hQ : 0 < Q)
    (h : c0 ≤ ventilationEquilibrium Q c_out G) (t : ℝ) :
    ventilationConcentration V Q c_out G c0 t
      ≤ ventilationEquilibrium Q c_out G := by
  rw [← steadyAmount_eq_ventilationEquilibrium hV hQ c_out G] at h ⊢
  exact amount_le_steadyAmount (div_pos hQ hV) h t

/-- Starting above the equilibrium stays above it. -/
theorem ventilationConcentration_ge_equilibrium
    {V Q c_out G c0 : ℝ} (hV : 0 < V) (hQ : 0 < Q)
    (h : ventilationEquilibrium Q c_out G ≤ c0) (t : ℝ) :
    ventilationEquilibrium Q c_out G
      ≤ ventilationConcentration V Q c_out G c0 t := by
  rw [← steadyAmount_eq_ventilationEquilibrium hV hQ c_out G] at h ⊢
  exact steadyAmount_le_amount (div_pos hQ hV) h t

/-- Nonnegative data give a nonnegative concentration for
nonnegative times. -/
theorem ventilationConcentration_nonneg {V Q c_out G c0 t : ℝ}
    (hV : 0 < V) (hQ : 0 ≤ Q) (hc : 0 ≤ c_out) (hG : 0 ≤ G)
    (hc0 : 0 ≤ c0) (ht : 0 ≤ t) :
    0 ≤ ventilationConcentration V Q c_out G c0 t :=
  amount_nonneg (div_nonneg hQ hV.le)
    (div_nonneg (add_nonneg (mul_nonneg hQ hc) hG) hV.le) hc0 ht

/-- The concentration tends to the equilibrium. -/
theorem ventilationConcentration_tendsto_equilibrium {V Q : ℝ}
    (hV : 0 < V) (hQ : 0 < Q) (c_out G c0 : ℝ) :
    Tendsto (ventilationConcentration V Q c_out G c0) atTop
      (𝓝 (ventilationEquilibrium Q c_out G)) := by
  rw [← steadyAmount_eq_ventilationEquilibrium hV hQ c_out G]
  exact tendsto_amount (div_pos hQ hV) ((Q * c_out + G) / V) c0

end Engineering.VentilationBalance
