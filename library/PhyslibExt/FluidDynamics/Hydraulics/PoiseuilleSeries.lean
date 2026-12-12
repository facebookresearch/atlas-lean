/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.FluidDynamics.LaminarFlowPorts
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Pump power in a series of Poiseuille pipes

For incompressible laminar Poiseuille flow through a series of uniform horizontal circular tubes,
the common signed flow times the total pressure drop is the square of that flow times the sum
of the hydraulic resistances.

## i. Overview

On each tube the axial coordinate increases from the inlet at zero to the outlet at its length.
A positive signed flow points along this coordinate. The inlet-minus-outlet drop is the pressure
rise a pump must supply, not outlet minus inlet. We use the disk-integrated flow and the axial
pressure of the cylindrical Poiseuille profile, allowing either sign of the driving gradient.
Matching pressures and flow at junctions is a one-dimensional series model; it does not assert
a global velocity field across changes of radius or model entrance losses.

## ii. Key results

The single-tube resistance law connects the actual pressure field to the integrated rate. The
junction construction then gives the series drop, the pump power, and the unique common flow
for a specified drop on a nonempty chain. An empty chain consumes no power at any flow.

## iii. Table of contents

- A. A cylindrical tube
- B. Junction pressures and end-to-end drop
- C. Pump power and prescribed drop

## iv. References

- W. Moebs, S. J. Ling and J. Sanny, *University Physics Volume 1*, §14.7, equations 14.18–14.19
  (Poiseuille resistance and flow). The finite-series and power results are deductions.
-/

@[expose] public section

namespace FluidDynamics.Hydraulics.PoiseuilleSeries

open FlowCoordinateBernoulli

/-! ## A. A cylindrical tube -/

/-- A uniform horizontal tube carrying a fluid of positive viscosity, with strictly positive
length and radius. The parameters may vary from one tube to the next. -/
structure Tube where
  /-- Dynamic viscosity of the fluid. -/
  viscosity : ℝ
  /-- Distance along the tube from inlet to outlet. -/
  length : ℝ
  /-- Radius of the circular cross-section. -/
  radius : ℝ
  /-- The dynamic viscosity is strictly positive. -/
  viscosity_pos : 0 < viscosity
  /-- The length is strictly positive. -/
  length_pos : 0 < length
  /-- The radius is strictly positive. -/
  radius_pos : 0 < radius

/-- Hydraulic resistance of the tube, `8 μ L / (π r⁴)`. -/
noncomputable def Tube.resistance (t : Tube) : ℝ :=
  8 * t.viscosity * t.length / (Real.pi * t.radius ^ 4)

lemma Tube.resistance_pos (t : Tube) : 0 < t.resistance :=
  div_pos (mul_pos (mul_pos (by norm_num) t.viscosity_pos) t.length_pos)
    (mul_pos Real.pi_pos (pow_pos t.radius_pos _))

-- The two transverse positions do not affect pressure; only the axial separation matters.
lemma Tube.pressure_drop_eq_resistance_mul_flowRate (t : Tube) (p₀ G z : ℝ) (x y : Space)
    (hxy : y 2 - x 2 = t.length) :
    pipePoiseuillePressure p₀ G x - pipePoiseuillePressure p₀ G y =
      t.resistance * pipeFlowRate G t.viscosity t.radius z := by
  rw [pipeFlowRate_eq t.viscosity_pos t.radius_pos]
  change (p₀ - G * x 2) - (p₀ - G * y 2) = _
  rw [Tube.resistance, ← hxy]
  field_simp [Real.pi_ne_zero, t.viscosity_pos.ne', t.radius_pos.ne']
  ring

/-- The signed pressure-drop rate required for the given volumetric flow (per unit length,
not the pressure drop across the whole tube). -/
noncomputable def Tube.gradient (t : Tube) (Q : ℝ) : ℝ :=
  8 * t.viscosity * Q / (Real.pi * t.radius ^ 4)

lemma Tube.flowRate_gradient (t : Tube) (Q z : ℝ) :
    pipeFlowRate (t.gradient Q) t.viscosity t.radius z = Q := by
  rw [pipeFlowRate_eq t.viscosity_pos t.radius_pos, Tube.gradient]
  field_simp [Real.pi_ne_zero, t.viscosity_pos.ne', t.radius_pos.ne']

/-- Inlet pressure minus outlet pressure for the profile carrying `Q`, measured on the axis.
Both pressures use the same arbitrary gauge, here set to zero. -/
noncomputable def Tube.drop (t : Tube) (Q : ℝ) : ℝ :=
  pipePoiseuillePressure 0 (t.gradient Q) (crossSectionPoint 0 0) -
    pipePoiseuillePressure 0 (t.gradient Q) (crossSectionPoint t.length 0)

lemma Tube.drop_eq (t : Tube) (Q : ℝ) : t.drop Q = t.resistance * Q := by
  have h := t.pressure_drop_eq_resistance_mul_flowRate 0 (t.gradient Q) 0
    (crossSectionPoint 0 0) (crossSectionPoint t.length 0) (by simp [crossSectionPoint])
  rwa [t.flowRate_gradient] at h

lemma Tube.drop_neg (t : Tube) (Q : ℝ) : t.drop (-Q) = -t.drop Q := by
  simp only [Tube.drop_eq, mul_neg]

/-! ## B. Junction pressures and end-to-end drop -/

/-- Pressure at junction `j` of `n` successive tubes, starting at `p₀` and subtracting the
physical pressure drops of the first `j` tubes carrying the common signed flow `Q`. -/
noncomputable def junctionPressure {n : ℕ} (t : Fin n → Tube) (p₀ Q : ℝ) (j : Fin (n + 1)) : ℝ :=
  p₀ - Fin.partialSum (fun i => (t i).drop Q) j

@[simp] lemma junctionPressure_zero {n : ℕ} (t : Fin n → Tube) (p₀ Q : ℝ) :
    junctionPressure t p₀ Q 0 = p₀ := by simp [junctionPressure]

lemma junctionPressure_step {n : ℕ} (t : Fin n → Tube) (p₀ Q : ℝ) (i : Fin n) :
    junctionPressure t p₀ Q i.castSucc - junctionPressure t p₀ Q i.succ = (t i).drop Q := by
  simp only [junctionPressure, Fin.partialSum_succ]
  ring

-- Using the pressure at the preceding junction as the gauge of the actual axial field
-- gives the following junction's pressure on the outlet face.
lemma junctionPressure_outlet {n : ℕ} (t : Fin n → Tube) (p₀ Q : ℝ) (i : Fin n) (q : ℝ × ℝ) :
    pipePoiseuillePressure (junctionPressure t p₀ Q i.castSucc) ((t i).gradient Q)
      (crossSectionPoint (t i).length q) = junctionPressure t p₀ Q i.succ := by
  have h := junctionPressure_step t p₀ Q i
  simpa [Tube.drop, pipePoiseuillePressure, crossSectionPoint, sub_eq_iff_eq_add] using
    sub_eq_iff_eq_add'.mp h

-- The total is independent of the pressure gauge and of how the junction pressures were obtained.
lemma end_drop_of_local_drops {n : ℕ} (t : Fin n → Tube) (Q : ℝ) (p : Fin (n + 1) → ℝ)
    (h : ∀ i : Fin n, p i.castSucc - p i.succ = (t i).drop Q) :
    p 0 - p (Fin.last n) = Q * ∑ i, (t i).resistance := by
  cases n with
  | zero => simp
  | succ n =>
    have ht := Fin.sum_Iic_sub (Fin.last n) (fun i => -p i)
    rw [show Finset.Iic (Fin.last n) = Finset.univ from Finset.Iic_top] at ht
    simp only [neg_sub_neg, Fin.succ_last] at ht
    rw [← ht, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [h i, Tube.drop_eq, mul_comm]

/-- Inlet minus terminal pressure of the chain, with inlet gauge `p₀`. -/
noncomputable def seriesDrop {n : ℕ} (t : Fin n → Tube) (p₀ Q : ℝ) : ℝ :=
  p₀ - junctionPressure t p₀ Q (Fin.last n)

lemma seriesDrop_eq {n : ℕ} (t : Fin n → Tube) (p₀ Q : ℝ) :
    seriesDrop t p₀ Q = Q * ∑ i, (t i).resistance := by
  simpa only [seriesDrop, junctionPressure_zero] using
    end_drop_of_local_drops t Q (junctionPressure t p₀ Q) (junctionPressure_step t p₀ Q)

/-! ## C. Pump power and prescribed drop -/

/-- Hydraulic power required to restore the signed drop of the chain, before any pump losses. -/
noncomputable def pumpPower {n : ℕ} (t : Fin n → Tube) (p₀ Q : ℝ) : ℝ :=
  Q * seriesDrop t p₀ Q

lemma pumpPower_eq {n : ℕ} (t : Fin n → Tube) (p₀ Q : ℝ) :
    pumpPower t p₀ Q = Q ^ 2 * ∑ i, (t i).resistance := by
  rw [pumpPower, seriesDrop_eq, sq, mul_assoc]

private lemma sum_resistance_pos {n : ℕ} (t : Fin (n + 1) → Tube) :
    0 < ∑ i, (t i).resistance :=
  Finset.sum_pos (fun i _ => (t i).resistance_pos) Finset.univ_nonempty

lemma pumpPower_eq_zero_iff {n : ℕ} (t : Fin n → Tube) (p₀ Q : ℝ) :
    pumpPower t p₀ Q = 0 ↔ Q = 0 ∨ n = 0 := by
  cases n with
  | zero => simp [pumpPower_eq]
  | succ n => simp [pumpPower_eq, (sum_resistance_pos t).ne']

-- This equivalence gives both the yielding flow and uniqueness, not just a necessary condition.
lemma seriesDrop_eq_iff {n : ℕ} (t : Fin (n + 1) → Tube) (p₀ Q Δp : ℝ) :
    seriesDrop t p₀ Q = Δp ↔ Q = Δp / ∑ i, (t i).resistance := by
  rw [seriesDrop_eq, eq_div_iff (sum_resistance_pos t).ne']

/-- **Poiseuille series law and pump power.** Consider a finite series of uniform horizontal
circular tubes, each obeying the incompressible laminar Poiseuille law. With positive viscosity,
length and radius in each tube and common signed flow `Q`, the inlet-minus-outlet drop is `Q ∑ Rᵢ`,
with `Rᵢ = 8 μᵢ Lᵢ / (π rᵢ⁴)`. The hydraulic power is `Q² ∑ Rᵢ`: it is nonnegative and vanishes
exactly at zero flow or for an empty series. Reversing the flow reverses the drop and leaves
the power unchanged. A single tube is the case `n = 1`. -/
theorem poiseuille_series_pump_power {n : ℕ} (t : Fin n → Tube) (p₀ Q : ℝ) :
    seriesDrop t p₀ Q = Q * ∑ i, (t i).resistance ∧
    pumpPower t p₀ Q = Q ^ 2 * ∑ i, (t i).resistance ∧
    0 ≤ pumpPower t p₀ Q ∧ (pumpPower t p₀ Q = 0 ↔ Q = 0 ∨ n = 0) ∧
    seriesDrop t p₀ (-Q) = -seriesDrop t p₀ Q ∧ pumpPower t p₀ (-Q) = pumpPower t p₀ Q := by
  refine ⟨seriesDrop_eq .., pumpPower_eq .., ?_, pumpPower_eq_zero_iff .., ?_, ?_⟩
  · rw [pumpPower_eq]
    exact mul_nonneg (sq_nonneg Q) (Finset.sum_nonneg fun i _ => (t i).resistance_pos.le)
  · simp only [seriesDrop_eq, neg_mul]
  · simp only [pumpPower_eq, neg_sq]

end FluidDynamics.Hydraulics.PoiseuilleSeries
