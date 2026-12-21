/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import PhyslibExt.Circuits.LinearMNAStamping
public import PhyslibExt.Circuits.TheveninNortonPort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite voltmeter loading of a voltage divider

## i. Overview

`PhyslibExt.Physics.voltmeter_loading` derives the midpoint current balance from the
constant branch equations and applies the existing resistive-load one-port theorem.
For a positive supply voltage and three positive resistances, it gives the unloaded
Thevenin parameters, the measured voltage, the fractional loss and strict loading.

## Main results

- `PhyslibExt.Physics.voltmeter_loading`: the divider formulas and
  `0 < Vₘ < V₀` for a finite positive meter resistance.

## ii. References

Tony R. Kuphaldt, *Lessons in Electric Circuits*, vol. I, ch. 8,
[*Voltmeter Impact on Measured Circuit*][kuphaldt], “Voltage Divider Circuit” and
“Measured Voltage Divider”.

[kuphaldt]: https://www.allaboutcircuits.com/textbook/direct-current/chpt-8/voltmeter-impact-measured-circuit/
-/

@[expose] public section

namespace WantedExt.Physics

open PhyslibExt.Circuits.LinearMNAStamping PhyslibExt.Circuits.TheveninNortonPort

/-- A finite positive meter resistance loads an ideal DC voltage divider. All voltages and
resistances are real numbers in consistent units, with `E, R₁, R₂, Rₘ > 0`.
Nodes `0, 1, 2` are ground, the upper terminal and the midpoint. The tail-positive incidence
matrix has branches from upper terminal to midpoint (`R₁`), midpoint to ground (`R₂`), midpoint
to ground (`Rₘ`) and upper terminal to ground (the ideal source of voltage `E`). There are no
capacitors, inductors or external current injections; the branch quantities are constant in time.

For port conductance `K = 1 / R₁ + 1 / R₂` and effective injection `E / R₁`, the existing
Thevenin parameters give unloaded voltage `V₀ = E * R₂ / (R₁ + R₂)` and resistance
`Rₜ = R₁ * R₂ / (R₁ + R₂)`. The measured midpoint voltage obeys current balance and equals
`V₀ * Rₘ / (Rₜ + Rₘ)`, equivalently the expanded loaded-voltage formula below. Its fractional
loss is `Rₜ / (Rₜ + Rₘ)`, with a positive unloaded voltage and `0 < Vₘ < V₀`.
The load current is directed out of the port, as in `onePort_resistiveLoad`.

In the source's example, `E = 24`, `R₁ = R₂ = 250` and `Rₘ = 10` (resistances in megohms)
give `V₀ = 12`, `Rₜ = 125` and `Vₘ = 8 / 9` volts.

Source: Tony R. Kuphaldt, *Lessons in Electric Circuits*, vol. I, ch. 8,
[*Voltmeter Impact on Measured Circuit*][kuphaldt], “Voltage Divider Circuit” and
“Measured Voltage Divider”.

[kuphaldt]: https://www.allaboutcircuits.com/textbook/direct-current/chpt-8/voltmeter-impact-measured-circuit/ -/
public theorem voltmeter_loading (E R₁ R₂ Rₘ : ℝ)
    (hE : 0 < E) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hRₘ : 0 < Rₘ)
    (v : Fin 3 → ℝ) (vb iB : Fin 4 → ℝ) :
    let B : Matrix (Fin 3) (Fin 4) ℝ :=
      !![0, -1, -1, -1; 1, 0, 0, 1; -1, 1, 1, 0]
    let K := 1 / R₁ + 1 / R₂
    let V₀ := theveninVoltage K (E / R₁)
    let Rₜ := theveninResistance K
    ∀ (hbranch : satisfiesBranchEquations B {0, 1, 2} ∅ ∅ {3}
      ![R₁, R₂, Rₘ, 0] 0 0 ![0, 0, 0, E] 0 (fun _ => 0)
      (fun _ => v) (fun _ => vb) (fun _ => iB)),
      let Vₘ := v 2
      V₀ = E * R₂ / (R₁ + R₂) ∧
      Rₜ = R₁ * R₂ / (R₁ + R₂) ∧
      (E - Vₘ) / R₁ = Vₘ / R₂ + Vₘ / Rₘ ∧
      Vₘ = V₀ * Rₘ / (Rₜ + Rₘ) ∧
      Vₘ = E * R₂ * Rₘ / (R₁ * R₂ + R₁ * Rₘ + R₂ * Rₘ) ∧
      (V₀ - Vₘ) / V₀ = Rₜ / (Rₜ + Rₘ) ∧
      0 < V₀ ∧ 0 < Vₘ ∧ Vₘ < V₀
    := by
  dsimp only
  intro hbranch
  let K := 1 / R₁ + 1 / R₂
  let V₀ := theveninVoltage K (E / R₁)
  let Rₜ := theveninResistance K
  change V₀ = E * R₂ / (R₁ + R₂) ∧
    Rₜ = R₁ * R₂ / (R₁ + R₂) ∧
    (E - v 2) / R₁ = v 2 / R₂ + v 2 / Rₘ ∧
    v 2 = V₀ * Rₘ / (Rₜ + Rₘ) ∧
    v 2 = E * R₂ * Rₘ / (R₁ * R₂ + R₁ * Rₘ + R₂ * Rₘ) ∧
    (V₀ - v 2) / V₀ = Rₜ / (Rₜ + Rₘ) ∧
    0 < V₀ ∧ 0 < v 2 ∧ v 2 < V₀
  rcases hbranch with ⟨hg, hvb, hi, hR, _, _, hS⟩
  have hg0 := hg 0
  have hvb0 : vb 0 = v 1 - v 2 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hg0, sub_eq_add_neg]
      using congrFun (hvb 0) 0
  have hvb1 : vb 1 = v 2 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hg0]
      using congrFun (hvb 0) 1
  have hvb2 : vb 2 = v 2 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hg0]
      using congrFun (hvb 0) 2
  have hvb3 : vb 3 = v 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hg0]
      using congrFun (hvb 0) 3
  have hs : vb 3 = E := by simpa using hS 0 3 (by simp)
  have hv1 : v 1 = E := hvb3.symm.trans hs
  have hr0 : E - v 2 = R₁ * iB 0 := by
    simpa [hvb0, hv1] using hR 0 0 (by simp)
  have hr1 : v 2 = R₂ * iB 1 := by
    simpa [hvb1] using hR 0 1 (by simp)
  have hr2 : v 2 = Rₘ * iB 2 := by
    simpa [hvb2] using hR 0 2 (by simp)
  have hi0 : iB 0 = (E - v 2) / R₁ := by
    apply (eq_div_iff (ne_of_gt hR₁)).mpr
    nlinarith [hr0]
  have hi1 : iB 1 = v 2 / R₂ := by
    apply (eq_div_iff (ne_of_gt hR₂)).mpr
    nlinarith [hr1]
  have hi2 : iB 2 = v 2 / Rₘ := by
    apply (eq_div_iff (ne_of_gt hRₘ)).mpr
    nlinarith [hr2]
  have hnode : -iB 0 + iB 1 + iB 2 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, add_assoc]
      using congrFun (hi 0) 2
  have hkcl : (E - v 2) / R₁ = v 2 / R₂ + v 2 / Rₘ := by
    rw [hi0, hi1, hi2] at hnode
    linarith
  have hK : 0 < K := add_pos (one_div_pos.mpr hR₁) (one_div_pos.mpr hR₂)
  have hlaw : K * v 2 = E / R₁ - iB 2 := by
    rw [sub_div] at hkcl
    rw [hi2]
    calc
      K * v 2 = v 2 / R₁ + v 2 / R₂ := by dsimp [K]; ring
      _ = E / R₁ - v 2 / Rₘ := by linarith [hkcl]
  have hloaded : v 2 = V₀ * Rₘ / (Rₜ + Rₘ) :=
    (onePort_resistiveLoad K (E / R₁) Rₘ (v 2) (iB 2) hK hRₘ.le hlaw hr2).1
  have hsum : 0 < R₁ + R₂ := add_pos hR₁ hR₂
  have hV₀ : V₀ = E * R₂ / (R₁ + R₂) := by
    dsimp [V₀, K, theveninVoltage]
    field_simp; ring
  have hRₜ : Rₜ = R₁ * R₂ / (R₁ + R₂) := by
    dsimp [Rₜ, K, theveninResistance]
    field_simp; ring
  have hRₜpos : 0 < Rₜ := theveninResistance_pos K hK
  have hden : 0 < Rₜ + Rₘ := add_pos hRₜpos hRₘ
  have hV₀pos : 0 < V₀ := by
    rw [hV₀]
    exact div_pos (mul_pos hE hR₂) hsum
  have hexpden : 0 < R₁ * R₂ + R₁ * Rₘ + R₂ * Rₘ :=
    add_pos (add_pos (mul_pos hR₁ hR₂) (mul_pos hR₁ hRₘ)) (mul_pos hR₂ hRₘ)
  have hexpanded : v 2 = E * R₂ * Rₘ / (R₁ * R₂ + R₁ * Rₘ + R₂ * Rₘ) := by
    rw [hloaded, hV₀, hRₜ]
    field_simp; ring
  have herror : (V₀ - v 2) / V₀ = Rₜ / (Rₜ + Rₘ) := by
    rw [hloaded]
    field_simp; ring
  have hVₘpos : 0 < v 2 := by
    rw [hloaded]
    exact div_pos (mul_pos hV₀pos hRₘ) hden
  have hlt : v 2 < V₀ := by
    rw [hloaded]
    apply (div_lt_iff₀ hden).mpr
    nlinarith [mul_pos hV₀pos hRₜpos]
  exact ⟨hV₀, hRₜ, hkcl, hloaded, hexpanded, herror, hV₀pos, hVₘpos, hlt⟩

end WantedExt.Physics

namespace PhyslibExt.Physics

export WantedExt.Physics (voltmeter_loading)

end PhyslibExt.Physics
