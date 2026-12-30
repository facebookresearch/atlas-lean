/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Circuits.LinearMNAStamping
import MathlibExt.Combinatorics.Graph.ArcNetworkLaplacian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Wheatstone bridge with an oriented open-circuit reading

Leg currents, midpoint potentials and the oriented output voltage of the unloaded bridge.

## i. Overview

An unloaded Wheatstone bridge compares the midpoints of two voltage dividers
driven by one ideal DC source. The main result,
`WantedExt.Physics.wheatstoneBridge_outputVoltage`, says that with positive
ohmic arms `A`, `B`, `C`, `D` and a source of arbitrary real voltage `E`, the
two leg currents are `E / (A + B)` and `E / (C + D)`, the midpoint potentials
are the drops `E * B / (A + B)` and `E * D / (C + D)` across the bottom arms,
and the ordered left-minus-right reading is
`E * (B / (A + B) - D / (C + D))`; exchanging the detector terminals negates
the reading, and four equal arms give midpoint potentials `E / 2` with zero
output.

Both legs (left `A` then `B`, right `C` then `D`) and the source are oriented
from the top rail to the grounded bottom rail. The potentials, voltages and
currents are constant and satisfy the branch equations with no external
current injections and no capacitor, inductor or detector branch.

The transposed tail-positive incidence matrix gives each branch voltage as
the tail potential minus the head potential.
Current balance at each midpoint equates the two arm currents in that leg.
By the resistor and source laws, the drops along each leg sum to the source
voltage, so division by the positive leg resistance gives the leg current.
The output formula and the equal-arms case follow by field simplification,
and the antisymmetry is a ring identity.

## ii. Key results

- `WantedExt.Physics.wheatstoneBridge_outputVoltage`: leg currents, midpoint
  potentials, the oriented output voltage and the equal-arms case of the
  unloaded bridge.

## iii. Table of contents

- A. The bridge's output voltage

## iv. References

- Bryan Lizon and Joseph Wu, *A Basic Guide to Bridge Measurements*,
  rev. A (March 2024), §1, figures 1-2 and 1-3,
  https://www.ti.com/lit/an/sbaa532a/sbaa532a.pdf;
- Walt Kester (ed.), *Practical Design Techniques for Sensor Signal Conditioning*
  (Analog Devices, 1999), §2, figure 2.3;
- Tony R. Kuphaldt, *Lessons in Electric Circuits*, vol. I, ch. 8,
  *Bridge Circuits*,
  https://www.allaboutcircuits.com/textbook/direct-current/chpt-8/bridge-circuits/.
-/

public section

namespace WantedExt.Physics

open PhyslibExt.Circuits.LinearMNAStamping
open Matrix MathlibExt.Combinatorics.Graph.ArcNetwork

/-! ## A. The bridge's output voltage -/

/-- An unloaded Wheatstone bridge with positive ohmic resistances `A`, `B`, `C`, `D`
and an ideal DC source of arbitrary real voltage `E` has leg currents `E / (A + B)`
and `E / (C + D)`. Its midpoint potentials are the drops across the bottom arms,
`E * B / (A + B)` and `E * D / (C + D)`, so the left-minus-right reading is
`E * (B / (A + B) - D / (C + D))`. Reversing the ordered detector terminals
negates the reading. Four equal arms give two midpoint potentials `E / 2` and zero output.

Nodes `0`, `1`, `2`, `3` are ground, top rail, left midpoint, right midpoint.
Branches `0`, `1`, `2`, `3` are respectively the arms `A`, `B`, `C`, `D`, oriented
from top to midpoint and midpoint to ground; branch `4` is the ideal voltage source,
oriented from top to ground. The branch-equation hypothesis uses constant DC data,
zero external nodal injections and no capacitor or inductor branches. There is no
detector branch, hence no detector current coupling the legs; a loaded detector is
outside this model. `Vout p n` is the potential at the first terminal minus that
at the second.

Sources: Bryan Lizon and Joseph Wu, *A Basic Guide to Bridge Measurements*,
rev. A (March 2024), §1, figures 1-2 and 1-3,
https://www.ti.com/lit/an/sbaa532a/sbaa532a.pdf;
Walt Kester (ed.), *Practical Design Techniques for Sensor Signal Conditioning*
(Analog Devices, 1999), §2, figure 2.3;
Tony R. Kuphaldt, *Lessons in Electric Circuits*, vol. I, ch. 8, *Bridge Circuits*,
https://www.allaboutcircuits.com/textbook/direct-current/chpt-8/bridge-circuits/. -/
public theorem wheatstoneBridge_outputVoltage
    (E A B C D : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (v : Fin 4 → ℝ) (vb i : Fin 5 → ℝ)
    (hbridge : satisfiesBranchEquations
      (physicalIncidence ![1, 2, 1, 3, 1] ![2, 0, 3, 0, 0])
      {0, 1, 2, 3} ∅ ∅ {4} ![A, B, C, D, 0] 0 0 ![0, 0, 0, 0, E]
      0 0 (fun _ => v) (fun _ => vb) (fun _ => i)) :
    let Vout : Fin 4 → Fin 4 → ℝ := fun p n => v p - v n
    v 1 = E ∧
      (i 0 = E / (A + B) ∧ i 1 = E / (A + B)) ∧
      (i 2 = E / (C + D) ∧ i 3 = E / (C + D)) ∧
      (v 2 = B * i 1 ∧ v 3 = D * i 3) ∧
      (v 2 = E * B / (A + B) ∧ v 3 = E * D / (C + D)) ∧
      Vout 2 3 = E * (B / (A + B) - D / (C + D)) ∧
      Vout 3 2 = -Vout 2 3 ∧
      (A = B ∧ A = C ∧ A = D → v 2 = E / 2 ∧ v 3 = E / 2 ∧ Vout 2 3 = 0) := by
  obtain ⟨hground, hvb, hbal, hR, _, _, hS⟩ := hbridge
  have hv0 : v 0 = 0 := hground 0
  have hvb0 : vb = (physicalIncidence ![1, 2, 1, 3, 1] ![2, 0, 3, 0, 0])ᵀ *ᵥ v := hvb 0
  have hbal0 : (physicalIncidence ![1, 2, 1, 3, 1] ![2, 0, 3, 0, 0] :
    Matrix (Fin 4) (Fin 5) ℝ) *ᵥ i = 0 := hbal 0
  have hv (e : Fin 5) := congrFun hvb0 e
  simp only [physicalIncidence, Matrix.transpose_neg, Matrix.neg_mulVec, Pi.neg_apply,
    MathlibExt.Combinatorics.Graph.ArcNetworkLaplacian.incidenceMatrix_transpose_mulVec_apply,
    neg_sub] at hv
  have e0 : vb 0 = v 1 - v 2 := hv 0
  have e1 : vb 1 = v 2 - v 0 := hv 1
  have e2 : vb 2 = v 1 - v 3 := hv 2
  have e3 : vb 3 = v 3 - v 0 := hv 3
  have e4 : vb 4 = v 1 - v 0 := hv 4
  have hi01 : i 0 = i 1 := by
    simpa [physicalIncidence, incidenceMatrix, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_five,
      neg_add_eq_zero] using congrFun hbal0 2
  have hi23 : i 2 = i 3 := by
    simpa [physicalIncidence, incidenceMatrix, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_five,
      neg_add_eq_zero] using congrFun hbal0 3
  have r0 : vb 0 = A * i 0 := by
    have h := hR 0 0 (by decide)
    simpa using h
  have r1 : vb 1 = B * i 1 := by
    have h := hR 0 1 (by decide)
    simpa using h
  have r2 : vb 2 = C * i 2 := by
    have h := hR 0 2 (by decide)
    simpa using h
  have r3 : vb 3 = D * i 3 := by
    have h := hR 0 3 (by decide)
    simpa using h
  have s4 : vb 4 = E := by
    have h := hS 0 4 (by decide)
    simpa using h
  rw [hi01] at r0
  rw [hi23] at r2
  have hAB : A + B ≠ 0 := ne_of_gt (add_pos hA hB)
  have hCD : C + D ≠ 0 := ne_of_gt (add_pos hC hD)
  have hv1 : v 1 = E := by linarith
  have hsumL : E = (A + B) * i 1 := by linarith
  have hsumR : E = (C + D) * i 3 := by linarith
  have hi1 : i 1 = E / (A + B) := by
    rw [eq_div_iff hAB]
    linarith
  have hi0 : i 0 = E / (A + B) := hi01.trans hi1
  have hi3 : i 3 = E / (C + D) := by
    rw [eq_div_iff hCD]
    linarith
  have hi2 : i 2 = E / (C + D) := hi23.trans hi3
  have hv2 : v 2 = B * i 1 := by linarith
  have hv3 : v 3 = D * i 3 := by linarith
  have hv2' : v 2 = E * B / (A + B) := by rw [hv2, hi1]; ring
  have hv3' : v 3 = E * D / (C + D) := by rw [hv3, hi3]; ring
  have hVout : v 2 - v 3 = E * (B / (A + B) - D / (C + D)) := by
    rw [hv2', hv3']
    field_simp
  have hVoutSymm : v 3 - v 2 = -(v 2 - v 3) := by ring
  have heq : A = B ∧ A = C ∧ A = D →
      v 2 = E / 2 ∧ v 3 = E / 2 ∧ v 2 - v 3 = 0 := by
    rintro ⟨hBeq, hCeq, hDeq⟩
    have hA' : A ≠ 0 := ne_of_gt hA
    have hAA : A + A ≠ 0 := ne_of_gt (add_pos hA hA)
    rw [← hBeq] at hv2'
    have hv2eq : v 2 = E / 2 := by
      rw [hv2']
      field_simp
      ring
    rw [← hCeq, ← hDeq] at hv3'
    have hv3eq : v 3 = E / 2 := by
      rw [hv3']
      field_simp
      ring
    exact ⟨hv2eq, hv3eq, by linarith⟩
  exact ⟨hv1, ⟨hi0, hi1⟩, ⟨hi2, hi3⟩, ⟨hv2, hv3⟩, ⟨hv2', hv3'⟩, hVout, hVoutSymm, heq⟩

end WantedExt.Physics
