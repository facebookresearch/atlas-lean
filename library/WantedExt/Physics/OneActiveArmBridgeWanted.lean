/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Circuits.WheatstoneBridge

namespace WantedExt.Physics.OneActiveArmBridgeWanted

open PhyslibExt.Circuits.LinearMNAStamping

/-- **Exact response and local slope of a one-active-arm bridge.** Let $R>0$ and
$E\in\mathbb R$. For every resistance change $d>-R$, the unloaded bridge has upper-left,
lower-left, upper-right and lower-right resistances $R$, $R+d$, $R$, $R$. Nodes $0,1,2,3$ are
ground, top, left midpoint and right midpoint; branches $0,1,2,3$ are the four arms, oriented
from top to midpoint and midpoint to ground, and branch $4$ is the ideal source of constant
voltage $E$, oriented from top to ground. For every $d>-R$, the node potentials, branch voltages
and branch currents satisfy the constant DC branch equations with zero external nodal injections
and no capacitor, inductor or detector branch. With $v(d)$ the left midpoint potential minus the
right, $v(d)=Ed/(4R+2d)$ for every $d>-R$, $v(0)=0$ and $v'(0)=E/(4R)$.

Sources: Bryan Lizon and Joseph Wu, *A Basic Guide to Bridge Measurements*,
rev. A (March 2024), §2.1.1, figure 2-1 and equations (3)–(4),
https://www.ti.com/lit/an/sbaa532a/sbaa532a.pdf;
Walt Kester (ed.), *Practical Design Techniques for Sensor Signal Conditioning*
(Analog Devices, 1999), §2, figure 2.4(A), pp. 2.4–2.5. -/
public theorem_wanted oneActiveArmBridge_response_and_slope
    (E R : ℝ) (hR : 0 < R)
    (v : ℝ → Fin 4 → ℝ) (vb i : ℝ → Fin 5 → ℝ)
    (hbridge : ∀ d : ℝ, -R < d → satisfiesBranchEquations
      (physicalIncidence ![1, 2, 1, 3, 1] ![2, 0, 3, 0, 0])
      {0, 1, 2, 3} ∅ ∅ {4} ![R, R + d, R, R, 0] 0 0 ![0, 0, 0, 0, E]
      0 0 (fun _ => v d) (fun _ => vb d) (fun _ => i d)) :
    let V : ℝ → ℝ := fun d => v d 2 - v d 3
    (∀ d : ℝ, -R < d → V d = E * d / (4 * R + 2 * d)) ∧
    V 0 = 0 ∧
    HasDerivAt V (E / (4 * R)) 0

end WantedExt.Physics.OneActiveArmBridgeWanted
