/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Linarith

/-!
# Coordinates for a detour along three edges of the unit square

The first and last thirds change the depth; the middle third traverses the opposite edge.
The phase before clamping also describes the intermediate time changes for path families.
-/

@[expose] public noncomputable section

open ContinuousMap

namespace UnitIntervalDetour

local notation "J" => unitInterval

-- The stock projection onto the closed unit interval.
def clip (x : ℝ) : J := Set.projIcc 0 1 zero_le_one x
theorem clip_val (x : J) : clip x.val = x := Set.projIcc_val zero_le_one x
theorem clip_low {x : ℝ} (h : x ≤ 0) : clip x = 0 := Set.projIcc_of_le_left zero_le_one h
theorem clip_high {x : ℝ} (h : 1 ≤ x) : clip x = 1 := Set.projIcc_of_right_le zero_le_one h
theorem clip_cont : Continuous clip := continuous_projIcc (h := zero_le_one)

/-- **Depth of a three-edge detour in the unit square.** For $0\le t\le1$, the depth is
$\min(1,3t,3(1-t))$. It increases from zero to one on the first third, stays at one on
the middle third, and decreases to zero on the last third.

Source: This parametrization is defined here for the geometric lifting criterion in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, proof of Proposition 4.72, p. 417; the formula is not in the source. -/
def u : C(J, J) := ⟨fun t ↦ clip (min (3 * t.val) (3 * (1 - t.val))), by
  apply clip_cont.comp; fun_prop⟩

/-- **Affine phase of the interval detour.** For $s,t\in[0,1]$ the real phase is
$(1+2s)t-s$. At $s=0$ it is $t$; at $s=1$ its restriction to the middle third of the
time interval runs from zero to one. The phase itself is not clamped.

Source: This coordinate is defined here for the geometric lifting criterion in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, proof of Proposition 4.72, p. 417; the formula is not in the source. -/
def phase (s t : J) : ℝ := (1 + 2 * s.val) * t.val - s.val

/-- **Middle-third path parameter of the three-edge detour.** At time $t\in[0,1]$ the
path parameter is $3t-1$ clamped to $[0,1]$. It holds at zero for the first third, runs
from zero to one during the middle third, and holds at one for the last third.

Source: This parametrization is defined here for the geometric lifting criterion in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, proof of Proposition 4.72, p. 417; the formula is not in the source. -/
def v : C(J, J) := ⟨fun t ↦ clip (3 * t.val - 1), by apply clip_cont.comp; fun_prop⟩

theorem edge_left (t : J) (ht : t.val ≤ 1 / 2) : v t = 0 ∨ u t = 1 := by
  by_cases h : 3 * t.val ≤ 1
  · exact Or.inl (clip_low (by linarith))
  · exact Or.inr (clip_high (le_min (by linarith) (by linarith)))

theorem edge_right (t : J) (ht : 1 / 2 ≤ t.val) : v t = 1 ∨ u t = 1 := by
  by_cases h : 2 ≤ 3 * t.val
  · exact Or.inl (clip_high (by linarith))
  · exact Or.inr (clip_high (le_min (by linarith) (by linarith)))

lemma phase_one (t : J) : clip (phase 1 t) = v t := by
  change clip ((1 + 2 * (1 : ℝ)) * t.val - 1) = clip (3 * t.val - 1)
  norm_num

end UnitIntervalDetour
