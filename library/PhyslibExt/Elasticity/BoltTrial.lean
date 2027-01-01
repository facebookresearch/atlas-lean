/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Elasticity.ContactAndLubrication
public import PhyslibExt.Statistics.DesignSensitivity

/-!
# Compatible deformation of a preloaded bolted joint

The actual clamping force is the nonnegative part of a signed closed-joint trial force.

## i. Overview

The bolt and the clamped members act as parallel linear springs along the bolt axis.
Their stiffnesses are `b` and `m`, and the initial tension and compression magnitude both
equal the preload `F`. A tensile load `P` acts at the outer faces at constant temperature.
In the trial, the bolt length increases and the compression of the members decreases by
the same displacement `x`. The force increments `b * x` and `m * x` add to `P`.

## ii. Key results

* `BoltTrial.member` gives the clamping force with unilateral contact.
* `BoltTrial.rules` identifies the separation load and the forces on both sides of it.

## iii. Table of contents

* A. Trial displacement and contact forces
* B. Load and separation tests

## iv. References

The two reports on the spring model and contact assumptions are cited under `BoltTrial.member`.
-/

@[expose] public section

noncomputable section

open Elasticity.ContactAndLubrication Statistics.DesignSensitivity

namespace BoltTrial

/-! ## A. Trial displacement and contact forces -/

/-- Common change in length in the closed-joint trial, given by
`Statistics.DesignSensitivity.tipDisplacement` at the combined stiffness `b + m`.
The physical model assumes positive stiffnesses. Lean returns zero for a zero denominator.
This trial does not prescribe the bolt extension after separation. -/
def trial (b m P : ℝ) : ℝ := tipDisplacement P (b + m)

/-- Signed trial compression `F - m * trial b m P`, using
`Elasticity.ContactAndLubrication.contactForce`. A negative value rejects the trial. -/
def Q (b m F P : ℝ) : ℝ := contactForce m F (trial b m P)

/-- The trial is admissible exactly when `Q ≥ 0`, including the onset of separation at zero. -/
def closed (b m F P : ℝ) : Prop := 0 ≤ Q b m F P

/-- **Clamping force in a preloaded bolted joint.** For positive bolt and member stiffnesses
`b` and `m`, positive preload `F` and tensile load `P ≥ 0` at the outer faces without a
change in temperature, the parallel springs have trial displacement `x = P / (b + m)`.
The trial clamp `Q = F - m * x` is the actual clamping force when `Q ≥ 0`, including the
onset of separation at zero. When `Q < 0` the joint is open and the actual clamp is zero.
The signed continuation of the trial and admission at zero are model conventions. No bolt
extension is inferred from `x` after separation.

Source: [J. A. Chambers, *Preloaded Joint Analysis Methodology for Space Flight Systems*
(NASA TM 106943, 1995, p. 9, PDF p. 11, preload paragraph and free-face case beside Fig. 5(b);
p. 10, Fig. 6 and (19); p. 18, Fig. 12 and p. 19, paragraph before
(66))][chambers1995preloaded] (not read; unverified).

Source: [J. K. Ramsey, *Mechanics of Preloaded Bolt Tensile Loading With Focus on Load
Introduction Factor* (NASA/TM-20250005284, 2025, corrected August 2026, §4, p. 16,
paragraph leading to (41))][ramsey2025mechanics] (not read; unverified). -/
def member (b m F P : ℝ) : ℝ := max (Q b m F P) 0

/-- The bolt carries the applied tension plus the actual clamping force. -/
def bolt (b m F P : ℝ) : ℝ := P + member b m F P

/-! ## B. Load and separation tests -/

/-- For positive stiffnesses `b, m`, preload `F > 0` and tensile load `P ≥ 0`, the unique
trial displacement `x` satisfying `b*x + m*x = P` is nonnegative. The trial clamp `F - m*x`
is nonnegative exactly up to the load `F*(b+m)/m` and vanishes exactly there. In that
admitted range the bolt tension is `F + b*x`. Above it the actual clamp is zero and the
bolt carries `P` alone. At zero load both forces equal `F`. These consequences of the model
use `div_nonneg`, `eq_div_iff`, `div_le_iff₀`, `le_div_iff₀'`, `max_eq_left` and `max_eq_right`. -/
lemma rules (b m F P : ℝ) (hb : 0 < b) (hm : 0 < m) (hf : 0 < F) (hp : 0 ≤ P) :
    0 ≤ trial b m P ∧ (∀ x, b * x + m * x = P ↔ x = trial b m P) ∧
    Q b m F P = F - m * trial b m P ∧
    (closed b m F P ↔ P ≤ F * (b + m) / m) ∧
    (Q b m F P = 0 ↔ P = F * (b + m) / m) ∧
    (0 ≤ Q b m F P → member b m F P = Q b m F P ∧ bolt b m F P = F + b * trial b m P) ∧
    (Q b m F P < 0 → member b m F P = 0 ∧ bolt b m F P = P) ∧
    bolt b m F P = P + member b m F P ∧ member b m F 0 = F ∧ bolt b m F 0 = F := by
  have den := add_pos hb hm
  have balance (x : ℝ) : b * x + m * x = P ↔ x = trial b m P := by
    rw [trial, tipDisplacement, eq_div_iff den.ne', ← add_mul, mul_comm]
  have initial : member b m F 0 = F := by
    simp [member, Q, contactForce, trial, tipDisplacement, max_eq_left hf.le]
  refine ⟨div_nonneg hp den.le, balance, rfl, ?_, ?_, ?_, ?_, rfl, initial, ?_⟩
  · rw [closed, Q, contactForce, sub_nonneg, trial, tipDisplacement, ← mul_div_assoc,
      div_le_iff₀ den, le_div_iff₀' hm]
  · rw [Q, contactForce, sub_eq_zero, trial, tipDisplacement, ← mul_div_assoc,
      eq_div_iff den.ne', eq_div_iff hm.ne', mul_comm m P, eq_comm]
  · intro h
    rw [bolt, member, max_eq_left h]
    refine ⟨rfl, ?_⟩
    rw [Q, contactForce, ← add_sub_assoc, sub_eq_iff_eq_add, add_comm P, add_assoc,
      (balance _).mpr rfl]
  · intro h
    simp [bolt, member, max_eq_right h.le]
  · rw [bolt, initial, zero_add]

end BoltTrial
