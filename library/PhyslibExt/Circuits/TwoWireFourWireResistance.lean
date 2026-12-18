/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Circuits.LinearMNAStamping
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-wire and four-wire resistance readings

A two-wire reading adds the force-lead resistances; an ideal four-wire reading gives the specimen's.

## i. Overview

A known direct current is driven through a specimen along a force path made of two leads and the
specimen. A two-wire reading divides the voltage between the outer ends of the force path by the
current, so the lead resistances add to the specimen's. A four-wire reading takes the voltage
through two separate sense leads attached at the specimen's own terminals. When the sense leads
carry no current they drop no voltage, and the reading is the specimen resistance alone.

The circuit is stated with `satisfiesBranchEquations`: each branch voltage is the potential at the
branch's tail minus the potential at its head, and every branch obeys Ohm's law.
`twoWireFourWire_resistance` is derived from `twoWireFourWire_readings`. Its hypotheses on the
specimen and force-lead resistances stay because the statement fixes them, although the readings
need none of them.

## ii. Key results

* `twoWireFourWire_readings`: the two readings, and the drop between any two terminals of the
  force path, for every nonzero current and all real resistances.
* `twoWireFourWire_resistance`: the same readings, for a positive specimen resistance and
  nonnegative force-lead resistances.

## iii. Table of contents

* A. Readings for every current
* B. The readings under the stated hypotheses

## iv. References

* [T. R. Kuphaldt, *Lessons in Electric Circuits*, vol. I (ch. 8, "Kelvin (4-wire) Resistance
  Measurement")][kuphaldt2015lessons]
-/

namespace WantedExt.Physics

open PhyslibExt.Circuits.LinearMNAStamping

/-! ## A. Readings for every current -/

/-- **Two-wire and four-wire readings for every current.** Consider six nodes $0, \dots, 5$
and five ohmic branches, each running from a tail node to a head node: the force path
$0 \to 1 \to 2 \to 3$ with resistances $r_1, R_x, r_2$, and the sense leads $4 \to 1$ and
$2 \to 5$ with resistances $s_1, s_2$. The branches carry the currents $I, I, I, 0, 0$ with
$I \ne 0$, the current $I$ enters at node $0$ and leaves at node $3$, node $3$ is grounded, and
there are no capacitors, inductors or voltage sources. Suppose the node potentials $v(t)$ and the
branch voltages satisfy the branch equations at every time $t$: each branch voltage is the
potential at its tail minus the potential at its head, and it equals the branch's resistance
times its current. Then at every time the two-wire voltage $V_2 = v_0 - v_3$ is
$I r_1 + I R_x + I r_2$, both sense-lead voltages are $0$, and the four-wire voltage
$V_4 = v_4 - v_5$ is $I R_x$. So $V_2 / I = R_x + r_1 + r_2$ and $V_4 / I = R_x$, and
$R_x < V_2 / I$ exactly when $r_1 + r_2 > 0$. More generally, for terminals $a \le b$ of the
force path, $(v_a - v_b)/I$ is the sum of the resistances of the force branches between them. The
resistances may be any real numbers.

Source: derived here from the branch equations. The two readings are those of
[T. R. Kuphaldt, *Lessons in Electric Circuits*, vol. I (ch. 8, "Kelvin (4-wire) Resistance
Measurement")][kuphaldt2015lessons], for the resistances of real wires and a component, with sense
leads that carry very little current; here the resistances may be any real numbers and the sense
leads carry none. -/
public theorem twoWireFourWire_readings
    (I Rx r₁ r₂ s₁ s₂ : ℝ)
    (hI : I ≠ 0)
    (v : ℝ → Fin 6 → ℝ) (vb : ℝ → Fin 5 → ℝ)
    (hCircuit : satisfiesBranchEquations
      (physicalIncidence
        (![0, 1, 2, 4, 2] : Fin 5 → Fin 6)
        (![1, 2, 3, 1, 5] : Fin 5 → Fin 6))
      Finset.univ ∅ ∅ ∅ ![r₁, Rx, r₂, s₁, s₂] 0 0 0 3
      (fun _ => ![I, 0, 0, -I, 0, 0])
      v vb (fun _ => ![I, I, I, 0, 0])) :
    ∀ t : ℝ,
      let V₂ := v t 0 - v t 3
      let V₄ := v t 4 - v t 5
      let Rforce : Fin 3 → ℝ := ![r₁, Rx, r₂]
      V₂ = I * r₁ + I * Rx + I * r₂ ∧
      (vb t 3 = 0 ∧ vb t 4 = 0) ∧
      V₄ = I * Rx ∧
      V₂ / I = Rx + r₁ + r₂ ∧
      V₄ / I = Rx ∧
      (Rx < V₂ / I ↔ 0 < r₁ + r₂) ∧
      ∀ a b : Fin 4, a ≤ b →
        (v t (Fin.castLE (by decide) a) - v t (Fin.castLE (by decide) b)) / I =
          ∑ e ∈ (Finset.univ : Finset (Fin 3)).filter
            (fun e => a.val ≤ e.val ∧ e.val < b.val), Rforce e := by
  obtain ⟨-, hkvl, -, hohm, -, -, -⟩ := hCircuit
  intro t
  have hb : ∀ e : Fin 5, vb t e = ![r₁, Rx, r₂, s₁, s₂] e * ![I, I, I, 0, 0] e :=
    fun e => hohm t e (Finset.mem_univ e)
  have hk : ∀ e : Fin 5, vb t e =
      v t ((![0, 1, 2, 4, 2] : Fin 5 → Fin 6) e) - v t ((![1, 2, 3, 1, 5] : Fin 5 → Fin 6) e) := by
    intro e
    rw [hkvl t]
    fin_cases e <;>
      simp [Matrix.mulVec, dotProduct, physicalIncidence,
        MathlibExt.Combinatorics.Graph.ArcNetwork.incidenceMatrix, Fin.sum_univ_succ] <;> ring
  have h0 : v t 0 - v t 1 = r₁ * I := by have := hb 0; rw [hk 0] at this; simpa using this
  have h1 : v t 1 - v t 2 = Rx * I := by have := hb 1; rw [hk 1] at this; simpa using this
  have h2 : v t 2 - v t 3 = r₂ * I := by have := hb 2; rw [hk 2] at this; simpa using this
  have h3 : v t 4 - v t 1 = 0 := by have := hb 3; rw [hk 3] at this; simpa using this
  have h4 : v t 2 - v t 5 = 0 := by have := hb 4; rw [hk 4] at this; simpa using this
  have hV₂ : v t 0 - v t 3 = I * r₁ + I * Rx + I * r₂ := by linarith
  have hV₄ : v t 4 - v t 5 = I * Rx := by linarith
  have hV₂I : (v t 0 - v t 3) / I = Rx + r₁ + r₂ := by
    rw [hV₂, div_eq_iff hI]; ring
  refine ⟨hV₂, ⟨by simpa using hb 3, by simpa using hb 4⟩, hV₄, hV₂I, ?_, ?_, ?_⟩
  · rw [hV₄, div_eq_iff hI]; ring
  · rw [hV₂I]; constructor <;> intro h <;> linarith
  · intro a b hab
    rw [div_eq_iff hI]
    fin_cases a <;> fin_cases b <;> simp [Fin.le_def] at hab <;>
      simp [Finset.sum_filter, Fin.sum_univ_succ] <;> linarith

/-! ## B. The readings under the stated hypotheses -/

-- The statement fixes hypotheses that `twoWireFourWire_readings` does not use.
set_option linter.unusedVariables false in
/-- Two-wire and ideal four-wire resistance readings for a signed nonzero DC current.

The force path is `0 → 1 → 2 → 3`, with resistances `r₁, Rx, r₂`; the specimen lies
between nodes `1` and `2`. Separate sense leads `4 → 1` and `2 → 5` have arbitrary
finite real resistances `s₁, s₂` and carry zero current. All five branches obey the
existing ohmic branch equations, with no offsets and no internal current injection.
Voltages are entry-side potential minus return-side potential.

For `I ≠ 0`, `Rx > 0` and finite nonnegative force-lead resistances, the outer-terminal
voltage is `V₂ = I * r₁ + I * Rx + I * r₂`. Both sense-lead drops vanish, and the ideal
meter voltage is `V₄ = I * Rx`. Thus `V₂ / I = Rx + r₁ + r₂` and `V₄ / I = Rx`;
the two-wire excess is strictly positive exactly when `r₁ + r₂ > 0`.
More generally, dividing the drop between any ordered pair of force-path terminals
by `I` gives the sum of the intervening resistances. This includes a force-lead drop
when a voltage contact is moved across that lead. A finite-input meter that draws
current is outside the zero-sense-current hypotheses.

Kuphaldt describes the two-wire loop and separate Kelvin potential leads. The exact identities here
assume zero sense current; the source does not prove the strict-excess equivalence or the formula
for all force-terminal pairs in path order.

Source: Tony R. Kuphaldt, *Lessons in Electric Circuits*, vol. I, ch. 8,
“Kelvin (4-wire) Resistance Measurement”,
https://www.allaboutcircuits.com/textbook/direct-current/chpt-8/kelvin-resistance-measurement/. -/
@[nolint unusedArguments]
public theorem twoWireFourWire_resistance
    (I Rx r₁ r₂ s₁ s₂ : ℝ)
    (hI : I ≠ 0) (hRx : 0 < Rx) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (v : ℝ → Fin 6 → ℝ) (vb : ℝ → Fin 5 → ℝ)
    (hCircuit : satisfiesBranchEquations
      (physicalIncidence
        (![0, 1, 2, 4, 2] : Fin 5 → Fin 6)
        (![1, 2, 3, 1, 5] : Fin 5 → Fin 6))
      Finset.univ ∅ ∅ ∅ ![r₁, Rx, r₂, s₁, s₂] 0 0 0 3
      (fun _ => ![I, 0, 0, -I, 0, 0])
      v vb (fun _ => ![I, I, I, 0, 0])) :
    ∀ t : ℝ,
      let V₂ := v t 0 - v t 3
      let V₄ := v t 4 - v t 5
      let Rforce : Fin 3 → ℝ := ![r₁, Rx, r₂]
      V₂ = I * r₁ + I * Rx + I * r₂ ∧
      (vb t 3 = 0 ∧ vb t 4 = 0) ∧
      V₄ = I * Rx ∧
      V₂ / I = Rx + r₁ + r₂ ∧
      V₄ / I = Rx ∧
      (Rx < V₂ / I ↔ 0 < r₁ + r₂) ∧
      ∀ a b : Fin 4, a ≤ b →
        (v t (Fin.castLE (by decide) a) - v t (Fin.castLE (by decide) b)) / I =
          ∑ e ∈ (Finset.univ : Finset (Fin 3)).filter
            (fun e => a.val ≤ e.val ∧ e.val < b.val), Rforce e :=
  twoWireFourWire_readings I Rx r₁ r₂ s₁ s₂ hI v vb hCircuit

end WantedExt.Physics
