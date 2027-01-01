/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Joint torque limits as intervals of path acceleration

`MathlibExt.Physics.joint_torque_limits_path_acceleration` expresses path torque as an affine
function of acceleration, characterizes each actuator constraint by the sign of its coefficient,
and identifies feasible accelerations with the intersection of those constraints.

## Main results

- `MathlibExt.Physics.joint_torque_limits_path_acceleration`

## References

K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*,
Cambridge University Press (2017), Section 9.4, "Time-Optimal Time Scaling", (9.32)–(9.36), for
the dynamics `M(θ)θ̈ + c(θ, θ̇) + g(θ)` with `c` quadratic in the velocity.
Lynch and Park assume differentiable `q` and `q'`, speed `v ≥ 0`, and ordered bounds
`τmin i ≤ τmax i`; the broader statement for an arbitrary lumped force `h`, the
zero-coefficient case, and without differentiability, speed-sign, or bound-ordering hypotheses
is derived here.
-/

public section

open Matrix Set

namespace MathlibExt.Physics

/-- At a fixed position `s` on an `n`-joint path `q`, let `v` be the path speed and let each
actuator have torque bounds `τmin i`, `τmax i`. With the dynamics `τ = M(q) q̈ + h(q, q̇)`, use
`q̇ = v • q_s` and `q̈ = u • q_s + v² • q_ss`, where `q_s = q'(s)` and `q_ss = q''(s)`.
Then `τ(u) = u • A + B`, with `A = M(q(s)) q_s` and
`B = M(q(s)) (v² • q_ss) + h(q(s), v • q_s)`.

For actuator `i`, the accelerations satisfying its torque bounds form the closed interval
`[(τmin i - B i) / A i, (τmax i - B i) / A i]` if `A i > 0`, and the closed interval
with those endpoints reversed if `A i < 0`. If `A i = 0`, every real acceleration is allowed
when `B i` satisfies both torque bounds, and none is allowed otherwise. The feasible
accelerations are the intersection of these actuator sets; membership is equivalent to
satisfying every inequality `τmin i ≤ A i * u + B i ≤ τmax i`.

This is a pointwise characterization for arbitrary mass-matrix and lumped-force maps.
The feasible set may be empty. The identities are algebraic in `q_s`, `q_ss`, `v` and the bounds,
so no differentiability, sign or ordering assumption is needed: `q_s` and `q_ss` are Lean's
`deriv`, which is `0` where the path is not differentiable, and reversed bounds give empty actuator
sets. The physical reading uses a twice-differentiable path, `v ≥ 0` and `τmin i ≤ τmax i`.


Source: K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*,
Cambridge University Press (2017), Section 9.4, "Time-Optimal Time Scaling", (9.32)–(9.36), for
the dynamics `M(θ)θ̈ + c(θ, θ̇) + g(θ)` with `c` quadratic in the velocity.
Lynch and Park assume differentiable `q` and `q'`, speed `v ≥ 0`, and ordered bounds
`τmin i ≤ τmax i`; the broader statement for an arbitrary lumped force `h`, the
zero-coefficient case, and without differentiability, speed-sign, or bound-ordering hypotheses
is derived here. -/
public theorem joint_torque_limits_path_acceleration {n : ℕ}
    (M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (h : (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ)
    (q : ℝ → Fin n → ℝ) (s v : ℝ) (τmin τmax : Fin n → ℝ) :
    let q_s : Fin n → ℝ := deriv q s
    let q_ss : Fin n → ℝ := deriv (deriv q) s
    let A : Fin n → ℝ := M (q s) *ᵥ q_s
    let B : Fin n → ℝ := M (q s) *ᵥ (v ^ 2 • q_ss) + h (q s, v • q_s)
    let torque : ℝ → Fin n → ℝ := fun u =>
      M (q s) *ᵥ (u • q_s + v ^ 2 • q_ss) + h (q s, v • q_s)
    let actuator : Fin n → Set ℝ := fun i =>
      {u | τmin i ≤ torque u i ∧ torque u i ≤ τmax i}
    let feasible : Set ℝ := {u | ∀ i, τmin i ≤ torque u i ∧ torque u i ≤ τmax i}
    (∀ u : ℝ, torque u = u • A + B) ∧
    (∀ i : Fin n,
      (0 < A i → actuator i = Icc ((τmin i - B i) / A i) ((τmax i - B i) / A i)) ∧
      (A i < 0 → actuator i = Icc ((τmax i - B i) / A i) ((τmin i - B i) / A i)) ∧
      (A i = 0 →
        ((τmin i ≤ B i ∧ B i ≤ τmax i) → actuator i = univ) ∧
        (¬ (τmin i ≤ B i ∧ B i ≤ τmax i) → actuator i = ∅))) ∧
    feasible = (⋂ i : Fin n, actuator i) ∧
    (∀ u : ℝ, u ∈ feasible ↔ ∀ i : Fin n,
      τmin i ≤ A i * u + B i ∧ A i * u + B i ≤ τmax i)
    := by
  dsimp only
  let A := M (q s) *ᵥ deriv q s
  let B := M (q s) *ᵥ (v ^ 2 • deriv (deriv q) s) + h (q s, v • deriv q s)
  let torque := fun u : ℝ =>
    M (q s) *ᵥ (u • deriv q s + v ^ 2 • deriv (deriv q) s) + h (q s, v • deriv q s)
  have haffine (u : ℝ) : torque u = u • A + B := by
    simp only [torque, A, B, mulVec_add, mulVec_smul, add_assoc]
  have hcoord (u : ℝ) (i : Fin n) : torque u i = A i * u + B i := by
    simp only [haffine, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  refine ⟨haffine, ?_, ?_, ?_⟩
  · intro i
    change (0 < A i → {u | τmin i ≤ torque u i ∧ torque u i ≤ τmax i} =
        Icc ((τmin i - B i) / A i) ((τmax i - B i) / A i)) ∧
      (A i < 0 → {u | τmin i ≤ torque u i ∧ torque u i ≤ τmax i} =
        Icc ((τmax i - B i) / A i) ((τmin i - B i) / A i)) ∧
      (A i = 0 → ((τmin i ≤ B i ∧ B i ≤ τmax i) →
        {u | τmin i ≤ torque u i ∧ torque u i ≤ τmax i} = univ) ∧
        (¬ (τmin i ≤ B i ∧ B i ≤ τmax i) →
        {u | τmin i ≤ torque u i ∧ torque u i ≤ τmax i} = ∅))
    refine ⟨?_, ?_, ?_⟩
    · intro hpos
      ext u
      simp only [mem_ofPred_eq, mem_Icc, hcoord, div_le_iff₀ hpos,
        le_div_iff₀ hpos, sub_le_iff_le_add, le_sub_iff_add_le, mul_comm]
    · intro hneg
      ext u
      simp only [mem_ofPred_eq, mem_Icc, hcoord, div_le_iff_of_neg hneg,
        le_div_iff_of_neg hneg, le_sub_iff_add_le, sub_le_iff_le_add, mul_comm,
        and_comm]
    · intro hzero
      constructor
      · intro hb
        ext u
        simp only [mem_ofPred_eq, hcoord, hzero, zero_mul, zero_add, mem_univ,
          iff_true]
        exact hb
      · intro hb
        ext u
        simp only [mem_ofPred_eq, hcoord, hzero, zero_mul, zero_add, mem_empty_iff_false,
          iff_false]
        exact hb
  · ext u
    simp only [mem_ofPred_eq, mem_iInter]
  · intro u
    change (∀ i, τmin i ≤ torque u i ∧ torque u i ≤ τmax i) ↔
      ∀ i, τmin i ≤ A i * u + B i ∧ A i * u + B i ≤ τmax i
    simp only [hcoord]

end MathlibExt.Physics
