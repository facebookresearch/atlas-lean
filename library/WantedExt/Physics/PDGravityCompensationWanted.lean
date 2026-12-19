/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import MathlibExt.Analysis.ODE.MaximalSolution
public import MathlibExt.Dynamics.LaSalle

/-! # PD setpoint control with gravity compensation -/

namespace WantedExt.Physics

open Filter Matrix Set
open scoped Topology Matrix.Norms.Elementwise

/-- For a robot in finite-dimensional real configuration space, suppose the inertia matrix `M`
is continuously differentiable and symmetric, with uniform quadratic-form bounds
`m I ≼ M θ ≼ mMax I`, where `0 < m ≤ mMax`. Suppose `C` is continuous and linear in velocity,
`g` is continuous, and the directional derivative `fderiv ℝ M θ v` satisfies the passivity
identity: its difference with `2 C θ v` is skew-symmetric. Fix a setpoint `θd` and positive
definite gains `Kp`, `Kd`. Apply exactly the torque `Kp (θd - θ) - Kd v + g θ` to the dynamics
`M θ a + (C θ v) v + g θ = τ`, and assume the resulting state vector field is locally Lipschitz.
Then:

1. Along every solution, the error energy has derivative `-⟪v, Kd v⟫ ≤ 0`.
2. Every initial state has a solution for all nonnegative times, confined to its compact
   initial-energy sublevel set. Every interval solution with that initial state agrees with
   this global solution on its nonnegative domain, giving global forward continuation.
3. Along these solutions the configuration tends to `θd` and the velocity tends to zero.

Solutions on a time set are expressed using `HasDerivWithinAt`, including the right derivative
at time zero. Matrices act through `toEuclideanLin`, and inertia bounds use the Euclidean norm.

Source: K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge
University Press (2017), Proposition 8.1, p. 279, and Section 11.4.1, Eqs. (11.38)–(11.43),
pp. 432–433. The planned result explicitly includes the uniform inertia bounds needed for
compact sublevel sets and global existence. -/
public theorem_wanted pd_gravityCompensation_setpoint {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (C : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hM : ContDiff ℝ 1 M) (hMsymm : ∀ θ, (M θ).IsSymm)
    (m mMax : ℝ) (hm : 0 < m) (hmMax : m ≤ mMax)
    (hMbounds : ∀ θ v, m * ‖v‖ ^ 2 ≤ inner ℝ v (toEuclideanLin (M θ) v) ∧
      inner ℝ v (toEuclideanLin (M θ) v) ≤ mMax * ‖v‖ ^ 2)
    (hC : Continuous (fun x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      C x.1 x.2))
    (hClinear : ∀ θ, ∃ L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ,
      ∀ v, C θ v = L v)
    (hg : Continuous g)
    (hpassivity : ∀ θ v,
      (fderiv ℝ M θ v - (2 : ℝ) • C θ v)ᵀ = -(fderiv ℝ M θ v - (2 : ℝ) • C θ v))
    (θd : EuclideanSpace ℝ (Fin n)) (Kp Kd : Matrix (Fin n) (Fin n) ℝ)
    (hKp : Kp.PosDef) (hKd : Kd.PosDef) :
    let E := EuclideanSpace ℝ (Fin n)
    let τ : E × E → E := fun x =>
      toEuclideanLin Kp (θd - x.1) - toEuclideanLin Kd x.2 + g x.1
    let F : E × E → E × E := fun x =>
      (x.2, toEuclideanLin ((M x.1)⁻¹)
        (τ x - toEuclideanLin (C x.1 x.2) x.2 - g x.1))
    let V : E × E → ℝ := fun x =>
      1 / 2 * inner ℝ (θd - x.1) (toEuclideanLin Kp (θd - x.1)) +
        1 / 2 * inner ℝ x.2 (toEuclideanLin (M x.1) x.2)
    let Sol : Set ℝ → (ℝ → E × E) → Prop := fun I x =>
      ∀ t ∈ I, HasDerivWithinAt x (F (x t)) I t
    ∀ (hLip : LocallyLipschitz F),
      (∀ (I : Set ℝ) (x : ℝ → E × E), Sol I x → ∀ t ∈ I,
        HasDerivWithinAt (fun s => V (x s))
          (-inner ℝ (x t).2 (toEuclideanLin Kd (x t).2)) I t ∧
        -inner ℝ (x t).2 (toEuclideanLin Kd (x t).2) ≤ 0) ∧
      ∀ x₀ : E × E,
        IsCompact {z : E × E | V z ≤ V x₀} ∧
        ∃ x : ℝ → E × E, x 0 = x₀ ∧ Sol (Ici 0) x ∧
          (∀ t : ℝ, 0 ≤ t → x t ∈ {z : E × E | V z ≤ V x₀}) ∧
          Tendsto (fun t => (x t).1) atTop (𝓝 θd) ∧
          Tendsto (fun t => (x t).2) atTop (𝓝 (0 : E)) ∧
          ∀ (I : Set ℝ) (y : ℝ → E × E), I.OrdConnected → 0 ∈ I →
            y 0 = x₀ → Sol I y → EqOn x y (I ∩ Ici 0)

end WantedExt.Physics
