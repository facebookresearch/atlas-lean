/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.ExtendedFba
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.Notation
public import MathlibExt.Combinatorics.HPolyhedronRecessionCone

/-!
# Geometry and prices of the flux balance linear program

These targets allow infinite endpoints. The hypothesis for duality is finiteness of the
objective value, not boundedness of the flux region. All statements concern steady state
except for variation of the right-hand side in the price statements.
-/

public section

namespace MathlibExt.Biology.Dynamics.SystemsBiology.ExtendedFba

open MathlibExt.Combinatorics.HPolyhedronRecessionConeWanted (hPolyhedron IsPolytope)
open Matrix

variable {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (ℓ : Fin n → WithBot ℝ) (u : Fin n → WithTop ℝ) (c : Fin n → ℝ)

/-- The steady-state feasible set is convex and cut out by finitely many affine inequalities.
If all endpoints are finite it is a polytope, in the sense of a bounded polyhedron. Neither
conclusion requires feasibility.

Source: ATLAS roadmap, *Flux balance analysis as a linear program*, part 1. -/
theorem_wanted feasible_polyhedron :
    Convex ℝ (feasible S ℓ u 0) ∧
    ∃ (k : ℕ) (A : Matrix (Fin k) (Fin n) ℝ) (d : Fin k → ℝ),
      feasible S ℓ u 0 = hPolyhedron A d ∧
      ((∀ j, ℓ j ≠ ⊥ ∧ u j ≠ ⊤) → IsPolytope A d)

/-- On a nonempty bounded steady-state feasible set, the maximum of `cᵀv` is attained at a
vertex and its value is unique. All maximizers together form the face cut out by equality
with this value. On this face each coordinate ranges over the entire closed interval between
its attained minimum and maximum (the two coordinate linear programs). The coordinate is
constant across optimizers exactly when the endpoints agree.

Source: ATLAS roadmap, *Flux balance analysis as a linear program*, parts 2 and 3. -/
theorem_wanted optimal_face_and_variability (hne : (feasible S ℓ u 0).Nonempty)
    (hbdd : Bornology.IsBounded (feasible S ℓ u 0)) :
    let P := feasible S ℓ u 0
    let F := optimalFluxes S ℓ u c
    let z := (value S ℓ u c 0).toReal
    IsGreatest ((fun v => c ⬝ᵥ v) '' P) z ∧
    (∀ z', IsGreatest ((fun v => c ⬝ᵥ v) '' P) z' → z' = z) ∧
    (F ∩ P.extremePoints ℝ).Nonempty ∧
    F = P ∩ {v | c ⬝ᵥ v = z} ∧ Convex ℝ F ∧ IsExtreme ℝ P F ∧
    ∀ j : Fin n,
      let R := (fun v => v j) '' F
      ∃ a b, IsLeast R a ∧ IsGreatest R b ∧ R = Set.Icc a b ∧
        ((∀ v ∈ F, ∀ w ∈ F, v j = w j) ↔ a = b)

/-- A bounded steady-state feasible set can have two distinct optimal fluxes.

Source: ATLAS roadmap, *Flux balance analysis as a linear program*, part 2. -/
theorem_wanted exists_nontrivial_optimalFluxes :
    ∃ (p q : ℕ) (A : Matrix (Fin p) (Fin q) ℝ) (l : Fin q → WithBot ℝ)
      (r : Fin q → WithTop ℝ) (d : Fin q → ℝ),
      Bornology.IsBounded (feasible A l r 0) ∧ (optimalFluxes A l r d).Nontrivial

/-- Suppose the steady-state value is a finite real `z`. A dual minimizer exists with cost
`z`. On the feasible right-hand sides the value is finite and concave. The optimal prices are
exactly its supergradients at zero: `y` supports the value from above by `z + yᵀb`. If zero
is interior to this domain and there is just one optimal price vector `y`, the derivative at
zero is the linear functional `b ↦ yᵀb`. Only the price vector, not the bound multipliers,
needs to be unique. The real projection of the value is used only on the feasible domain
or, for differentiation, in a neighborhood of zero contained in that domain.

Source: ATLAS roadmap, *Flux balance analysis as a linear program*, part 5. -/
theorem_wanted duality_and_prices {z : ℝ} (hz : value S ℓ u c 0 = ↑z) :
    let D := {b | (feasible S ℓ u b).Nonempty}
    let V := fun b => (value S ℓ u c b).toReal
    (∃ y α β, dualFeasible S ℓ u c y α β ∧ dualValue ℓ u 0 y α β = z ∧
      ∀ y' α' β', dualFeasible S ℓ u c y' α' β' → z ≤ dualValue ℓ u 0 y' α' β') ∧
    (∀ b ∈ D, value S ℓ u c b = ↑(V b)) ∧ ConcaveOn ℝ D V ∧
    (∀ y, IsOptimalPrice S ℓ u c y ↔ ∀ b ∈ D, V b ≤ z + y ⬝ᵥ b) ∧
    (0 ∈ interior D → ∀ y, (∀ y', IsOptimalPrice S ℓ u c y' ↔ y' = y) →
      HasFDerivAt V
        (∑ i, y i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i) 0)

/-- Maximize the first coordinate on the unit square with `v₁ − v₂ = b`. Near zero the
value is `min 1 (1 + b)` and is not differentiable at zero. Every real number in `[0,1]`
is an optimal price at zero.

Source: ATLAS roadmap, *Flux balance analysis as a linear program*, part 5, example. -/
theorem_wanted nondifferentiable_value_example :
    let A : Matrix (Fin 1) (Fin 2) ℝ := !![1, -1]
    let l : Fin 2 → WithBot ℝ := 0
    let r : Fin 2 → WithTop ℝ := ![1, 1]
    let d : Fin 2 → ℝ := ![1, 0]
    let V := fun t : ℝ => value A l r d ![t]
    (∀ᶠ t in nhds (0 : ℝ), V t = ↑(min 1 (1 + t))) ∧
    ¬ DifferentiableAt ℝ (fun t => (V t).toReal) 0 ∧
    ∀ y ∈ Set.Icc (0 : ℝ) 1, IsOptimalPrice A l r d ![y]

end MathlibExt.Biology.Dynamics.SystemsBiology.ExtendedFba
