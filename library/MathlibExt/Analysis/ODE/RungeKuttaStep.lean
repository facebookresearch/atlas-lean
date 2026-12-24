/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.ImplicitRungeKutta

/-! # Derivative stages and legal Runge–Kutta updates

The derivative-stage and stage-state formulations have the same solutions,
without an existence or uniqueness assumption. The one-step relation has
an output for each solution, not a prescribed output for every tableau.

Source: Kressner, *Advanced Numerical Analysis*,
<https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>,
§3.2, Definition 3.7 and (3.10)–(3.11).
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.ODE.ImplicitRungeKutta.ButcherTableau

variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T : ButcherTableau s} {f : ℝ → E → E} {t h : ℝ} {y z : E}

/-- Reconstruct the state in each row from a tuple of derivative stages.
This map need not be injective on arbitrary tuples.

Source: Kressner, <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>,
§3.2, p. 35, the reconstruction display immediately before (3.10). -/
def statesOfDerivatives (T : ButcherTableau s) (y : E) (h : ℝ) (k : Fin s → E) : Fin s → E :=
  fun i => y + h • ∑ j, T.a i j • k j

/-- Evaluate the derivative of each stage at its own node and state.

Source: Kressner, <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>,
§3.2, immediately before Theorem 3.8. -/
def derivativesOfStates (T : ButcherTableau s) (f : ℝ → E → E) (t h : ℝ) (g : Fin s → E) :
    Fin s → E := fun i => f (t + T.c i * h) (g i)

/-- The source's stage equations, with derivatives as unknowns: evaluate
at the states reconstructed from those same derivatives.

Source: Kressner, <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>,
§3.2, Definition 3.7. -/
def IsDerivativeSolution (T : ButcherTableau s) (f : ℝ → E → E) (t : ℝ) (y : E) (h : ℝ)
    (k : Fin s → E) : Prop := ∀ i, k i = T.derivativesOfStates f t h (T.statesOfDerivatives y h k) i

/-- The update expressed in derivative stages with weights `b`.
It is a legal update when the supplied derivatives solve the stage equations.

Source: Kressner, <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>,
§3.2, Definition 3.7. -/
def derivativeStep (T : ButcherTableau s) (y : E) (h : ℝ) (k : Fin s → E) : E :=
  y + h • ∑ i, T.b i • k i

/-- A step to `z` is certified by a tuple solving the stage-state equations
whose update is `z`. No solution is chosen, and no solvability is assumed.

Derived here as the relation of admissible updates for a general tableau.

Source: Kressner, <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>,
§3.2, Definition 3.7 and (3.10)–(3.11). -/
def IsStep (T : ButcherTableau s) (f : ℝ → E → E) (t : ℝ) (y : E) (h : ℝ) (z : E) : Prop :=
  ∃ g, T.IsStageSolution f t y h g ∧ T.step f t y h g = z

/-- The stage-state equation reconstructs the same states from their
vector-field derivatives.

Derived here by assembling the row equations into a function equality.

Source: Kressner, <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>,
§3.2, p. 35, the reconstruction display before (3.10) and the fixed-point equation (3.10). -/
theorem IsStageSolution.statesOfDerivatives_eq {g : Fin s → E}
    (hg : T.IsStageSolution f t y h g) :
    T.statesOfDerivatives y h (T.derivativesOfStates f t h g) = g :=
  funext fun i => (hg i).symm

/-- A derivative solution is recovered by evaluating the field on its
reconstructed stages.

Derived here by reading the derivative fixed-point equation pointwise.

Source: Kressner, <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>,
§3.2, Definition 3.7, the reconstruction display before (3.10) on p. 35,
and the relation `kᵢ = f(t₀ + cᵢ h, gᵢ)` on p. 36. -/
theorem IsDerivativeSolution.derivativesOfStates_eq {k : Fin s → E}
    (hk : T.IsDerivativeSolution f t y h k) :
    T.derivativesOfStates f t h (T.statesOfDerivatives y h k) = k :=
  funext fun i => (hk i).symm

/-- Evaluating a stage-state solution gives a derivative-stage solution.

Derived here using reconstruction of the stage states.

Source: Kressner, <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>,
§3.2, Definition 3.7, the reconstruction display and (3.10) on p. 35,
and the stage-derivative equivalence on p. 36. -/
theorem IsStageSolution.isDerivativeSolution {g : Fin s → E} (hg : T.IsStageSolution f t y h g) :
    T.IsDerivativeSolution f t y h (T.derivativesOfStates f t h g) := by
  intro i
  rw [hg.statesOfDerivatives_eq]

/-- Reconstructing the states of a derivative-stage solution solves the
stage-state equations, without any restriction on the step size.

Derived here using the derivative fixed-point equation.

Source: Kressner, <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>,
§3.2, Definition 3.7, the reconstruction display and (3.10) on p. 35,
and the stage-derivative equivalence on p. 36. -/
theorem IsDerivativeSolution.isStageSolution {k : Fin s → E}
    (hk : T.IsDerivativeSolution f t y h k) :
    T.IsStageSolution f t y h (T.statesOfDerivatives y h k) := by
  intro i
  change T.statesOfDerivatives y h k i =
    T.statesOfDerivatives y h (T.derivativesOfStates f t h (T.statesOfDerivatives y h k)) i
  rw [hk.derivativesOfStates_eq]

/-- The two formulations are in bijection on their solution sets, even
when both are empty or when they contain several different solutions.

Derived here from the two inverse identities on solutions.

Source: Kressner, <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>,
§3.2, Definition 3.7 and the equivalence following (3.11). -/
def stageSolutionEquiv (T : ButcherTableau s) (f : ℝ → E → E) (t : ℝ) (y : E) (h : ℝ) :
    {g // T.IsStageSolution f t y h g} ≃ {k // T.IsDerivativeSolution f t y h k} where
  toFun g := ⟨T.derivativesOfStates f t h g.1, g.2.isDerivativeSolution⟩
  invFun k := ⟨T.statesOfDerivatives y h k.1, k.2.isStageSolution⟩
  left_inv g := Subtype.ext g.2.statesOfDerivatives_eq
  right_inv k := Subtype.ext k.2.derivativesOfStates_eq

/-- The legal steps are exactly the updates from derivative-stage
solutions. Corresponding solution tuples give the same update.

Derived here by applying the solution equivalence to each witness.

Source: Kressner, <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>,
§3.2, Definition 3.7 and (3.10)–(3.11). -/
theorem isStep_iff_derivatives : T.IsStep f t y h z ↔
    ∃ k, T.IsDerivativeSolution f t y h k ∧ T.derivativeStep y h k = z := by
  constructor
  · rintro ⟨g, hg, hz⟩
    exact ⟨T.derivativesOfStates f t h g, hg.isDerivativeSolution, hz⟩
  · rintro ⟨k, hk, hz⟩
    refine ⟨T.statesOfDerivatives y h k, hk.isStageSolution, ?_⟩
    change T.derivativeStep y h (T.derivativesOfStates f t h (T.statesOfDerivatives y h k)) = z
    rw [hk.derivativesOfStates_eq, hz]

/-- For a strictly lower-triangular tableau, each step has exactly one
legal output, for any nodes, field and real step size.

Derived here from the pinned forward-substitution and uniqueness theorems.

Source: Kressner, <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>,
§3.2, discussion of forward substitution before Definition 3.7. -/
theorem existsUnique_isStep (hA : T.IsExplicit) : ∃! z, T.IsStep f t y h z := by
  obtain ⟨g, hg, huniq⟩ := T.existsUnique_isStageSolution f t y h hA
  refine ⟨T.step f t y h g, ⟨g, hg, rfl⟩, ?_⟩
  rintro z ⟨g', hg', rfl⟩
  rw [huniq g' hg']

end MathlibExt.Analysis.ODE.ImplicitRungeKutta.ButcherTableau
