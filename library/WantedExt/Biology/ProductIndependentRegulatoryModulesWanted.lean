/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Set.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Domains.Biology.Dynamics.SystemsBiology
public import Domains.Biology.Dynamics.LaplacianDynamicsMatrixTree
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Product theorem for independent regulatory modules -/

@[expose] public section

namespace WantedExt.Biology.ProductIndependentRegulatoryModulesWanted

open Matrix
open WantedExt.Biology.LaplacianDynamicsMatrixTreeWanted
open MathlibExt.Biology.Dynamics.SystemsBiology
open scoped BigOperators

/-- Independent transitions change one coordinate and retain that module's rate.
Parallel edge labels are represented by their summed rates, as in `laplacian`. -/
def independentRates {V U : Type*} [DecidableEq V] [DecidableEq U]
    (W : V → V → ℝ) (Z : U → U → ℝ) (p q : V × U) : ℝ :=
  (if p.2 = q.2 then W p.1 q.1 else 0) +
    (if p.1 = q.1 then Z p.2 q.2 else 0)

/-- A normalized nonnegative steady-state microstate distribution. -/
def IsSteadyProbability {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (u : V → ℝ) : Prop :=
  (∀ i, 0 ≤ u i) ∧ (∑ i, u i) = 1 ∧ laplacian W *ᵥ u = 0

/-- Products of the existing terminal-component tree-weight vectors. -/
noncomputable def terminalProducts {V U : Type*}
    [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U]
    (W : V → V → ℝ) (Z : U → U → ℝ)
    (t : {C : Set V // IsTerminal W C} × {D : Set U // IsTerminal Z D})
    (p : V × U) : ℝ :=
  terminalBasis W t.1.val p.1 * terminalBasis Z t.2.val p.2

/-- **Product theorem for independent regulatory modules.** The factors have finite,
nonempty state spaces, nonnegative summed transition rates, and no self-transitions.
The product graph has exactly the one-coordinate transitions of `independentRates`,
whose labels do not depend on the other coordinate. No equilibrium or detailed-balance
assumption is made.

Products of terminal-component tree-weight vectors form a basis of the product
Laplacian's kernel, and every steady state has a unique expansion in these products. If
both factors are strongly connected, the product is strongly connected; the product of
their matrix-tree vectors is a basis vector of its one-dimensional kernel. In that case
each factor and the product have a unique steady-state probability distribution, and
these distributions factorize coordinatewise. Without strong connectivity, mixtures need
not factorize: if each factor has at least two terminal components, a nonfactorizing
steady-state probability distribution exists.

The source does not prove that a nonfactorizing steady-state probability distribution
exists when each factor has at least two terminal components; that clause is derived
here.

Source: T. Ahsendorf, F. Wong, R. Eils, J. Gunawardena, "A framework for modelling gene
regulation which accommodates non-equilibrium mechanisms", BMC Biology (2014), Results,
"Independence and the product theorem", Equation 14, Figure 9, and Additional file 1 B,
https://doi.org/10.1186/s12915-014-0102-4. -/
theorem_wanted product_theorem_independent_regulatory_modules
    {V U : Type*} [Fintype V] [Fintype U]
    [DecidableEq V] [DecidableEq U] [Nonempty V] [Nonempty U]
    (W : V → V → ℝ) (Z : U → U → ℝ)
    (hW_diag : ∀ i, W i i = 0) (hZ_diag : ∀ j, Z j j = 0)
    (hW_nonneg : ∀ i j, 0 ≤ W i j) (hZ_nonneg : ∀ i j, 0 ≤ Z i j) :
    (∃ b : Module.Basis
        ({C : Set V // IsTerminal W C} × {D : Set U // IsTerminal Z D}) ℝ
        (LinearMap.ker (Matrix.mulVecLin (laplacian (independentRates W Z)))),
      ∀ t, (b t : V × U → ℝ) = terminalProducts W Z t) ∧
    (∀ u : V × U → ℝ, laplacian (independentRates W Z) *ᵥ u = 0 ↔
      ∃! a : ({C : Set V // IsTerminal W C} × {D : Set U // IsTerminal Z D}) →₀ ℝ,
        Finsupp.linearCombination ℝ (terminalProducts W Z) a = u) ∧
    (IsIrreducible (rateMatrix W) → IsIrreducible (rateMatrix Z) →
      IsIrreducible (rateMatrix (independentRates W Z)) ∧
      (∃ b : Module.Basis (Fin 1) ℝ
          (LinearMap.ker (Matrix.mulVecLin (laplacian (independentRates W Z)))),
        (b 0 : V × U → ℝ) =
          fun p => treeWeight (rateMatrix W) p.1 * treeWeight (rateMatrix Z) p.2) ∧
      (∃! u : V → ℝ, IsSteadyProbability W u) ∧
      (∃! u : U → ℝ, IsSteadyProbability Z u) ∧
      (∃! u : V × U → ℝ, IsSteadyProbability (independentRates W Z) u) ∧
      ∀ (uG : V → ℝ) (uH : U → ℝ) (u : V × U → ℝ),
        IsSteadyProbability W uG → IsSteadyProbability Z uH →
        IsSteadyProbability (independentRates W Z) u →
        ∀ i j, u (i, j) = uG i * uH j) ∧
    ((∃ C₁ C₂ : Set V, IsTerminal W C₁ ∧ IsTerminal W C₂ ∧ C₁ ≠ C₂) →
      (∃ D₁ D₂ : Set U, IsTerminal Z D₁ ∧ IsTerminal Z D₂ ∧ D₁ ≠ D₂) →
      ∃ u : V × U → ℝ, IsSteadyProbability (independentRates W Z) u ∧
        ¬ ∃ (uG : V → ℝ) (uH : U → ℝ), ∀ i j, u (i, j) = uG i * uH j)

end WantedExt.Biology.ProductIndependentRegulatoryModulesWanted
