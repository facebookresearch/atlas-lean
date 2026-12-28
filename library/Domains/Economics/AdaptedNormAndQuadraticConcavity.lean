/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.BasicEconomy
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-!
# Adapted norms and quadratic concavity in a basic economy

We test a real seminorm for definiteness rather than installing its topology on the
commodity space. Derivatives therefore still use the original continuous dual. As in
the basic economy, a utility is a total function examined only on the positive cone.
The ray derivative condition includes membership of its base point in that cone.
-/

@[expose] public section

namespace Economics.BasicEconomy

open WantedExt.Economics.BasicEconomyWanted

/-- In a basic economy with utility profile `u` and endowments `e`, a seminorm `p` is
an adapted norm for a utility `U` on `Y` if it separates points and induces the original
topology on the order interval `I` from zero to the total endowment. In addition, `Y`
must lie in the positive cone and `U` must have a continuous linear derivative `D x`
at each `x ∈ Y`, computed from the right along rays staying in the cone. There must be
real constants `B, C` with `|D x z| ≤ B p(z)` for all `x ∈ Y` and `z ∈ X`, and
`|D x z - D y z| ≤ C p(x - y)` for all `x, y ∈ Y` and `z ∈ I`.
The basicness proof fixes the economic setting; the tests use only the commodity space
and total endowment, and `U` need not be a member of the profile.

Source: [C. Shannon and W. R. Zame, *Quadratic Concavity and Determinacy of Equilibrium*
(§2, n. 6, p. 6; §3, definition on p. 9)][shannonZame1999quadratic]. -/
def IsAdaptedNormOn {m : ℕ} {X : Type*} [Lattice X] [AddCommGroup X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] [τ : TopologicalSpace X]
    [T2Space X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    {u : Fin m → X → ℝ} {e : Fin m → X} (_hbasic : (basicEconomyPredicates m X u e).IsBasic)
    (p : Seminorm ℝ X) (U : X → ℝ) (Y : Set X) : Prop :=
  let I := Set.Icc (0 : X) (totalEndowment m X e)
  let incl := fun x : I => (x : X)
  let τp := p.toAddGroupSeminorm.toSeminormedAddGroup.toUniformSpace.toTopologicalSpace
  (∀ x, p x = 0 → x = 0) ∧
    TopologicalSpace.induced incl τp = TopologicalSpace.induced incl τ ∧
    ∃ (D : X → X →L[ℝ] ℝ) (B C : ℝ),
      (∀ x ∈ Y, HasPositiveConeRayDerivAt X U (D x) x) ∧
      (∀ x ∈ Y, ∀ z : X, |D x z| ≤ B * p z) ∧
      ∀ x ∈ Y, ∀ y ∈ Y, ∀ z ∈ I, |D x z - D y z| ≤ C * p (x - y)

/-- A utility `U` is quadratically concave on `Y` with respect to a real seminorm `p`
if `p` is definite, `U` is concave on the entire positive cone, and `Y` lies in that
cone. At each `x ∈ Y` a continuous linear functional `D x` must give the right
derivatives along all rays staying in the cone. One `K > 0` must work for every pair
`x, y ∈ Y` in the bound `U y ≤ U x + D x (y - x) - K p(y - x)²`. No comparison of
topologies is required.

Source: [C. Shannon and W. R. Zame, *Quadratic Concavity and Determinacy of Equilibrium*
(§2, n. 6, p. 6; §3, definition on p. 10)][shannonZame1999quadratic]. -/
def IsQuadraticallyConcaveOn {X : Type*} [LE X] [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] (p : Seminorm ℝ X) (U : X → ℝ) (Y : Set X) : Prop :=
  (∀ x, p x = 0 → x = 0) ∧ ConcaveOn ℝ (positiveCone X) U ∧
    ∃ (D : X → X →L[ℝ] ℝ) (K : ℝ), 0 < K ∧
      (∀ x ∈ Y, HasPositiveConeRayDerivAt X U (D x) x) ∧
      ∀ x ∈ Y, ∀ y ∈ Y, U y ≤ U x + D x (y - x) - K * p (y - x) ^ 2

end Economics.BasicEconomy
