/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# Generator of a change of phase coordinates

A local change of phase coordinates `(p, q) ↦ (P, Q)` has a generating function `S` when, on the
graph of the change, the differential of `S` is the difference `p · dq - P · dQ` of the old and
new momentum one-forms.

## Main definitions

* `IsPhaseCoordinateGenerator`: a scalar function generates a local change of phase coordinates.

## Conventions

The momentum one-forms are covector fields on the coordinate space, given at each point by
`momentumForm`.

## References

* [Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*
  (§8.4, p. 243, (8.57)–(8.59)) (not read; unverified)][teschl2012ode]
-/

@[expose] public section

namespace PhyslibExt.ClassicalMechanics.PhaseCoordinateGenerator

-- The momentum one-form `p · dq = ∑ᵢ pᵢ dqᵢ` at a point `x = (p, q)` of phase space: the
-- covector `(δp, δq) ↦ ∑ᵢ pᵢ δqᵢ`.
noncomputable def momentumForm {n : ℕ} (x : (Fin n → ℝ) × (Fin n → ℝ)) :
    ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] ℝ :=
  ∑ i, x.1 i • (ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))

-- The difference `p · dq - P · dQ` of the old and new momentum one-forms at a point
-- `((p, q), (P, Q))` of the product of the old and new phase spaces.
noncomputable def momentumFormDifference {n : ℕ}
    (z : ((Fin n → ℝ) × (Fin n → ℝ)) × ((Fin n → ℝ) × (Fin n → ℝ))) :
    (((Fin n → ℝ) × (Fin n → ℝ)) × ((Fin n → ℝ) × (Fin n → ℝ))) →L[ℝ] ℝ :=
  (momentumForm z.1).comp (ContinuousLinearMap.fst ℝ _ _) -
    (momentumForm z.2).comp (ContinuousLinearMap.snd ℝ _ _)

attribute [nolint docBlame] momentumForm momentumFormDifference

/-- **Generator of a change of phase coordinates.** Write $(p, q)$ for old momenta and positions
and $(P, Q)$ for new ones, all in $\mathbb{R}^n$, a point of phase space being the pair
$(p, q)$. A local change of phase coordinates $(P, Q) = \varphi(p, q)$ is a homeomorphism `φ`
between open subsets of phase space (an `OpenPartialHomeomorph`); its graph is the set of points
$((p, q), \varphi(p, q))$ with $(p, q)$ in the source of `φ`. A scalar function `S` on the
product of the old and new phase spaces, of which only the values on the graph matter, is a
generating function of `φ` when, at every point $x = (p, q)$ of the source, with
$(P, Q) = \varphi(x)$, the change `φ` has a derivative $\varphi'$ at $x$ (`HasFDerivAt`) and the
differential of `S` along the graph is the difference of the two momentum one-forms,

$$dS = \sum_{i=1}^n p_i\,dq_i - \sum_{i=1}^n P_i\,dQ_i,$$

both sides evaluated on the tangent vectors $(\delta, \varphi'\delta)$ to the graph at
$(x, \varphi(x))$. That is, writing $\delta = (\delta p, \delta q)$ and
$\varphi'\delta = (\delta P, \delta Q)$, the map $y \mapsto S(y, \varphi(y))$ has the derivative
$\delta \mapsto \sum_i p_i\,\delta q_i - \sum_i P_i\,\delta Q_i$ at $x$
(`momentumFormDifference`, built from the momentum one-form `momentumForm`). The four groups of
coordinates are not treated as independent: `S` is differentiated only along the graph.

Source: [Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*
(§8.4, p. 243, (8.57)–(8.59)) (not read; unverified)][teschl2012ode]. -/
def IsPhaseCoordinateGenerator {n : ℕ}
    (φ : OpenPartialHomeomorph ((Fin n → ℝ) × (Fin n → ℝ)) ((Fin n → ℝ) × (Fin n → ℝ)))
    (S : ((Fin n → ℝ) × (Fin n → ℝ)) × ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ) : Prop :=
  ∀ x ∈ φ.source, ∃ φ' : ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)),
    HasFDerivAt φ φ' x ∧
      HasFDerivAt (fun y => S (y, φ y))
        ((momentumFormDifference (x, φ x)).comp ((ContinuousLinearMap.id ℝ _).prod φ')) x

end PhyslibExt.ClassicalMechanics.PhaseCoordinateGenerator
