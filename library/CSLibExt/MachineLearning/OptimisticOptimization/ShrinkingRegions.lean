/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OptimisticOptimization.TreeOfCoverings
public import MathlibExt.Topology.MetricSpace.Dissimilarity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Geometrically shrinking regions of a tree of coverings

The regions `P h i` of a tree of coverings shrink geometrically for a dissimilarity `ℓ`, with
constants `ν₁`, `ρ` and `ν₂`, if, at every depth `h`, the region of each node has all its pairs of
points at dissimilarity at most `ν₁ * ρ ^ h`, and contains a chosen center together with the open
ball of radius `ν₂ * ρ ^ h` around it, these balls being pairwise disjoint at each depth. The
HOO algorithm for `X`-armed bandits is analysed under this assumption.

## Main definitions

* `TreeOfCoverings.ShrinksGeometrically T ℓ ν₁ ρ ν₂`: the three conditions, with real powers
  `ρ ^ (h : ℝ)`.

## Main statements

* `TreeOfCoverings.ShrinksGeometrically.region_nonempty`: every region is then nonempty.
* `TreeOfCoverings.ShrinksGeometrically.ediam_le`: the diameter of the region of `(h, i)` is at
  most `ν₁ * ρ ^ h`.

## Conventions

Nodes are indexed from `0`, as in `TreeOfCoverings`: the nodes of depth `h` are `i : Fin (2 ^ h)`,
the source's `1 ≤ i ≤ 2 ^ h` being `i - 1`. The powers `ρ ^ h` are real powers, `ρ ^ (h : ℝ)`.

## References

* S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine
  Learning Research 12 (2011), 1655–1695, Section 4.1, Assumption A1 and Examples 1–2.
-/

@[expose] public section

open Set Function

namespace Cslib.MachineLearning.OptimisticOptimization

namespace TreeOfCoverings

variable {X : Type*} [MeasurableSpace X] (T : TreeOfCoverings X) (ℓ : Dissimilarity X)

/-- **Geometrically shrinking regions.** For a tree of coverings `T` of a measurable space `X`, a
dissimilarity `ℓ` on `X` and constants `ν₁`, `ρ` and `ν₂`, the regions shrink geometrically with
constants `ν₁`, `ρ` and `ν₂` if, for every depth `h : ℕ`:

1. `ℓ x y ≤ ν₁ * ρ ^ h` for all `x, y ∈ T.region h i`, for every node `i : Fin (2 ^ h)`;
2. for every node `i` of depth `h` there is a point `c i ∈ T.region h i` with
   `ℓ.ball (c i) (ν₂ * ρ ^ h) ⊆ T.region h i`;
3. the balls `ℓ.ball (c i) (ν₂ * ρ ^ h)`, `i : Fin (2 ^ h)`, are pairwise disjoint.

The powers `ρ ^ h` are real powers, `ρ ^ (h : ℝ)`, and the nodes of depth `h` are indexed from
`0`, the source's `1 ≤ i ≤ 2 ^ h` being `i - 1`. Condition 1 bounds `ℓ` over all pairs of points of
the region; it gives `ℓ.ediam (T.region h i) ≤ ENNReal.ofReal (ν₁ * ρ ^ h)` (`ediam_le`).

Geometrically shrinking regions are defined for `ν₁ > 0`, `0 < ρ < 1` and `ν₂ > 0`; this
definition is stated for all real `ν₁`, `ρ` and `ν₂`, as an extension. -/
def ShrinksGeometrically (ν₁ ρ ν₂ : ℝ) : Prop :=
  ∀ h : ℕ,
    (∀ i : Fin (2 ^ h), ∀ x ∈ T.region h i, ∀ y ∈ T.region h i, ℓ x y ≤ ν₁ * ρ ^ (h : ℝ)) ∧
    ∃ c : Fin (2 ^ h) → X,
      (∀ i, c i ∈ T.region h i ∧ ℓ.ball (c i) (ν₂ * ρ ^ (h : ℝ)) ⊆ T.region h i) ∧
      Pairwise (Disjoint on fun i ↦ ℓ.ball (c i) (ν₂ * ρ ^ (h : ℝ)))

variable {T ℓ} {ν₁ ρ ν₂ : ℝ}

/-- **Geometrically shrinking regions are nonempty.** Let `T` be a tree of coverings of a
measurable space `X` whose regions shrink geometrically for a dissimilarity `ℓ` with constants
`ν₁`, `ρ` and `ν₂`. Then every region `T.region h i` is nonempty. It holds for all real `ν₁`, `ρ`
and `ν₂`. -/
theorem ShrinksGeometrically.region_nonempty (hT : T.ShrinksGeometrically ℓ ν₁ ρ ν₂) (h : ℕ)
    (i : Fin (2 ^ h)) : (T.region h i).Nonempty :=
  let ⟨c, hc, _⟩ := (hT h).2
  ⟨c i, (hc i).1⟩

theorem ShrinksGeometrically.ediam_le (hT : T.ShrinksGeometrically ℓ ν₁ ρ ν₂) (h : ℕ)
    (i : Fin (2 ^ h)) : ℓ.ediam (T.region h i) ≤ ENNReal.ofReal (ν₁ * ρ ^ (h : ℝ)) :=
  ℓ.ediam_le_iff.2 fun x hx y hy ↦ ENNReal.ofReal_le_ofReal ((hT h).1 i x hx y hy)

end TreeOfCoverings

end Cslib.MachineLearning.OptimisticOptimization
