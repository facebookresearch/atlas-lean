/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.InfiniteTransversalsSpannedHyperplanes
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Saturation of a hyperplane by a point set

`IsSaturatedHyperplane` counts the distinct codimension-one flats spanned inside a hyperplane.

## References

* [T. Do, *Extending Erdős–Beck's theorem to higher dimensions*][do2018extending]
-/

namespace MathlibExt.Geometry

open InfiniteTransversalsSpannedHyperplanesWanted.ITSP

/-- **Saturation of a hyperplane by a point set.** In dimension $d \ge 2$, an affine hyperplane
$H$ is $\gamma$-saturated by a finite set $S \subseteq \mathbb{R}^d$ for $\gamma > 0$ if the
nonempty subsets of $S \cap H$ span at least $\gamma |S \cap H|^{d-1}$ distinct affine subspaces
of dimension $d-2$.

Source: [T. Do, *Extending Erdős–Beck's theorem to higher dimensions*
(Definition 1.3, p. 2)][do2018extending], with $k = d-1$. -/
@[expose] public def IsSaturatedHyperplane {d : ℕ} (S : Set (Fin d → ℝ))
    (H : AffineSubspace ℝ (Fin d → ℝ)) (γ : ℝ) : Prop :=
  2 ≤ d ∧ S.Finite ∧ IsAffineHyperplane d H ∧ 0 < γ ∧
    let points := S ∩ (H : Set (Fin d → ℝ))
    -- The empty span also has direction of rank zero, but is not a point when `d = 2`.
    let flats := {F : AffineSubspace ℝ (Fin d → ℝ) | Module.finrank ℝ F.direction = d - 2 ∧
      ∃ T ⊆ points, T.Nonempty ∧ affineSpan ℝ T = F}
    γ * (points.ncard : ℝ) ^ (d - 1) ≤ flats.ncard

end MathlibExt.Geometry
