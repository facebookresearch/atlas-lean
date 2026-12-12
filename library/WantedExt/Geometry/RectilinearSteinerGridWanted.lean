/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.RectilinearSteinerGrid

/-!
# Optimal rectilinear Steiner trees on a Hanan grid

Source: M. Hanan, *On Steiner's problem with rectilinear distance* (1966),
<https://doi.org/10.1137/0114025> (plane); T. L. Snyder, *On the exact location of Steiner
points in general dimension* (1992), <https://doi.org/10.1137/0221013> (dimension at least two).
See also S. A. Chowdhury et al., *Bioinformatics* 29 (2013), §2.3, Theorem 1 and Algorithm 1,
<https://doi.org/10.1093/bioinformatics/btt205>. In one dimension the sorted terminals already
span the interval between the extremes; in dimension zero there is just one point.
-/

namespace RectilinearSteiner

/-- **Hanan–Snyder grid theorem, in exhaustive-subset form.** For a nonempty finite set of
terminals in real coordinate space with the ℓ¹ metric, taking the least MST length over every
subset of nonterminal grid intersections attains the minimum over *all* finite Steiner trees,
including those with arbitrary off-grid real coordinates. Terminals may be internal vertices.
Equivalently there exists a globally optimal tree all of whose vertices lie on the grid. -/
public theorem_wanted hananGrid_minimum {d : ℕ} (S : Finset (Fin d → ℝ)) (hS : S.Nonempty) :
    IsLeast (steinerCosts S) (exhaustiveLength S hS)

end RectilinearSteiner
