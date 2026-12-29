/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Total boundedness from separating maps

A map can distinguish points at a chosen resolution without distinguishing every
pair of distinct points. For each `ε > 0`, consider a map `P` from a metric space
`X` into a metric space `Y` and a threshold `δ > 0` such that
`dist (P x) (P y) < δ` implies `dist x y < ε` for every pair in `X`.

If such a map with totally bounded range exists at every resolution, then `X`
is totally bounded. The target space, map and threshold may all depend on `ε`.
The range may be infinite, and the map need not be continuous.

The paper uses finite covers by sets of bounded diameter. Its diameter bound
allows equality, whereas the distance test above is strict. The metric formulation
here uses finite covers by open balls.

## References

- [Harald Hanche-Olsen and Helge Holden, *The Kolmogorov–Riesz Compactness Theorem*,
  Expositiones Mathematicae 28 (2010), 385–394 (arXiv:0906.4883v2, §2,
  cover convention on p. 1 and Lemma 1 on p. 2)][hancheolsen2010kolmogorovriesz].
-/
