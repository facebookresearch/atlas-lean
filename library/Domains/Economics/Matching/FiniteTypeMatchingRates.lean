/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix

/-!
# Meeting rates and the population equation for finitely many types

The meeting rate for an ordered pair of types depends continuously on the population
distribution. Multiplying by the share of the first type gives a flow. This flow is symmetric
in the pair and Lipschitz on the simplex in the Euclidean norm.

A type can change spontaneously or after a meeting. These two contributions determine
the off-diagonal transition rates. Each row sums to zero. A population path starts at the
given distribution and evolves by multiplying its row vector by the current rate matrix.
The time derivative at zero is taken from the right.

## References

* [D. Duffie, L. Qiao and Y. Sun, *Continuous time random matching* (2025), §2,
  pp. 1757–1759, parameters (i)–(iv), footnote 10 and equations (1)–(2)][duffie2025matching].
-/
