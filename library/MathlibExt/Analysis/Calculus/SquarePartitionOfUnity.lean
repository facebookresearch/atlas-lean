/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBall

/-!
# Smooth square partitions of unity on Euclidean space

In IMS localization, each cutoff multiplies the wave function before and after the
Laplacian acts. The coefficient of the original Laplacian is therefore the sum of
the squared cutoffs. Equation (11.12) in Teschl sets this coefficient to one at
every point of $\mathbb{R}^n$.

The cutoffs here form a finite family of smooth real-valued functions. They may
take negative values. Smoothness applies to each cutoff itself, including at its
zeros. Neither compact support nor a prescribed open cover is required.

## References

* [G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., AMS Graduate Studies
  in Mathematics 157 (2014), §11.2, Lemma 11.3, hypothesis (11.12) and localization
  formula (11.13), p. 279][teschl2014mathematical].
-/

open MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBallWanted (Rn)
open scoped ContDiff

namespace EuclideanSpace

/-- **Real cutoffs with sum of squares one.** A finite family of real functions on
$\mathbb{R}^n$ forms a square partition of unity when each function is smooth on the
whole space and $\sum_j \varphi_j(x)^2 = 1$ at every point $x$. The individual
functions may take negative values.

Source: [G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., AMS Graduate
Studies in Mathematics 157 (2014), §11.2, Lemma 11.3, hypothesis (11.12),
p. 279][teschl2014mathematical]. Here the real codomain is explicit and an arbitrary
finite index type replaces the numbering $1,\ldots,m$. -/
@[expose] public def IsSquarePartitionOfUnity {ι : Type*} [Fintype ι] {n : ℕ}
    (φ : ι → Rn n → ℝ) : Prop :=
  (∀ j, ContDiff ℝ ∞ (φ j)) ∧ ∀ x, ∑ j, (φ j x) ^ 2 = 1

end EuclideanSpace
