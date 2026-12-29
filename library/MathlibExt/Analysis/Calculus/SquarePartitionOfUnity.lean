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
