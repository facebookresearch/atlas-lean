/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bounded radial modes in a sector

Let the sector have opening angle α > 0, and fix a positive integer n and a radius a > 0.
For ν = nπ/α, consider the radial factor R(r) = A r^ν + B r^(−ν) with real coefficients.
A bound on |R| throughout (0, a) forces B = 0. A bound on |R| throughout (a, ∞) forces
A = 0. Each condition concerns just one end of the radial range.

## References

* [V. Ivrii, *Partial Differential Equations* (§6.5.2, p. 233, (6.5.13) and cases (a)–(b)
  following (6.5.14))][ivrii2021pde].
-/
