/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.DissipativeSystem
public import MathlibExt.Analysis.Numerical.GStability

/-!
# Contractivity of G-stable one-leg methods

A multistep solver starts from a block of values. To measure the effect of perturbing
those values, compare two numerical solutions of the same autonomous dissipative system
at a common positive step size. The matrix witnessing G-stability gives a norm on the
block of their last $k$ differences, ordered from newest to oldest. Advancing the block
by one step cannot increase this norm.

The one-leg convention in `LinearMultistepData.IsOneLegStep` normalizes both characteristic
polynomials by the nonzero value $s = \sigma(1)$ before applying the one-leg formula.
This keeps the comparison independent of a common rescaling of the method's coefficients.

## References

* [E. Süli, *Numerical Solution of Ordinary Differential Equations*, University of Oxford
  (2 March 2022, §5, Definition 15, (93) and (96) on p. 60, Definition 17 and the
  contractivity calculation on pp. 61–62)][suli2022numerical].
-/
