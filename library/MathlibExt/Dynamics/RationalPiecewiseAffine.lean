/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Setoid.Partition

/-!
# Rational piecewise affine maps

A finite partition of the real input space determines which affine formula applies
at each point. A finite system of affine inequalities describes each piece.
The coefficients in both the inequalities and the formulas are rational, including
the constant terms. The input and output dimensions may differ.

The ATLAS formulation takes both dimensions to be positive. Each inequality can
be strict or weak, so a piece can include one boundary face and exclude another.
Every point, including each boundary point, belongs to exactly one piece.
Continuity across pieces is not required.

## References

* [B. Poonen, *Undecidable problems: a sampler*, in *Interpreting Gödel: Critical Essays*,
  Cambridge University Press, 2014 (arXiv:1204.0299v2, §10.1, p. 17,
  opening paragraph)][poonen2014undecidable].
-/
