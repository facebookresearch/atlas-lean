/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExtTest.Algebra.Category.CommAlgCat.PolynomialTowerIntegralGrades.MixedGrade
public import MathlibExtTest.Algebra.Category.CommAlgCat.PolynomialTowerIntegralGrades.RelativeBoundary
public import MathlibExtTest.Algebra.Category.CommAlgCat.PolynomialTowerIntegralGrades.BaseBoundary

/-!
# Nonzero actual polynomial-tower quotient grades over the integers

The original tower is ℤ→ℤ[X0,X1]→ℤ[X0,X1][Y0,Y1], with the native variable
presentations. The original base inclusion and relative projection commute
with the actual ordinary form coordinates. In total weight1 the zero base
weight and zero relative weight pieces are both genuine regular-module
factors. In total weight2 the actual (1,1)-quotient grade is nonzero, detected
as1 through the original native differential bases.

These are computations of actual module filtration quotients and original
form maps, not supplied graded-piece or spectral-page certificates.
No Jacobi–Zariski convergence assertion is made.
Source proposal; native verification is unexecuted.
-/

