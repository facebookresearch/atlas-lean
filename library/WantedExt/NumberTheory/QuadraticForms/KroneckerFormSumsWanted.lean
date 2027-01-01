/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import MathlibExt.NumberTheory.QuadraticForms.GaussClassNumber
public import MathlibExt.NumberTheory.QuadraticForms.KroneckerFormSums
public import MathlibExt.NumberTheory.QuadraticForms.Reduced
public import MathlibExt.NumberTheory.QuadraticForms.ThreeSquares

/-!
# Gauss's three-square formula

The weighted Kronecker sums and the unweighted Hurwitz class number are evaluated in
`MathlibExt.NumberTheory.QuadraticForms.KroneckerFormSums`. This module records small values
and asks for a proof of the three-square formula.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Class numbers of the discriminants $-3$, $-4$ and $-12$.** The Gauss class numbers satisfy
$h(-3) = h(-4) = h(-12) = 1$, and the unweighted Hurwitz class number satisfies $H(-12) = 2$.

Source: Zafer Selcuk Aygin and Kenneth S. Williams, *A Note on the Evaluation of Two
Arithmetic Functions of Kronecker*, INTEGERS 26 (2026), Article A29, Section 1. -/
public theorem gaussClassNumber_small :
    gaussClassNumber (-3) = 1 ∧ gaussClassNumber (-4) = 1 ∧ gaussClassNumber (-12) = 1 ∧
      unweightedHurwitzClassNumber (-12) = 2 := by
  set_option maxRecDepth 100000 in with_unfolding_all decide

/-- **Kronecker's sums at $n = 1$ and $n = 3$.** Kronecker's sums $F_o$ and $F_e$ satisfy
$F_o(1) = 1/2$, $F_e(1) = 0$, $F_o(3) = 1$ and $F_e(3) = 1/3$.

Source: Zafer Selcuk Aygin and Kenneth S. Williams, *A Note on the Evaluation of Two
Arithmetic Functions of Kronecker*, INTEGERS 26 (2026), Article A29, equations (4)
and (5). -/
public theorem kroneckerF_small :
    kroneckerFOdd 1 = 1 / 2 ∧ kroneckerFEven 1 = 0 ∧ kroneckerFOdd 3 = 1 ∧
      kroneckerFEven 3 = 1 / 3 := by
  set_option maxRecDepth 100000 in with_unfolding_all decide

/-- **Small values of the discriminant $d(\alpha, g)$ and the multiplier $\ell(d, h)$.** The
discriminant attached to $n = 2^\alpha g h^2$ satisfies $d(0, 1) = -4$, $d(0, 3) = -3$ and
$d(1, 1) = -8$, and Kronecker's class-number multiplier satisfies $\ell(-4, 1) = 1$ and
$\ell(-4, 3) = 5$.

Source: Zafer Selcuk Aygin and Kenneth S. Williams, *A Note on the Evaluation of Two
Arithmetic Functions of Kronecker*, INTEGERS 26 (2026), Article A29, Section 1. -/
public theorem kroneckerDiscriminant_kroneckerClassMultiplier_small :
    kroneckerDiscriminant 0 1 = -4 ∧ kroneckerDiscriminant 0 3 = -3 ∧
      kroneckerDiscriminant 1 1 = -8 ∧ kroneckerClassMultiplier (-4) 1 = 1 ∧
      kroneckerClassMultiplier (-4) 3 = 5 := by
  set_option maxRecDepth 100000 in with_unfolding_all decide


end

end MetaMathlibExt
