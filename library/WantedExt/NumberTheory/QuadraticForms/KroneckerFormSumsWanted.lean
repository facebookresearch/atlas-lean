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

/-- **Gauss's three-square formula after Aygin and Williams.** Let $n$, $\alpha$, $g$, $h$ be
natural numbers with $n = 2^\alpha g h^2$, where $g$ and $h$ are odd and $g$ is squarefree. Let
$d$ be the Kronecker discriminant of $(\alpha, g)$, namely $d = -4g$ if $\alpha$ is even and
$g \equiv 1 \pmod 4$, $d = -g$ if $\alpha$ is even and $g \equiv 3 \pmod 4$, and $d = -8g$ if
$\alpha$ is odd. Put $L = \ell(d, h) \, h(d)$, where $\ell(d, h)$ is the Kronecker class
multiplier and $h(d)$ is the Gauss class number of $d$, and let $r_3(n)$ be the number of ordered
triples $(x, y, z)$ of integers with $x^2 + y^2 + z^2 = n$. Then: if $\alpha$ is even and $g = 1$,
then $r_3(n) = 6L$; if $\alpha$ is even and $g = 3$, then $r_3(n) = 8L$; if $\alpha$ is even,
$g \equiv 1 \pmod 4$ and $g \ne 1$, then $r_3(n) = 12L$; if $\alpha$ is even, $g \equiv 3 \pmod 8$
and $g \ne 3$, then $r_3(n) = 24L$; if $\alpha$ is even and $g \equiv 7 \pmod 8$, then
$r_3(n) = 0$; and if $\alpha$ is odd, then $r_3(n) = 12L$.

Source: Zafer Selcuk Aygin and Kenneth S. Williams, *A Note on the Evaluation of Two
Arithmetic Functions of Kronecker*, INTEGERS 26 (2026), Article A29, Theorem 1
(`integers-2026-A29-thm-1`). -/
public theorem_wanted threeSquareRepresentationCount_eq_kronecker_classNumber
    (n α g h : ℕ) (hn : n = 2 ^ α * g * h ^ 2) (hg : Odd g) (hgsq : Squarefree g)
    (hh : Odd h) :
    let L : ℤ := kroneckerClassMultiplier (kroneckerDiscriminant α g) h *
      gaussClassNumber (kroneckerDiscriminant α g)
    let r : ℤ := Nat.threeSquareRepresentationCount n
    (Even α → g = 1 → r = 6 * L) ∧
    (Even α → g = 3 → r = 8 * L) ∧
    (Even α → g % 4 = 1 → g ≠ 1 → r = 12 * L) ∧
    (Even α → g % 8 = 3 → g ≠ 3 → r = 24 * L) ∧
    (Even α → g % 8 = 7 → r = 0) ∧
    (Odd α → r = 12 * L)

end

end MetaMathlibExt
