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

namespace MetaMathlibExt

@[expose] public section

/-- **Weight of a reduced binary quadratic form.** The weight of an integer triple $(a, b, c)$,
standing for the form $ax^2 + bxy + cy^2$, is $1/2$ if $a = c$ and $b = 0$, $1/3$ if
$a = b = c \ne 0$, and $1$ otherwise.

On reduced forms the weight is $1/2$ for $a(x^2 + y^2)$, $1/3$ for $a(x^2 + xy + y^2)$, and $1$
for every other form.

Source: Zafer Selcuk Aygin and Kenneth S. Williams, *A Note on the Evaluation of Two
Arithmetic Functions of Kronecker*, INTEGERS 26 (2026), Article A29, equation (3). -/
public def reducedFormWeight (q : ℤ × ℤ × ℤ) : ℚ :=
  if q.1 = q.2.2 ∧ q.2.1 = 0 then 1 / 2
  else if q.1 = q.2.1 ∧ q.2.1 = q.2.2 then 1 / 3 else 1

/-- **Kronecker's sum $F_o(n)$.** For a natural number $n$, $F_o(n)$ is the sum of the weights of
the reduced positive-definite integral binary quadratic forms $ax^2 + bxy + cy^2$ of
discriminant $b^2 - 4ac = -4n$ in which $a$ or $c$ is odd. Here a form is reduced when
$|b| \le a \le c$, with $b \ge 0$ whenever $|b| = a$ or $a = c$, and its weight is $1/2$ if
$a = c$ and $b = 0$, $1/3$ if $a = b = c$, and $1$ otherwise.

Source: Zafer Selcuk Aygin and Kenneth S. Williams, *A Note on the Evaluation of Two
Arithmetic Functions of Kronecker*, INTEGERS 26 (2026), Article A29, equation (4). -/
public def kroneckerFOdd (n : ℕ) : ℚ :=
  ∑ q ∈ (reducedFormsOfDiscriminant (-4 * n)).filter (fun q => Odd q.1 ∨ Odd q.2.2),
    reducedFormWeight q

/-- **Kronecker's sum $F_e(n)$.** For a natural number $n$, $F_e(n)$ is the sum of the weights of
the reduced positive-definite integral binary quadratic forms $ax^2 + bxy + cy^2$ of
discriminant $b^2 - 4ac = -4n$ in which $a$ and $c$ are both even. Here a form is reduced when
$|b| \le a \le c$, with $b \ge 0$ whenever $|b| = a$ or $a = c$, and its weight is $1/2$ if
$a = c$ and $b = 0$, $1/3$ if $a = b = c$, and $1$ otherwise.

Source: Zafer Selcuk Aygin and Kenneth S. Williams, *A Note on the Evaluation of Two
Arithmetic Functions of Kronecker*, INTEGERS 26 (2026), Article A29, equation (5). -/
public def kroneckerFEven (n : ℕ) : ℚ :=
  ∑ q ∈ (reducedFormsOfDiscriminant (-4 * n)).filter (fun q => Even q.1 ∧ Even q.2.2),
    reducedFormWeight q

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

/-- **Aygin–Williams evaluation of Kronecker's sums.** Let $n = 2^\alpha g h^2$ with $g$ and $h$
odd natural numbers and $g$ squarefree. Let $d = -4g$ if $\alpha$ is even and
$g \equiv 1 \pmod 4$, $d = -g$ if $\alpha$ is even and $g \equiv 3 \pmod 4$, and $d = -8g$ if
$\alpha$ is odd. Let $L = \ell(d, h) \cdot h(d)$, where $\ell(d, h)$ is Kronecker's class-number
multiplier and $h(d)$ is the Gauss class number of $d$, and for even $\alpha$ let
$t = 2^{\alpha/2}$. Then Kronecker's sums $F_o$ and $F_e$ satisfy:

- if $\alpha$ is even and $g = 1$, then $F_o(n) = \frac{t}{2} L$ and
  $F_e(n) = \left(\frac{t}{2} - \frac{1}{2}\right) L$;
- if $\alpha$ is even and $g = 3$, then $F_o(n) = tL$ and $F_e(n) = \left(t - \frac{2}{3}\right) L$;
- if $\alpha$ is even, $g \equiv 1 \pmod 4$ and $g \ne 1$, then $F_o(n) = tL$ and
  $F_e(n) = (t - 1) L$;
- if $\alpha$ is even, $g \equiv 3 \pmod 8$ and $g \ne 3$, then $F_o(n) = 3tL$ and
  $F_e(n) = (3t - 2) L$;
- if $\alpha$ is even and $g \equiv 7 \pmod 8$, then $F_o(n) = F_e(n) = tL$;
- if $\alpha$ is odd, then $F_o(n) = 2^{(\alpha - 1)/2} L$ and
  $F_e(n) = \left(2^{(\alpha - 1)/2} - 1\right) L$.

Source: Zafer Selcuk Aygin and Kenneth S. Williams, *A Note on the Evaluation of Two
Arithmetic Functions of Kronecker*, INTEGERS 26 (2026), Article A29, Theorem 2
(`integers-2026-A29-thm-2`). -/
public theorem_wanted kroneckerFOdd_kroneckerFEven_eq_classNumber
    (n α g h : ℕ) (hn : n = 2 ^ α * g * h ^ 2) (hg : Odd g) (hgsq : Squarefree g)
    (hh : Odd h) :
    let L : ℚ := (kroneckerClassMultiplier (kroneckerDiscriminant α g) h : ℚ) *
      gaussClassNumber (kroneckerDiscriminant α g)
    let t : ℚ := 2 ^ (α / 2)
    (Even α → g = 1 →
      kroneckerFOdd n = t / 2 * L ∧ kroneckerFEven n = (t / 2 - 1 / 2) * L) ∧
    (Even α → g = 3 →
      kroneckerFOdd n = t * L ∧ kroneckerFEven n = (t - 2 / 3) * L) ∧
    (Even α → g % 4 = 1 → g ≠ 1 →
      kroneckerFOdd n = t * L ∧ kroneckerFEven n = (t - 1) * L) ∧
    (Even α → g % 8 = 3 → g ≠ 3 →
      kroneckerFOdd n = 3 * t * L ∧ kroneckerFEven n = (3 * t - 2) * L) ∧
    (Even α → g % 8 = 7 →
      kroneckerFOdd n = t * L ∧ kroneckerFEven n = t * L) ∧
    (Odd α →
      kroneckerFOdd n = (2 : ℚ) ^ ((α - 1) / 2) * L ∧
        kroneckerFEven n = ((2 : ℚ) ^ ((α - 1) / 2) - 1) * L)

end

end MetaMathlibExt
