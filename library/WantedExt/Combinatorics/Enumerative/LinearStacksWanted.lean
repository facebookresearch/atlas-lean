/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Enumerative.LinearStacks
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Generating function of `m`-regular linear stacks

The enumeration of zigzag stacks and of `m`-regular linear stacks from W. Y. C. Chen, Q.-H. Guo,
L. H. Sun and J. Wang, *Zigzag stacks and `m`-regular linear stacks*, J. Comput. Biol. 21(12)
(2014) 915–935 (theorem and equation numbers of arXiv:1406.0947), over the counts of
`MathlibExt.Combinatorics.Enumerative.LinearStacks`: `z(n)` (`ArcDiagram.zigzagStackCount`),
`z_m(n)` (`ArcDiagram.reducedZigzagStackCount`) and `r_m(n)` (`ArcDiagram.linearStackCount`),
with their ordinary generating functions in `ℤ⟦X⟧`. A decimal constant is read as rounded to the
places shown: `ω = 4.6107186` means `|ω - 4.6107186| ≤ 5 · 10⁻⁸`.
-/

@[expose] public section

namespace WantedExt.Combinatorics.Enumerative.LinearStacksWanted

open ArcDiagram Asymptotics Filter

/-- **Generating function of `m`-regular linear stacks** (Chen, Guo, Sun and Wang,
*J. Comput. Biol.* 21(12) (2014) 915–935; in arXiv:1406.0947, Theorems 2.1 and 2.2, Section 3
with (3.1) and Theorem 3.1, relation (1.5), Theorem 1.5 and the asymptotic formulas after it, of
which the one for $m = 2$, (1.4), is due to Müller and Nebel, *J. Comput. Biol.* 22(7) (2015)
619–648). Let $Z(x) = \sum_n z(n) x^n$, $Z_m(x) = \sum_n z_m(n) x^n$ and
$R_m(x) = \sum_n r_m(n) x^n$ in $\mathbb Z[[x]]$, where $z(n)$, $z_m(n)$ and $r_m(n)$ count the
zigzag stacks, the $m$-reduced zigzag stacks and the $m$-regular linear stacks on $[n]$, so that
$z(0) = z_m(0) = r_m(0) = 1$. Decimal constants are rounded to the places shown.

1. (Zigzag stacks.) $x^2 (x - 1) Z^3 + 2 x Z^2 - (x + 1) Z + 1 = 0$, and
$z(n) \sim \gamma\, \omega^n n^{-3/2}$ for some constant $\gamma$, where $\omega = 4.6107186$.
2. (Reduction.) For every $m \ge 2$ and $n$, the reduction $\theta_m$ (`ArcDiagram.reduce`),
which replaces each arc $(i, j)$ by $(i, j - m + 1)$, is a bijection from the $m$-regular linear
stacks on $[n + m - 1]$ onto the $m$-reduced zigzag stacks on $[n]$; hence
$z_m(n) = r_m(n + m - 1)$ and $R_m(x) = 1 + x + \dots + x^{m-2} + x^{m-1} Z_m(x)$.
3. (Main equation.) For every $m \ge 2$, $\sum_{j=0}^{5} c_j(x) R_m^j = 0$, where
$c_0 = (x - 1)(x^m - 1)^3$,
$c_1 = (x^m - 1)^2 (x^{2m+1} - 2x^{m+2} - x^{m+1} + x^m - 3x^3 + 8x^2 - 3x - 1)$,
$c_2 = -x (x - 1)(x^m - 1)(5x^{2m+1} - 6x^{m+2} - 9x^{m+1} + 5x^m - 3x^3 + 12x^2 + x - 5)$,
$c_3 = x^2 (x - 1)^2 (x^m - 1)(11x^{m+1} - 8x^2 - 11x + 8)$,
$c_4 = x^3 (x - 1)^3 (-11x^{m+1} + 4x^2 + 11x - 4)$ and $c_5 = 4x^5 (x - 1)^4$.
4. (Asymptotics.) For every $m \ge 2$, $r_m(n) \sim \gamma_m\, \omega_m^n n^{-3/2}$ for some
constants $\gamma_m$ and $\omega_m$; $r_2(n) \sim 0.250536155 \times 4.1012475^n n^{-3/2}$ and
$r_3(n) \sim 0.19005341 \times 3.5271506^n n^{-3/2}$. -/
public theorem_wanted linearStack_generatingFunction :
    let X : PowerSeries ℤ := PowerSeries.X
    let Z : PowerSeries ℤ := PowerSeries.mk fun n => (zigzagStackCount n : ℤ)
    let Zm : ℕ → PowerSeries ℤ := fun m => PowerSeries.mk fun n => (reducedZigzagStackCount m n : ℤ)
    let R : ℕ → PowerSeries ℤ := fun m => PowerSeries.mk fun n => (linearStackCount m n : ℤ)
    (X ^ 2 * (X - 1) * Z ^ 3 + 2 * X * Z ^ 2 - (X + 1) * Z + 1 = 0 ∧
      ∃ γ ω : ℝ, |ω - 4.6107186| ≤ 5 / 10 ^ 8 ∧ (fun n : ℕ => (zigzagStackCount n : ℝ)) ~[atTop]
        fun n => γ * ω ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ))) ∧
    (∀ m n, 2 ≤ m → Set.BijOn (reduce m)
      {D | IsStack (n + m - 1) D ∧ IsMRegular m D ∧ IsLinear (n + m - 1) D}
      {D | IsReducedZigzagStack m n D}) ∧
    (∀ m n, 2 ≤ m → reducedZigzagStackCount m n = linearStackCount m (n + m - 1)) ∧
    (∀ m, 2 ≤ m → R m = ∑ i ∈ Finset.range (m - 1), X ^ i + X ^ (m - 1) * Zm m) ∧
    (∀ m, 2 ≤ m →
      (X - 1) * (X ^ m - 1) ^ 3 +
        (X ^ m - 1) ^ 2 * (X ^ (2 * m + 1) - 2 * X ^ (m + 2) - X ^ (m + 1) + X ^ m -
          3 * X ^ 3 + 8 * X ^ 2 - 3 * X - 1) * R m -
        X * (X - 1) * (X ^ m - 1) * (5 * X ^ (2 * m + 1) - 6 * X ^ (m + 2) - 9 * X ^ (m + 1) +
          5 * X ^ m - 3 * X ^ 3 + 12 * X ^ 2 + X - 5) * R m ^ 2 +
        X ^ 2 * (X - 1) ^ 2 * (X ^ m - 1) * (11 * X ^ (m + 1) - 8 * X ^ 2 - 11 * X + 8) *
          R m ^ 3 +
        X ^ 3 * (X - 1) ^ 3 * (-11 * X ^ (m + 1) + 4 * X ^ 2 + 11 * X - 4) * R m ^ 4 +
        4 * X ^ 5 * (X - 1) ^ 4 * R m ^ 5 = 0) ∧
    (∀ m, 2 ≤ m → ∃ γ ω : ℝ, (fun n : ℕ => (linearStackCount m n : ℝ)) ~[atTop]
      fun n => γ * ω ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ))) ∧
    (∃ γ ω : ℝ, |γ - 0.250536155| ≤ 5 / 10 ^ 10 ∧ |ω - 4.1012475| ≤ 5 / 10 ^ 8 ∧
      (fun n : ℕ => (linearStackCount 2 n : ℝ)) ~[atTop]
        fun n => γ * ω ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ))) ∧
    ∃ γ ω : ℝ, |γ - 0.19005341| ≤ 5 / 10 ^ 9 ∧ |ω - 3.5271506| ≤ 5 / 10 ^ 8 ∧
      (fun n : ℕ => (linearStackCount 3 n : ℝ)) ~[atTop]
        fun n => γ * ω ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ))

end WantedExt.Combinatorics.Enumerative.LinearStacksWanted
