/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.EnumerationTopology.AlkaneTrees
public import Mathlib.RingTheory.PowerSeries.Expand

/-! # Cayley–Pólya functional equation and dissymmetry theorem for alkanes -/

@[expose] public section

namespace WantedExt.Chemistry.EnumerationTopology

open Domains.Chemistry.EnumerationTopology

/-- **Cayley–Pólya functional equation and dissymmetry theorem.** For $n \ge 1$ let $a_n$ be the
number of rooted trees on $n$ vertices whose root has at most $3$ neighbours and whose other
vertices have at most $4$ (alkyl radicals), up to root-preserving isomorphism, and let $a_0 = 1$.
For $n \ge 0$ let $c_n$ be the number of trees on $n$ vertices whose vertices have at most $4$
neighbours (alkane carbon skeletons), up to isomorphism, so that $c_0 = 0$. In the ring of formal
power series over $\mathbb{Q}$ let $A(x) = \sum_{n \ge 0} a_n x^n$ and
$C(x) = \sum_{n \ge 0} c_n x^n$, and write $A(x^k)$ for $\sum_{n \ge 0} a_n x^{kn}$. Then

1. $6\big(A(x) - 1\big) = x\big(A(x)^3 + 3A(x)A(x^2) + 2A(x^3)\big)$;
2. every formal power series $B$ over $\mathbb{Q}$ with
   $6\big(B(x) - 1\big) = x\big(B(x)^3 + 3B(x)B(x^2) + 2B(x^3)\big)$ equals $A$;
3. the dissymmetry formula

    $$24\,C(x) = x\big(A(x)^4 + 6A(x)^2A(x^2) + 3A(x^2)^2 + 8A(x)A(x^3) + 6A(x^4)\big)
    - 12\Big(\big(A(x) - 1\big)^2 - \big(A(x^2) - 1\big)\Big)$$

   holds;
4. $(a_0, \dots, a_7) = (1, 1, 1, 2, 4, 8, 17, 39)$ and
   $(c_1, \dots, c_{10}) = (1, 1, 1, 2, 3, 5, 9, 18, 35, 75)$.

Source: G. Pólya, *Kombinatorische Anzahlbestimmungen für Gruppen, Graphen und chemische
Verbindungen*, Acta Math. 68 (1937), 145–254 (p. 150, equation (4)), for (1); P. Flajolet and R.
Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009 (Example VII.15, p. 478), for
(1) and the values of $c_1, \dots, c_{10}$ in (4), and (p. 479), which obtains the alkane counts by
adapting Otter's dissimilarity formula (Note VII.26 and equation (57), p. 481). The cited sources do
not state the uniqueness in (2), the dissymmetry formula in (3) or the values of $a_0, \dots, a_7$
in (4); they are part of the target statement to prove here. -/
public theorem_wanted cayley_polya_alkane_functional_equation :
    let A : PowerSeries ℚ := PowerSeries.mk fun n => (alkylRadicalCount n : ℚ)
    let A₂ : PowerSeries ℚ := PowerSeries.expand 2 two_ne_zero A
    let A₃ : PowerSeries ℚ := PowerSeries.expand 3 three_ne_zero A
    let A₄ : PowerSeries ℚ := PowerSeries.expand 4 four_ne_zero A
    6 * (A - 1) = PowerSeries.X * (A ^ 3 + 3 * A * A₂ + 2 * A₃) ∧
    (∀ B : PowerSeries ℚ,
      6 * (B - 1) = PowerSeries.X * (B ^ 3 + 3 * B * PowerSeries.expand 2 two_ne_zero B +
        2 * PowerSeries.expand 3 three_ne_zero B) → B = A) ∧
    24 * PowerSeries.mk (fun n => (alkaneTreeCount n : ℚ)) =
      PowerSeries.X * (A ^ 4 + 6 * A ^ 2 * A₂ + 3 * A₂ ^ 2 + 8 * A * A₃ + 6 * A₄) -
        12 * ((A - 1) ^ 2 - (A₂ - 1)) ∧
    (List.range 8).map alkylRadicalCount = [1, 1, 1, 2, 4, 8, 17, 39] ∧
    (List.range 10).map (fun n => alkaneTreeCount (n + 1)) = [1, 1, 1, 2, 3, 5, 9, 18, 35, 75]

end WantedExt.Chemistry.EnumerationTopology
