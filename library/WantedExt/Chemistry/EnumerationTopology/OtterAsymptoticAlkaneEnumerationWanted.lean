/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.EnumerationTopology.AlkaneTrees
public import WantedExt.Combinatorics.Enumerative.OtterAsymptoticTreeEnumerationWanted

/-! # Asymptotic enumeration of alkyl radicals and alkanes -/

@[expose] public section

namespace WantedExt.Chemistry.EnumerationTopology

open Domains.Chemistry.EnumerationTopology
open WantedExt.Combinatorics.Enumerative.TreeAsymptotics

/-- **Asymptotic enumeration of alkyl radicals and alkanes.** For $n \ge 1$ let $a_n$ be the
number of rooted trees on $n$ vertices whose root has at most $3$ neighbours and whose other
vertices have at most $4$ (alkyl radicals), up to root-preserving isomorphism, and let $a_0 = 1$.
For $n \ge 0$ let $c_n$ be the number of trees on $n$ vertices whose vertices have at most $4$
neighbours (alkane carbon skeletons), up to isomorphism. There are reals $\beta$, $b_4 > 0$ and
$c_4 > 0$ with $2.81546 \le \beta < 2.81547$ such that the power series $\sum_{n \ge 0} a_n x^n$
has radius of convergence $1/\beta$, the sequence $(a_n)$ has a square-root singularity at
$1/\beta$, and, as $n \to \infty$, $a_n \sim b_4\,\beta^n n^{-3/2}$ and
$c_n \sim c_4\,\beta^n n^{-5/2}$.

Source: P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009
(Example VII.15, pp. 477–479), which gives the functional equation of the alkyl radicals (counted as
alcohols), its radius of convergence $\rho$ with $\rho^{-1} = 2.81546\ldots$, the growth
$\kappa \rho^{-n} n^{-3/2}$ of $a_n$ from a square-root singularity, and the growth
$\rho^{-n} n^{-5/2}$ of $c_n$. G. Pólya, *Kombinatorische Anzahlbestimmungen für Gruppen, Graphen
und chemische Verbindungen*, Acta Math. 68 (1937), 145–254 (Nr. 5, p. 153, equation (16), and p.
154, equation (17); Nr. 76, p. 241, formula (4, 39)), which states that $a_n$ and the number of
paraffins $\mathrm{C}_n\mathrm{H}_{2n+2}$ are asymptotically proportional to $\rho^{-n} n^{-3/2}$
and $\rho^{-n} n^{-5/2}$. The cited sources do not state the bounds $2.81546 \le \beta < 2.81547$
beyond the value $2.81546$ of $\rho^{-1}$; they are part of the target statement to prove here. -/
public theorem_wanted otter_asymptotic_alkane_enumeration :
    ∃ β b₄ c₄ : ℝ, 2.81546 ≤ β ∧ β < 2.81547 ∧ 0 < b₄ ∧ 0 < c₄ ∧
      (FormalMultilinearSeries.ofScalars ℝ fun n => (alkylRadicalCount n : ℝ)).radius =
        ENNReal.ofReal β⁻¹ ∧
      HasSqrtSingularityAt alkylRadicalCount β⁻¹ ∧
      Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (alkylRadicalCount n : ℝ))
        (fun n : ℕ => b₄ * β ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ))) ∧
      Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (alkaneTreeCount n : ℝ))
        (fun n : ℕ => c₄ * β ^ n * (n : ℝ) ^ (-(5 / 2 : ℝ)))

end WantedExt.Chemistry.EnumerationTopology
