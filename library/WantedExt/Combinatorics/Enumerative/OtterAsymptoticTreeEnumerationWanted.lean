/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Otter's asymptotic enumeration of unlabeled trees -/

@[expose] public section

namespace WantedExt.Combinatorics.Enumerative.TreeAsymptotics

/-- **Square-root singularity.** A sequence $c_0, c_1, \dots$ of natural numbers has a
square-root singularity at a real number $\rho$ if there are $\delta > 0$ and real functions $g$
and $h$, analytic at $\rho$ with $h(\rho) \neq 0$, such that
$\sum_{n \ge 0} c_n x^n = g(x) - h(x)\sqrt{1 - x/\rho}$ for every real $x$ with
$\rho - \delta < x < \rho$. The sum of a non-summable family is taken to be $0$, and the square
root of a negative number is $0$.

Source: P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009
(equation (52), p. 476), for the square-root singularity of the series of rooted trees; this form,
for real arguments below $\rho$, is derived here. -/
def HasSqrtSingularityAt (c : ℕ → ℕ) (ρ : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ g h : ℝ → ℝ, AnalyticAt ℝ g ρ ∧ AnalyticAt ℝ h ρ ∧ h ρ ≠ 0 ∧
    ∀ x : ℝ, ρ - δ < x → x < ρ → ∑' n, (c n : ℝ) * x ^ n = g x - h x * Real.sqrt (1 - x / ρ)

/-- **Otter's asymptotic enumeration of unlabeled trees.** For $n \ge 0$ let $r_n$ be the number
of rooted trees on $n$ vertices up to root-preserving isomorphism and $t_n$ the number of trees on
$n$ vertices up to isomorphism, so that $r_0 = t_0 = 0$, and let $r(x) = \sum_{n \ge 0} r_n x^n$.

1. As formal power series over $\mathbb{Q}$,
   $2\sum_{n \ge 0} t_n x^n = 2r(x) - \big(r(x)^2 - r(x^2)\big)$.
2. There are reals $\alpha$ and $b$ with $2.95576528565 \le \alpha < 2.95576528566$ and
   $0.43992401257 \le b < 0.43992401258$ such that the power series $r$ has radius of
   convergence $1/\alpha$; it converges at $1/\alpha$ with sum $1$; the sequence $(r_n)$ has a
   square-root singularity at $1/\alpha$; for every real $x$ with $|x| < 1/\alpha$,
   $r(x) = x\exp\big(\sum_{k \ge 1} r(x^k)/k\big)$; and, as $n \to \infty$,
   $r_n \sim b\,\alpha^n n^{-3/2}$ and $t_n \sim 2\pi b^3 \alpha^n n^{-5/2}$.

Here $r(x)$ for real $x$ is the sum of the series, a sum of a non-summable family being $0$.

Source: P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009
(Proposition VII.5 with equations (49), (50) and (52), pp. 475–476; Note VII.21, p. 477; equations
(57) and (58) and Note VII.26, p. 481), crediting R. Otter, *The Number of Trees*, Ann. of Math. 49
(1948), 583–599, which gives the functional equation of the rooted trees, the square-root
singularity at $\rho = 1/\alpha$ with value $1$ there,
$r_n \sim \gamma (4\pi)^{-1/2} \rho^{-n} n^{-3/2}$ with $\rho^{-1} = 2.955765285651\ldots$ and
$\gamma = 1.559490020374\ldots$, the relation in (1), and
$t_n \sim 0.5349496061\ldots \alpha^n n^{-5/2}$. G. Pólya, *Kombinatorische Anzahlbestimmungen für
Gruppen, Graphen und chemische Verbindungen*, Acta Math. 68 (1937), 145–254 (p. 149, equation (1′),
as an identity of formal power series; Nr. 5, p. 153, equation (16), and p. 154, equation (17)). The
cited sources do not state the decimal bounds on $b$, the constant of $r_n$, or that the constant of
$t_n$ is $2\pi b^3$; they are part of the target statement to prove here. -/
public theorem_wanted otter_asymptotic_tree_enumeration :
    let r : ℕ → ℕ := fun n => Nat.card (Quot fun p q : {p : SimpleGraph (Fin n) × Fin n //
      p.1.IsTree} => ∃ e : SimpleGraph.Iso p.1.1 q.1.1, e p.1.2 = q.1.2)
    let t : ℕ → ℕ := fun n => Nat.card (Quot fun G H : {G : SimpleGraph (Fin n) // G.IsTree} =>
      Nonempty (SimpleGraph.Iso G.1 H.1))
    let R : PowerSeries ℚ := PowerSeries.mk fun n => (r n : ℚ)
    let S : ℝ → ℝ := fun x => ∑' n, (r n : ℝ) * x ^ n
    2 * PowerSeries.mk (fun n => (t n : ℚ)) = 2 * R - (R ^ 2 - PowerSeries.expand 2 two_ne_zero R) ∧
    ∃ α b : ℝ, 2.95576528565 ≤ α ∧ α < 2.95576528566 ∧ 0.43992401257 ≤ b ∧ b < 0.43992401258 ∧
      (FormalMultilinearSeries.ofScalars ℝ fun n => (r n : ℝ)).radius = ENNReal.ofReal α⁻¹ ∧
      Summable (fun n => (r n : ℝ) * α⁻¹ ^ n) ∧ S α⁻¹ = 1 ∧ HasSqrtSingularityAt r α⁻¹ ∧
      (∀ x : ℝ, |x| < α⁻¹ →
        S x = x * Real.exp (∑' k : ℕ, S (x ^ (k + 1)) / ((k : ℝ) + 1))) ∧
      Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (r n : ℝ))
        (fun n : ℕ => b * α ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ))) ∧
      Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (t n : ℝ))
        (fun n : ℕ => 2 * Real.pi * b ^ 3 * α ^ n * (n : ℝ) ^ (-(5 / 2 : ℝ)))

end WantedExt.Combinatorics.Enumerative.TreeAsymptotics
