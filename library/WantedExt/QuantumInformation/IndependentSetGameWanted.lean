/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.PCP.TwoProverGame
public import MathlibExt.Combinatorics.Graph.GraphMinor
public import Mathlib.Probability.ProbabilityMassFunction.Basic

@[expose] public section

set_option autoImplicit false

namespace WantedExt.QuantumInformation.IndependentSetGameWanted

open Cslib.Complexity.PCP MetaMathlibExt

/-- **Independent set games.** Let $X$ be a finite simple graph with vertex set $\mathcal V(X)$
and let $t$ be a positive integer, with $[t] = \{1, 2, \ldots, t\}$. The $t$-independent set
game for $X$ is the two-prover one-round game with question set $[t]$ for both players, answer
set $\mathcal V(X)$, and referee predicate $V(i, j; u, v) = 1$ exactly when $u = v$ if
$i = j$, and when $u$ and $v$ are distinct and nonadjacent if $i \ne j$. The first game is
the uniform $t$-independent set game, with question distribution $\pi_u(i, j) = \frac{1}{t^2}$.
The second game, written $(X, t)$, is the diagonally weighted $t$-independent set game, with
question distribution $\pi_d(i, j) = \frac{1}{2t}\delta_{i,j} + \frac{1}{2t^2}$, where
$\delta_{i,j}$ equals $1$ if $i = j$ and $0$ otherwise.

Source: L. Mančinska, P. Spaas, T. Spirig and M. Vernooij, "Gap-preserving reductions and
RE-completeness of independent set games", in *2025 IEEE 66th Annual Symposium on Foundations
of Computer Science (FOCS 2025)*, IEEE, 2025, pp. 1074–1090, doi:10.1109/FOCS63196.2025.00056;
full version arXiv:2505.05253v2, Definition 2.6. -/
public def_wanted independentSetGame (X : FinGraph) [Finite X.V] (t : ℕ) (ht : 0 < t) :
    { G : TwoProverGame (Fin t) (Fin t) X.V X.V × TwoProverGame (Fin t) (Fin t) X.V X.V //
      (∀ (i j : Fin t) (u v : X.V), (G.1.accept i j u v = true) ↔
        ((i = j ∧ u = v) ∨ (i ≠ j ∧ u ≠ v ∧ ¬X.G.Adj u v))) ∧
      G.2.accept = G.1.accept ∧
      (∀ q : Fin t × Fin t, G.1.questionLaw q = ENNReal.ofReal (1 / (t : ℝ) ^ 2)) ∧
      (∀ q : Fin t × Fin t, G.2.questionLaw q =
        ENNReal.ofReal (1 / (2 * (t : ℝ)) * (if q.1 = q.2 then 1 else 0) +
          1 / (2 * (t : ℝ) ^ 2))) }

end WantedExt.QuantumInformation.IndependentSetGameWanted
