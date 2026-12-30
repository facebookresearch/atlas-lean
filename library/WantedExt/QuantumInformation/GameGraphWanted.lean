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

@[expose] public section

open Cslib.Complexity.PCP
open MetaMathlibExt

namespace WantedExt.QuantumInformation.GameGraphWanted

/-- **Game graph of a synchronous game.** Let $\mathcal G = (Q, A, \pi, V)$ be a synchronous
nonlocal game with common finite question set $Q$ and answer set $A$: the referee draws question
pairs from the distribution $\pi$ on $Q \times Q$ and accepts answers according to
$V : Q \times Q \times A \times A \to \{0, 1\}$, with $V(q, q; a, a') = 1$ exactly when $a = a'$.
The game graph $X(\mathcal G)$ is the finite undirected graph with vertex set $Q \times A$ in
which $(q, a)$ is adjacent to $(q', a')$ exactly when $V(q, q'; a, a') = 0$ or
$V(q', q; a', a) = 0$.

Source: L. Mančinska, P. Spaas, T. Spirig and M. Vernooij, *Gap-preserving reductions and
RE-completeness of independent set games*, in 2025 IEEE 66th Annual Symposium on Foundations of
Computer Science (FOCS 2025), IEEE, 2025, pp. 1074–1090, doi:10.1109/FOCS63196.2025.00056; full
version arXiv:2505.05253v2, Section 2.2 (synchronous games) and Definition 2.7. -/
public def_wanted gameGraph {Q A : Type*} [Finite Q] [Finite A]
    (G : TwoProverGame Q Q A A)
    (hsync : ∀ q a a', G.accept q q a a' = true ↔ a = a') :
    { Gr : FinGraph //
      ∃ e : Gr.V ≃ Q × A, ∀ u v,
        Gr.G.Adj u v ↔
          (G.accept (e u).1 (e v).1 (e u).2 (e v).2 = false ∨
            G.accept (e v).1 (e u).1 (e v).2 (e u).2 = false) }

end WantedExt.QuantumInformation.GameGraphWanted
