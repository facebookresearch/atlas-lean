# Independent set games with entangled players are RE-complete

There are a constant $s < 1$ and a number $t$ of questions such that deciding whether a succinctly presented $t$-independent set game has quantum value 1 or less than $s$ is RE-complete, although its classical counterpart is decidable in polynomial time.

**Independent set games.** For a finite simple graph $X$ with vertex set $\mathcal V(X)$ and a positive integer $t$, the *$t$-independent set game* for $X$ has question set $[t]$ for both players, answer set $\mathcal V(X)$, and predicate $V(i, j; u, v) = 1$ iff $u = v$ when $i = j$, and $u, v$ are distinct non-adjacent vertices when $i \neq j$. Its question distribution is either uniform on $[t] \times [t]$ or the diagonally weighted distribution $\pi_d(i, j) = \frac{1}{2t}\delta_{i,j} + \frac{1}{2t^2}$. The players try to convince the referee that $X$ has an independent set of size $t$. For a family $C$ of games and $0 < s \leq 1$, the *$(1, s)$-gap$^*$ problem* for $C$ asks, given a game $\mathcal G \in C$, whether its [entangled (quantum) value](../../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/entangled-nonlocal-games/entangled-strategies-and-entangled-value.md) satisfies $\omega^*(\mathcal G) = 1$ or $\omega^*(\mathcal G) < s$, under the promise that one holds. A family of games is *succinctly presented* if Turing machines running in time polynomial in the family parameter sample the questions and evaluate the predicate.

**Theorem (Mančinska, Spaas, Spirig and Vernooij).** There exist a constant $0 < s < 1$, a positive integer $t$, and a succinctly presented family $C$ of $t$-independent set games such that the $(1, s)$-gap$^*$ problem for $C$ is RE-complete (Corollary B of arXiv:2505.05253v2).

According to the source, an exponential-time reduction then shows that for this $s$ the $(1, s)$-gap$^*$ problem is undecidable for explicitly given $t$-independent set games, whereas for each fixed $t$ the classical question whether $X$ has an independent set of size $t$ is decidable in polynomial time.

## Depends on

- [Two-prover one-round game and its value](../../../../TheoryOfComputation/computational-complexity/pcp-and-inapproximability/two-prover-games-and-parallel-repetition/two-prover-one-round-game.md)
- [Finite simple graph](../../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Independent set games](independent-set-games.md)
- [Entangled strategies and the entangled value of a game](../../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/entangled-nonlocal-games/entangled-strategies-and-entangled-value.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Gap preservation for independent set games](gap-preservation-for-independent-set-games.md)
- [Constant-question synchronous games are RE-complete](constant-question-synchronous-games-are-re-complete.md)
- [The halting problem reduces to the entangled value gap problem](../../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/entangled-provers-and-the-halting-problem/halting-problem-reduces-to-entangled-value-gap.md)
- [MIP* is contained in RE](../../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/entangled-provers-and-the-halting-problem/mip-star-is-contained-in-re.md)

## Expansion

- Prove that, for each fixed positive integer $t$, whether a finite simple graph has an independent set of size $t$ is decidable in time polynomial in its number of vertices (Mančinska, Spaas, Spirig and Vernooij, 2025, arXiv:2505.05253v2, Section 1, paragraph after Corollary B).
- Prove that, for the constant $s$ of the theorem, the $(1,s)$-gap$^*$ problem is undecidable for explicitly given $t$-independent set games (stated without proof in Mančinska, Spaas, Spirig and Vernooij, 2025, arXiv:2505.05253v2, Section 1, paragraph after Corollary B).

## Sources

- L. Mančinska, P. Spaas, T. Spirig and M. Vernooij, "Gap-preserving reductions and RE-completeness of independent set games", in *2025 IEEE 66th Annual Symposium on Foundations of Computer Science (FOCS 2025)*, IEEE, 2025, pp. 1074–1090, doi:10.1109/FOCS63196.2025.00056; read as arXiv:2505.05253v2, <https://arxiv.org/abs/2505.05253v2>: Section 1 (Theorem A, Corollary B and the discussion after them), the preliminaries on nonlocal games and complexity theory (the definitions of independent set games, of the game graph, of the gapped promise problem and of succinctly presented families) and the section on the approximate regime (the proof of Corollary B).
- arXiv:2505.05253v2 (2025), read; published as L. Mančinska, P. Spaas, T. Spirig and M. Vernooij, FOCS 2025, pp. 1074–1090.
