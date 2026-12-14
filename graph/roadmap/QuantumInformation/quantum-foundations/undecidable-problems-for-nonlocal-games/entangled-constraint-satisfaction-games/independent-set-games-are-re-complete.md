# Independent set games with entangled players are RE-complete

For a succinctly presented family $C=\{\mathcal G_n\}_n$ of nonlocal games with nonempty finite answer sets and a constant $0<s<1$, the $(1,s)$-gap$^*$ problem asks, given a game $\mathcal G_n\in C$ (presented by its index $n$), whether

$$
\omega^*(\mathcal G_n)=1
\qquad\text{or}\qquad
\omega^*(\mathcal G_n)<s,
$$

under the promise that one of these conditions holds. The quantum value $\omega^*(\mathcal G)$ is the supremum of winning probabilities over finite-dimensional entangled strategies. The class $\mathrm{RE}$ consists of the recursively enumerable languages. A family $C=\{\mathcal G_n\}_n$ is succinctly presented when the question and answer sizes of $\mathcal G_n$ grow polynomially in $n$ and Turing machines running in time polynomial in $n$, on input $n$, sample a question pair according to the distribution of $\mathcal G_n$ and, on input $n$ and a question and answer pair, evaluate the acceptance predicate of $\mathcal G_n$.

There exist a constant $0<s<1$, a positive integer $t$, and a succinctly presented family $C=\{\mathcal G_n\}_n$ of $t$-independent set games such that the $(1,s)$-gap$^*$ problem for $C$ is $\mathrm{RE}$-complete.

Here a $t$-independent set game has question set $[t]=\{1,\ldots,t\}$ and graph vertices as answers, with predicate and question distributions as defined in [Independent set games](independent-set-games.md). The parameter $t=0$ is excluded. The equality $\omega^*(\mathcal G)=1$ is an assertion about a supremum and does not assert the existence of a perfect strategy.

## Depends on

- [Two-prover one-round game and its value](../../../../TheoryOfComputation/pcp-and-inapproximability/two-prover-games-and-parallel-repetition/two-prover-one-round-game.md)
- [Finite simple graph](../../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Independent set games](independent-set-games.md)
- [Entangled strategies and the entangled value of a game](../../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs/entangled-nonlocal-games/entangled-strategies-and-entangled-value.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Gap preservation for independent set games](gap-preservation-for-independent-set-games.md)
- [Constant-question synchronous games are RE-complete](constant-question-synchronous-games-are-re-complete.md)
- [The halting problem reduces to the entangled value gap problem](../../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs/entangled-provers-and-the-halting-problem/halting-problem-reduces-to-entangled-value-gap.md)
- [MIP* is contained in RE](../../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs/entangled-provers-and-the-halting-problem/mip-star-is-contained-in-re.md)
- The source's check that the construction of Theorem A is a reduction between gap problems in the sense of its Definition 2.15 (Section 5), from which Corollary B follows.

## Expansion

1. State and source, as its own page, the source's check in Section 5 that the construction of Theorem A is a reduction between gap problems in the sense of its Definition 2.15, from which Corollary B follows.

## Sources

- L. Mančinska, P. Spaas, T. Spirig and M. Vernooij, "Gap-preserving reductions and RE-completeness of independent set games", in *2025 IEEE 66th Annual Symposium on Foundations of Computer Science (FOCS 2025)*, IEEE, 2025, pp. 1074–1090, doi:10.1109/FOCS63196.2025.00056; full version arXiv:2505.05253v2, <https://arxiv.org/abs/2505.05253v2>: Section 1, Corollary B and the later statement that its family is succinctly presented; Section 2.2 (quantum value); Definition 2.8 (the gapped promise problem); Definition 2.10 and Remark 2.11 (succinctly presented families); Section 5 and Definition 2.15 (the proof of Corollary B).
