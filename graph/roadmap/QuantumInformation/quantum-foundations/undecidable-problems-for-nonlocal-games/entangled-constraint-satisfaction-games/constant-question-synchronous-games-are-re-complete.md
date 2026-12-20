# Constant-question synchronous games are RE-complete

For a family $C$ of [nonlocal games](../../../../TheoryOfComputation/computational-complexity/pcp-and-inapproximability/two-prover-games-and-parallel-repetition/two-prover-one-round-game.md) with nonempty finite answer sets and a constant $0<s<1$, the $(1,s)$-gap promise problem asks, given $\mathcal G\in C$, whether $\omega^*(\mathcal G)=1$ or $\omega^*(\mathcal G)<s$, under the promise that one of these conditions holds. Here $\omega^*$ is the [entangled value](../../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/entangled-nonlocal-games/entangled-strategies-and-entangled-value.md), and $\mathrm{RE}$ is the class of [recursively enumerable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md) languages.

A family $C=\{\mathcal G_n\}_n$ is succinctly presented when the question and answer sizes of $\mathcal G_n$ grow polynomially in $n$ and Turing machines running in time polynomial in $n$, on input $n$, sample a question pair according to the distribution of $\mathcal G_n$ and, on input $n$ and a question and answer pair, evaluate the acceptance predicate of $\mathcal G_n$.

For every constant $0<s<1$, there exists a succinctly presented family $C=\{\mathcal G_n\}_n$ of [synchronous games](game-graph-of-a-synchronous-game.md) with constant question size and answer size scaling as $\mathrm{polylog}(n)$ such that the $(1,s)$-gap promise problem for $C$ is $\mathrm{RE}$-complete. The question distribution of every game in $C$ is uniform: a game with question set $Q$ asks each pair $(q,q')\in Q\times Q$ with probability $1/|Q|^2$.

## Depends on

- [Two-prover one-round game and its value](../../../../TheoryOfComputation/computational-complexity/pcp-and-inapproximability/two-prover-games-and-parallel-repetition/two-prover-one-round-game.md)
- [Game graph of a synchronous game](game-graph-of-a-synchronous-game.md)
- [Entangled strategies and the entangled value of a game](../../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/entangled-nonlocal-games/entangled-strategies-and-entangled-value.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [The halting problem reduces to the entangled value gap problem](../../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/entangled-provers-and-the-halting-problem/halting-problem-reduces-to-entangled-value-gap.md)

## Expansion

- Prove that the halting problem has an $n$-indexed $\mathrm{MIP}^*$ protocol whose games have constant question length, answer length $\mathrm{polylog}(n)$, constant sampler running time and decider running time polynomial in $n$ (stated without proof in Natarajan and Zhang, 2023, arXiv:2302.04322v1, Theorem 58).
- Prove that such a family can be taken to consist of synchronous games with uniform question distribution and soundness $s$, for every constant $0<s<1$ (used without proof in Mančinska, Spaas, Spirig and Vernooij, 2025, arXiv:2505.05253v2, Theorem 2.13 and Remark 2.14, citing A. Natarajan and T. Zhang, “Quantum free games”, 2023).

## Sources

- L. Mančinska, P. Spaas, T. Spirig and M. Vernooij, "Gap-preserving reductions and RE-completeness of independent set games", in *2025 IEEE 66th Annual Symposium on Foundations of Computer Science (FOCS 2025)*, IEEE, 2025, pp. 1074–1090, doi:10.1109/FOCS63196.2025.00056; full version arXiv:2505.05253v2, <https://arxiv.org/abs/2505.05253v2>: Theorem 2.13 and its following remark; Section 2.2 (synchronous games and quantum value); Section 2.3 (uniform question distribution); Section 1 (the class RE); Definition 2.8 (the gap promise problem); Definition 2.10 and Remark 2.11 (succinctly presented families).
- A. Natarajan and T. Zhang, "Quantum free games", in *Symposium on Theory of Computing (STOC)*, 2023, pp. 1603–1616; arXiv:2302.04322v1, <https://arxiv.org/abs/2302.04322v1>: Theorem 58 and its proof in Section 5, from Theorems 54, 56 and 57; Definitions 10 and 12.
- arXiv:2302.04322v1 (2023), read; published as A. Natarajan and T. Zhang, STOC 2023, pp. 1603–1616.
- arXiv:2505.05253v2 (2025), read; published as L. Mančinska, P. Spaas, T. Spirig and M. Vernooij, FOCS 2025, pp. 1074–1090.
