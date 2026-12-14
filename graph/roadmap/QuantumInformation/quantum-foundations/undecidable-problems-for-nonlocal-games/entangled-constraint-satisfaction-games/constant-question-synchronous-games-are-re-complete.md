# Constant-question synchronous games are RE-complete

For a family $C$ of nonlocal games with nonempty finite answer sets and a constant $0<s<1$, the $(1,s)$-gap promise problem asks, given $\mathcal G\in C$, whether $\omega^*(\mathcal G)=1$ or $\omega^*(\mathcal G)<s$, under the promise that one of these conditions holds. Here $\omega^*$ is the supremum of winning probabilities over finite-dimensional entangled strategies, and $\mathrm{RE}$ is the class of recursively enumerable languages.

A family $C=\{\mathcal G_n\}_n$ is succinctly presented when the question and answer sizes of $\mathcal G_n$ grow polynomially in $n$ and Turing machines running in time polynomial in $n$, on input $n$, sample a question pair according to the distribution of $\mathcal G_n$ and, on input $n$ and a question and answer pair, evaluate the acceptance predicate of $\mathcal G_n$.

For every constant $0<s<1$, there exists a succinctly presented family $C=\{\mathcal G_n\}_n$ of synchronous games with constant question size and answer size scaling as $\mathrm{polylog}(n)$ such that the $(1,s)$-gap promise problem for $C$ is $\mathrm{RE}$-complete. The question distribution of every game in $C$ is uniform.

A synchronous game has common question and answer sets for the two players and accepts equal-question answers if and only if they are equal. Constant question size means independent of the family parameter $n$; $n$ denotes the parameter indexing the family. For a game with question set $Q$, a uniform question distribution assigns probability $1/|Q|^2$ to every ordered pair in $Q\times Q$. The notation $\mathrm{polylog}(n)$ describes asymptotic growth bounded by a polynomial in $\log n$.

## Depends on

- [Two-prover one-round game and its value](../../../../TheoryOfComputation/pcp-and-inapproximability/two-prover-games-and-parallel-repetition/two-prover-one-round-game.md)
- [Game graph of a synchronous game](game-graph-of-a-synchronous-game.md)
- [Entangled strategies and the entangled value of a game](../../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs/entangled-nonlocal-games/entangled-strategies-and-entangled-value.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- The theorem of Natarajan and Zhang, which the source quotes as its Theorem 2.13 without proof.

## Expansion

1. Source this theorem from A. Natarajan and T. Zhang, "Quantum free games" (STOC 2023), with that paper's own theorem locator; the source quotes it as Theorem 2.13 and does not prove it.

## Sources

- L. Mančinska, P. Spaas, T. Spirig and M. Vernooij, "Gap-preserving reductions and RE-completeness of independent set games", in *2025 IEEE 66th Annual Symposium on Foundations of Computer Science (FOCS 2025)*, IEEE, 2025, pp. 1074–1090, doi:10.1109/FOCS63196.2025.00056; full version arXiv:2505.05253v2, <https://arxiv.org/abs/2505.05253v2>: Theorem 2.13 and its following remark; Section 2.2 (synchronous games and quantum value); Section 2.3 (uniform question distribution); Section 1 (the class RE); Definition 2.8 (the gap promise problem); Definition 2.10 and Remark 2.11 (succinctly presented families).
- A. Natarajan and T. Zhang, "Quantum free games", in *Symposium on Theory of Computing (STOC)*, 2023, pp. 1603–1616: the original result, which the source cites for its Theorem 2.13.
