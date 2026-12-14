# Game graph of a synchronous game

Let $\mathcal G=(Q,A,\pi,V)$ be a synchronous nonlocal game. Here $Q$ and $A$ are the common finite question and answer sets of the two players, $\pi$ is a probability distribution on $Q\times Q$, and

$$
V:Q\times Q\times A\times A\longrightarrow\{0,1\}
$$

is the acceptance predicate. The synchronous condition is that, for every $q\in Q$ and $a,a'\in A$,

$$
V(q,q;a,a')=1\quad\Longleftrightarrow\quad a=a'.
$$

This is the source's convention. The page [Synchronous two-prover games](../../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs/entangled-provers-and-the-halting-problem/synchronous-two-prover-games.md) uses a different one: a symmetric question distribution $\mu$ with $\mu(x,x)>0$ whenever $x$ has positive marginal probability, and only the requirement that unequal answers to equal questions lose.

The game graph $X(\mathcal G)$ is the undirected graph with vertex set $Q\times A$. Its adjacency relation is defined by

$$
(q,a)\sim(q',a')
\quad\Longleftrightarrow\quad
V(q,q';a,a')=0\ \text{or}\ V(q',q;a',a)=0.
$$

The question set cannot be empty because $\pi$ is a probability distribution on $Q\times Q$. If $A$ is empty, the vertex set $Q\times A$ is empty.

## Depends on

- [Two-prover one-round game and its value](../../../../TheoryOfComputation/pcp-and-inapproximability/two-prover-games-and-parallel-repetition/two-prover-one-round-game.md)
- [Finite simple graph](../../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Entangled strategies and the entangled value of a game](../../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs/entangled-nonlocal-games/entangled-strategies-and-entangled-value.md)

## Proof depends on

None; this is a definition.

## Sources

- L. Mančinska, P. Spaas, T. Spirig and M. Vernooij, "Gap-preserving reductions and RE-completeness of independent set games", in *2025 IEEE 66th Annual Symposium on Foundations of Computer Science (FOCS 2025)*, IEEE, 2025, pp. 1074–1090, doi:10.1109/FOCS63196.2025.00056; full version arXiv:2505.05253v2, <https://arxiv.org/abs/2505.05253v2>: Section 2.2 (synchronous games) and Definition 2.7.
