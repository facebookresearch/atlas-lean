# Extracting induced obstructions from prepatterns

Let $\mathcal C$ be a class of simple undirected graphs that is not prepattern-free. There is an integer $r\ge1$ such that for every integer $n\ge1$ some graph of $\mathcal C$ contains an induced flipped star, clique or half-graph $r$-crossing of order $n$, or an induced comparability grid of order $n$. The graph and the kind of obstruction may vary with $n$.

## Depends on

- [Prepatterns and prepattern-free graph classes](prepatterns-on-insulators.md)
- [Flipped crossings and comparability grids](flipped-crossings-and-comparability-grids.md)

## Expansion

Supply the prepattern definitions and separate the bounded-length transformer extraction (Proposition 11.6) from the grid or converter alternative (Lemma 12.19). On the converter branch of the full version, for target order $n\ge1$ choose the input converter order $N$ at length $\ell$ so the lower bound $U_\ell(N)$ in Lemma 12.18 is at least $\max\{2,n^2\}$. This rules out its singleton alternative. A proper converter of order $m$ at least this large yields order $\lfloor\sqrt m\rfloor\ge n$ in Lemma 12.20. Track the length bound $\ell\le 4h-1$ for insulator height $h$ and hence the crossing bound $2\ell+1\le 8h-1$ when passing to the class.

## Sources

- J. Dreier, N. Mählmann and S. Toruńczyk, [*Flip-Breakability: A Combinatorial Dichotomy for Monadically Dependent Graph Classes*](https://arxiv.org/pdf/2403.15201v2), full version, arXiv:2403.15201v2 (2024), §4, p. 16 (size notation), Lemmas 12.18–12.19, p. 71, Lemma 12.20, p. 73, §12.5, Propositions 10.14 and 12.21, p. 75, and §13, Theorem 13.1(ii)–(iii), p. 77. Conference edition: [STOC 2024](https://doi.org/10.1145/3618260.3649739), pp. 1550–1560, read in the open copy in the [TU Wien repository](https://repositum.tuwien.at/handle/20.500.12708/208531): §3, p. 1557, the implication from failure of prepattern-freeness to large flipped crossings or comparability grids, proved in the full version.
