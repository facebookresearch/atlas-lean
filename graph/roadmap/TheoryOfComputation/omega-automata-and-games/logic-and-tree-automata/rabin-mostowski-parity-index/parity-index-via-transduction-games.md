# Characterization of $J$-feasibility via parity transduction games

**Theorem.** Under the complete max-parity edge-labeled convention for [Mostowski parity index and $J$-feasibility](mostowski-parity-index-and-feasibility.md), given a [guidable nondeterministic parity tree automaton](guidable-parity-tree-automata.md) $\mathcal{A}$ over a finite nonempty alphabet $\Sigma$ whose priority index $I$ contains at least one even priority, and a priority index $J$ with $\min(J) \in \{1, 2\}$ and $|J| \ge 2$ (so that $J$ contains both an odd and an even priority), the following two conditions are equivalent:

1. $L(\mathcal{A})$ is $J$-feasible;
2. there exists $n \in \mathbb{N}$ such that for every infinite binary tree $t \in \mathrm{Tr}_\Sigma$, $t \in L(\mathcal{A})$ if and only if Eve wins the [parity transduction game](parity-transduction-games.md) $\mathcal{T}^n_J(\mathcal{G}(\mathcal{A}, t))$ from the initial position $(\varepsilon, q_I)$.

## Depends on

- [Mostowski parity index and $J$-feasibility](mostowski-parity-index-and-feasibility.md)
- [Guidable parity tree automata](guidable-parity-tree-automata.md)
- [Parity transduction games](parity-transduction-games.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. For the downward implication, if $L(\mathcal{A})$ is $J$-feasible witnessed by a $J$-automaton $\mathcal{B}$, then for $n = |\mathcal{A}||\mathcal{B}| + 1$, every run of $\mathcal{A}$ guided by an accepting run of $\mathcal{B}$ has its edge labeling $n$-bounded by that of $\mathcal{B}$, which yields a winning strategy for Eve in $\mathcal{T}^{n+1}_J(\mathcal{G}(\mathcal{A}, t))$ (Idir and Lehtinen, ICALP 2025, Section 3, Lemmas 9–11, pp. 160:10–160:11), while Adam wins $\mathcal{T}^n_J(G)$ from the initial vertex $p_0$ for every $J$ and $n$ whenever $G$ contains a rejecting infinite path reachable from $p_0$ (Lemma 8, p. 160:10, applied to the subgraph reachable from $p_0$). For the upward implication, the finite register and counter state space yields an equivalent $J$-automaton composed with $\mathcal{A}$ (Lemma 7, p. 160:10). Encoding the transduction game as a distance-parity automaton recovers the [Colcombet–Löding reduction](colcombet-loding-reduction-to-uniform-universality.md) (Remark 12, p. 160:11).

## Sources

- O. Idir and K. Lehtinen, "Using Games and Universal Trees to Characterise the Nondeterministic Index of Tree Languages", *52nd International Colloquium on Automata, Languages, and Programming (ICALP 2025)*, LIPIcs 334, Schloss Dagstuhl, 2025, pp. 160:1–160:19, doi:10.4230/LIPIcs.ICALP.2025.160: Section 1, Theorem 1, p. 160:3, and Section 3, Theorem 1, Lemmas 7–11, and Remark 12, pp. 160:10–160:11 (stated here with $I$ containing an even priority and $|J| \ge 2$ under the complete edge-labeled convention).
