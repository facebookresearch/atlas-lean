# Characterization of $[1, 2j]$-feasibility via universal trees

**Theorem.** Under the max-parity edge-labeled convention for [Mostowski parity index and $J$-feasibility](mostowski-parity-index-and-feasibility.md), given a [guidable nondeterministic parity tree automaton](guidable-parity-tree-automata.md) $\mathcal{A}$ over a finite nonempty alphabet $\Sigma$ and a positive integer $j \in \mathbb{N}_+$, the following two conditions are equivalent:

1. $L(\mathcal{A})$ is $[1, 2j]$-feasible;
2. for some natural number $n \in \mathbb{N}$, $\mathcal{A}$ admits a [universal ordered tree](universal-ordered-trees-for-tree-automata.md) $U$ whose [$n$-Strahler number](attractor-decompositions-and-n-strahler-number.md) satisfies $\mathcal{S}_n(U) \le j$.

## Depends on

- [Mostowski parity index and $J$-feasibility](mostowski-parity-index-and-feasibility.md)
- [Guidable parity tree automata](guidable-parity-tree-automata.md)
- [Attractor decompositions and $n$-Strahler number](attractor-decompositions-and-n-strahler-number.md)
- [Universal ordered trees for parity tree automata](universal-ordered-trees-for-tree-automata.md)

## Proof depends on

- [Characterization of $J$-feasibility via parity transduction games](parity-index-via-transduction-games.md)
- [Characterization of $[1, 2j]$-feasibility via $n$-Strahler numbers of attractor decompositions](parity-index-via-n-strahler-attractor-decompositions.md)
- [Complementation of parity tree automata](../../automata-on-infinite-trees/complementation-of-parity-tree-automata.md)
- [Rabin's basis theorem](../../automata-on-infinite-trees/rabin-s-basis-theorem.md)
- [Finite parity games are positionally determined](../../parity-games/finite-parity-games-are-positionally-determined.md)

## Remarks

The source's claims beyond the statement above. For the Büchi level ($j = 1$), $L(\mathcal{A})$ is $[1, 2]$-feasible if and only if $\mathcal{A}$ admits a finite universal tree (Idir and Lehtinen, ICALP 2025, Abstract, p. 160:1, and Section 1, p. 160:4). In the proof of Theorem 3, the canonical trees $\mathcal{U}_{n, k, d}$ satisfy $\mathcal{S}_n(\mathcal{U}_{n, k, d}) = k$ for all $n, k, d \in \mathbb{N}_+$ with $k \le d$ (Section 5, Lemma 17, p. 160:15), and $\mathcal{U}_{n, \min(k, d), d}$ is universal for every set $\mathcal{T}$ of finite ordered trees of depth at most $d$ and $n$-Strahler number at most $k$ (Lemma 18, p. 160:15); moreover, when $L(\mathcal{A})$ is $[1, 2j^*]$-feasible, every regular tree $t \in L(\mathcal{A})$ admits a finite attractor decomposition of $\mathcal{G}(\mathcal{A}, t)$ of $n$-Strahler number at most $j^*$ (Lemma 20, p. 160:16), and equivalence on regular trees implies equivalence on all trees by Rabin's basis theorem (Remark 19, p. 160:15).

## Sources

- O. Idir and K. Lehtinen, "Using Games and Universal Trees to Characterise the Nondeterministic Index of Tree Languages", *52nd International Colloquium on Automata, Languages, and Programming (ICALP 2025)*, LIPIcs 334, Schloss Dagstuhl, 2025, pp. 160:1–160:19, doi:10.4230/LIPIcs.ICALP.2025.160: Abstract, p. 160:1, Section 1, Theorem 3, p. 160:4, and Section 5, Theorem 3, Lemmas 17, 18, and 20, and Remark 19, pp. 160:14–160:16.
