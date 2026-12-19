# Characterization of $[1, 2j]$-feasibility via $n$-Strahler numbers of attractor decompositions

**Theorem.** Under the max-parity edge-labeled convention for [Mostowski parity index and $J$-feasibility](mostowski-parity-index-and-feasibility.md), given a [guidable nondeterministic parity tree automaton](guidable-parity-tree-automata.md) $\mathcal{A}$ over a finite nonempty alphabet $\Sigma$ and a positive integer $j \in \mathbb{N}_+$, the following two conditions are equivalent:

1. $L(\mathcal{A})$ is $[1, 2j]$-feasible;
2. there exists $n \in \mathbb{N}$ such that for every infinite binary tree $t \in L(\mathcal{A})$, there exists an accepting run of $\mathcal{A}$ on $t$ admitting an [attractor decomposition of $n$-Strahler number](attractor-decompositions-and-n-strahler-number.md) at most $j$.

## Depends on

- [Mostowski parity index and $J$-feasibility](mostowski-parity-index-and-feasibility.md)
- [Guidable parity tree automata](guidable-parity-tree-automata.md)
- [Attractor decompositions and $n$-Strahler number](attractor-decompositions-and-n-strahler-number.md)

## Proof depends on

- [Characterization of $J$-feasibility via parity transduction games](parity-index-via-transduction-games.md)
- [König's lemma for finitely branching graphs](../../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/decision-procedures/konig-s-lemma-for-finitely-branching-graphs.md)

## Remarks

The source's claims beyond the statement above. In the special case $j = 1$, a language recognized by a guidable automaton $\mathcal{A}$ is Büchi-feasible ($[1, 2]$-feasible) if and only if there is a uniform bound $n \in \mathbb{N}$ on the width (branching degree) of attractor decompositions of accepting runs of $\mathcal{A}$ over trees in $L(\mathcal{A})$ (Idir and Lehtinen, ICALP 2025, Abstract, p. 160:1, and Section 1, p. 160:4). This characterization applies to intervals $[1, 2j]$ and is less fine than the [parity transduction game characterization](parity-index-via-transduction-games.md) because the tree-shape of an attractor decomposition does not capture the parities of the minimal and maximal priorities (Section 4.1, Remark 13, p. 160:12). The proof establishes two intermediate steps: for $I = [0, 2i]$ and $J = [1, 2j]$, an even parity graph $(G, \rho_I)$ on a finitely-branching tree-shaped graph without dead ends whose labeling is $n$-bounded by an even $J$-labeling admits an attractor decomposition of $n$-Strahler number at most $j$ (Proposition 14, p. 160:13), and conversely if a parity game $G$ has $n$-Strahler number $h$ ($n \ge 1$) then Eve wins $\mathcal{T}^{n+1}_{[1, 2h]}(G)$, and indeed $\mathcal{T}^n_{[1, 2h]}(G)$ (Proposition 15, p. 160:13, and Remark 16, p. 160:14).

## Sources

- O. Idir and K. Lehtinen, "Using Games and Universal Trees to Characterise the Nondeterministic Index of Tree Languages", *52nd International Colloquium on Automata, Languages, and Programming (ICALP 2025)*, LIPIcs 334, Schloss Dagstuhl, 2025, pp. 160:1–160:19, doi:10.4230/LIPIcs.ICALP.2025.160: Abstract, p. 160:1, Section 1, Theorem 2, p. 160:4, Section 2.2, Lemmas 4 and 5, p. 160:6 (an edge-labeled parity graph is even iff it admits an attractor decomposition), and Section 4.1, Theorem 2, Remark 13, Propositions 14 and 15, and Remark 16, pp. 160:12–160:14.
