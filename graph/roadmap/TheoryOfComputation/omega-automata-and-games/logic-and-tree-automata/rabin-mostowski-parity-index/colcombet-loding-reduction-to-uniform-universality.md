# Colcombet–Löding reduction of the parity index problem to uniform universality

**Theorem.** Under the max-parity convention for [Mostowski parity index and $J$-feasibility](mostowski-parity-index-and-feasibility.md), for any natural numbers $i < j$, the problem of deciding whether a given regular language $T \subseteq \mathrm{Tr}_\Sigma$ of infinite binary trees (presented by a nondeterministic parity tree automaton) is $[i, j]$-feasible is effectively reducible to the [uniform universality problem for distance-parity tree automata](distance-parity-tree-automata-and-uniform-universality.md).

Specifically, given a [guidable parity tree automaton](guidable-parity-tree-automata.md) $\mathcal{A}$ recognizing $T$ with priority range $P$ and an index $[i, j]$, one can effectively construct a distance-parity tree automaton $\mathcal{D}$ of parity index $[i, j]$ (by cascading $\mathcal{A}$ with the generic priority-mapping distance automaton $\mathcal{D}^P_{i, j}$) such that $T^{(N)}(\mathcal{D}) \subseteq T$ for every $N < \omega$, and there exists $N < \omega$ with $T \subseteq T^{(N)}(\mathcal{D})$ if and only if $T$ is $[i, j]$-feasible; furthermore, this uniform inclusion instance effectively reduces to uniform universality of a distance-parity tree automaton $\mathcal{D}'$ obtained by taking the disjoint union of $\mathcal{D}$ with a parity tree automaton for $\mathrm{Tr}_\Sigma \setminus T$ whose states execute resets.

## Depends on

- [Mostowski parity index and $J$-feasibility](mostowski-parity-index-and-feasibility.md)
- [Guidable parity tree automata](guidable-parity-tree-automata.md)
- [Distance-parity tree automata and uniform universality](distance-parity-tree-automata-and-uniform-universality.md)

## Proof depends on

- [Every regular tree language is recognized by a guidable parity tree automaton](existence-of-guidable-parity-tree-automata.md)
- [Complementation of parity tree automata](../../automata-on-infinite-trees/complementation-of-parity-tree-automata.md)

## Remarks

The source's claims beyond the statement above. For any distance PTA $\mathcal{D}$ of parity index $[i, j]$ and any $N < \omega$, the $N$-bounded language $T^{(N)}(\mathcal{D})$ is $[i, j]$-feasible by coding the bounded counters into the finite state space (Löding, Section 5.2, Remark 5.3, p. 87). The completeness lemma holds more generally for every $[i, j]$-feasible sublanguage $\widehat{T} \subseteq T$: there exists $N \in \mathbb{N}$ such that every $t \in \widehat{T}$ has an accepting run $\rho$ of $\mathcal{A}$ with $\mathcal{D}^P_{i, j}(c_{\mathcal{A}}(\rho)) \le N$ (Section 5.3, Lemma 5.7, p. 91). Idir and Lehtinen also note that Colcombet and Löding's reduction can be obtained as a corollary of their parity-transduction-game characterization by encoding the transduction game as a distance-parity automaton (ICALP 2025, Section 3, Remark 12, p. 160:11).

## Sources

- C. Löding, *Logic and Automata over Infinite Trees*, Habilitation thesis, RWTH Aachen University, 2009: Section 5.2, Remark 5.3, p. 87, and Proposition 5.4, p. 88 (reduction of uniform inclusion to uniform universality), and Section 5.3, Theorem 5.5, p. 89, and Lemmas 5.6 and 5.7, p. 91 (construction of $\mathcal{D}^P_{i, j}$, cascade $\mathcal{D}$, correctness, and completeness; noting on p. 82 that Chapter 5 was obtained with T. Colcombet and published as T. Colcombet and C. Löding, *The non-deterministic Mostowski hierarchy and distance-parity automata*, ICALP 2008, LNCS 5126, pp. 398–409, doi:10.1007/978-3-540-70583-3_33 (not read; unverified)).
- O. Idir and K. Lehtinen, "Using Games and Universal Trees to Characterise the Nondeterministic Index of Tree Languages", *52nd International Colloquium on Automata, Languages, and Programming (ICALP 2025)*, LIPIcs 334, Schloss Dagstuhl, 2025, pp. 160:1–160:19, doi:10.4230/LIPIcs.ICALP.2025.160: Section 3, Remark 12, p. 160:11 (recovering the reduction to uniform universality of distance-parity automata).
