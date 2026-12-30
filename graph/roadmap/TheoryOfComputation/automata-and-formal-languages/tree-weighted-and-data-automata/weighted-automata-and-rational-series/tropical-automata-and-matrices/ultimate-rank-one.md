# Ultimate rank one is undecidable for tropical matrix semigroups

Let $d$ be a positive integer. For a $d \times d$ matrix $M$ over
$\mathbb{Z}_{\max} = \mathbb{Z} \cup \{-\infty\}$, put an edge $i \to j$ of weight $M_{ij}$
whenever $M_{ij}$ is finite. The mean weight of a directed cycle is its total weight divided
by its length. The *critical graph* of $M$ is the union of the cycles of maximum mean weight;
it is empty if there are no cycles.

The *cyclicity* of a strongly connected component of the critical graph is the greatest
common divisor of the lengths of its directed cycles. The *ultimate rank* $\mathrm{ur}(M)$
is the sum of these cyclicities over all components of the critical graph, with empty sum $0$.

For a nonempty finite set $\Gamma$ of such matrices, let $\langle\Gamma\rangle$ consist of
all nonempty products of elements of $\Gamma$ under max-plus multiplication
$(AB)_{ij} = \max_{1 \le r \le d}(A_{ir} + B_{rj})$, where $-\infty$ absorbs addition.
The ultimate rank of the generated semigroup is

$$
\mathrm{ur}(\Gamma) = \min_{M \in \langle\Gamma\rangle} \mathrm{ur}(M).
$$

For $k \ge 1$ and $S \subseteq \mathbb{Z}_{\max}$, the problem $\mathrm{UR}_k(S)$ asks
whether $\mathrm{ur}(\Gamma) = 1$ for the set $\Gamma$ of $k$ given matrices with entries in $S$.
Their common dimension is part of the input, and finite entries are integers written in binary.

**Theorem.** $\mathrm{UR}_3(\{-\infty,-1,0,1\})$ is undecidable.

## Remarks

The source's claims beyond the statement above.

The published MFCS 2017 version states undecidability already for two matrices
(Theorems 8 and 9).

## Depends on

- [Semirings for weighted automata](../part-01/semirings-for-weighted-automata.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Directed cycle of a digraph](../../../../../GraphTheory/directed-graphs/erd-s-p-sa-property-for-directed-cycles/is-directed-cycle.md): positive lengths, including loops.
- [Strongly connected vertex set](../../../../../GraphTheory/directed-graphs/tournaments/highly-connected-tournaments/is-strongly-connected-on.md): components are maximal such nonempty sets.

## Proof depends on

- [Nonnegativity of the lower joint spectral radius of tropical matrices is undecidable](lower-joint-spectral-radius-threshold.md)
- [Duplicating blocks for ultimate rank one](duplicating-blocks-for-ultimate-rank-one.md)
- [Decidability transfers along mapping reductions](../../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Decidability by multi-stack machines is closed under complement](../../../../computability/decidable-and-recognizable-predicates/not.md)

## Expansion

Check the threshold conventions against Theorems 3 and 4 in §4. A decider for ultimate rank one on the three enlarged matrices would decide nonnegativity by reversing its Boolean answer. The added loop prevents ultimate rank zero even if an input product has no cycle.

## Sources

- L. Daviaud, P. Guillon and G. Merlet, "Comparison of max-plus automata and joint spectral radius of tropical matrices", in *42nd International Symposium on Mathematical Foundations of Computer Science (MFCS 2017)*, LIPIcs 83, paper 19, 2017, doi:10.4230/LIPIcs.MFCS.2017.19; read in arXiv:1612.02647v2: Theorems 3 and 4 of Section 4 with the definitions of the joint spectral radius and the ultimate rank, Theorem 5 (approximation), and Lemma 6 and the proof of Theorem 1 in Section 5 (the state count); Theorems 8 and 9 in the MFCS 2017 version.
