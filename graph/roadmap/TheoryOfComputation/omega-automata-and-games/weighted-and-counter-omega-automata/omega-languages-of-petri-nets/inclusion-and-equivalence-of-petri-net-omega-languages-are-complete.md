# Inclusion and equivalence of Petri net ω-languages are Π¹₂-complete

Let $\Omega$ be the alphabet fixed on the page of [real-time Büchi one-counter automata](../omega-languages-of-one-counter-automata/real-time-buchi-one-counter-automata.md), let $\Gamma = \Omega \cup \{A', B', 0'\}$ for three letters $A'$, $B'$ and $0'$ not in $\Omega$ (the source writes the added letters as $A$, $B$ and $0$, which $\Omega$ already contains), and let $(\mathcal P_z)_{z \in \mathbb N}$ be an effective enumeration (Gödel numbering) of the [real-time Büchi $4$-blind-counter automata](real-time-buchi-blind-counter-automata.md) over $\Gamma$: the map $z \mapsto \mathcal P_z$ is computable, every such automaton occurs, and an index of a given automaton can be computed from it. The source fixes no particular numbering; the page assumes one of this kind. Then the sets

$$
\{(z, z') \in \mathbb N^2 : L(\mathcal P_z) = L(\mathcal P_{z'})\}
\quad\text{and}\quad
\{(z, z') \in \mathbb N^2 : L(\mathcal P_z) \subseteq L(\mathcal P_{z'})\}
$$

are [$\Pi^1_2$-complete](../../../degrees-and-hierarchies/analytical-hierarchy/is-analytical-pi-complete.md), subsets of $\mathbb N^2$ being identified with subsets of $\mathbb N$ through a computable pairing function.

## Remarks

The source's claims beyond the statement above. The source states this result for $\omega$-languages of [Petri nets](../../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/place-transition-petri-nets.md), which, recalling earlier work, it reads as automata with partially blind counters (p. 245; Theorem 6.1, p. 264), so that these problems lie at the second level of the [analytical hierarchy](../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md) and are complete there. For every countable ordinal $\alpha \ge 2$, the sets of indices $z$ for which $L(\mathcal P_z)$ belongs to $\boldsymbol\Sigma^0_\alpha$, belongs to $\boldsymbol\Pi^0_\alpha$, or is Borel at all, are $\Pi^1_2$-hard (Theorem 5.2, p. 263).

## Depends on

- [Real-time Büchi blind-counter automata](real-time-buchi-blind-counter-automata.md)
- [Real-time Büchi one-counter automata](../omega-languages-of-one-counter-automata/real-time-buchi-one-counter-automata.md)
- [$\Pi^1_n$-completeness under injective reductions](../../../degrees-and-hierarchies/analytical-hierarchy/is-analytical-pi-complete.md)

## Proof depends on

- [Inclusion and equality of blind-counter ω-languages lie in Π¹₂](inclusion-of-blind-counter-languages-is-pi12.md)
- [Inclusion and equivalence of real-time Büchi one-counter automata are Π¹₂-complete](../omega-languages-of-one-counter-automata/inclusion-of-one-counter-omega-languages.md)
- [The block coding of a one-counter language, joined with the exceptional language, is accepted with four blind counters](four-blind-counter-image-of-a-one-counter-language.md)
- [Order reflection by adjoining the exceptional language](order-reflection-by-adjoining-the-exceptional-language.md)
- [$\Pi^1_n$-hardness under injective reductions](../../../degrees-and-hierarchies/analytical-hierarchy/is-analytical-pi-hard.md)

## Sources

- Olivier Finkel and Michał Skrzypczak, *On the expressive power of non-deterministic and unambiguous Petri nets over infinite words*, Fundamenta Informaticae 183(3–4), 2021, pp. 243–291, doi:10.3233/FI-2021-2088; read as arXiv:2107.04025v2, <https://arxiv.org/abs/2107.04025v2>, which carries the journal page numbers used here: §6, Theorem 6.1 and the hardness part of its proof (p. 264), membership in $\Pi^1_2$ being taken from [Inclusion and equality of blind-counter ω-languages lie in Π¹₂](inclusion-of-blind-counter-languages-is-pi12.md); §5, the Gödel numberings and Theorem 5.2 (pp. 262–263); §1, Petri nets as partially blind multicounter automata (p. 245).
