# Inclusion and equality of blind-counter ω-languages lie in Π¹₂

Let $\Gamma$ be a finite alphabet and $(\mathcal P_z)_{z \in \mathbb N}$ an effective enumeration (Gödel numbering) of the [real-time Büchi $4$-blind-counter automata](real-time-buchi-blind-counter-automata.md) over $\Gamma$: the map $z \mapsto \mathcal P_z$ is computable, every such automaton occurs, and an index of a given automaton can be computed from it. The source fixes no particular numbering; the page assumes one of this kind. The sets

$$
\{(z, z') \in \mathbb N^2 : L(\mathcal P_z) \subseteq L(\mathcal P_{z'})\}
\quad\text{and}\quad
\{(z, z') \in \mathbb N^2 : L(\mathcal P_z) = L(\mathcal P_{z'})\}
$$

belong to the [analytical class $\Pi^1_2$](../../../degrees-and-hierarchies/analytical-hierarchy/is-analytical-pi.md), subsets of $\mathbb N^2$ being identified with subsets of $\mathbb N$ through a computable pairing function.

## Remarks

The source's claims beyond the statement above. The source states this membership and obtains it from the fact that, for Turing machines reading infinite words, inclusion and equality of the accepted $\omega$-languages lie in $\Pi^1_2$, which it cites from its references (proof of Theorem 6.1, p. 264).

## Depends on

- [Real-time Büchi blind-counter automata](real-time-buchi-blind-counter-automata.md)
- [The analytical class $\Pi^1_n$](../../../degrees-and-hierarchies/analytical-hierarchy/is-analytical-pi.md)

## Proof depends on

None.

## Expansion

A good expansion adds a page coding the runs of these automata on infinite words as functions from $\mathbb N$ to $\mathbb N$, with being an accepting run expressed as an arithmetical property of the index, the word and the run.

## Sources

- O. Finkel and M. Skrzypczak, *On the expressive power of non-deterministic and unambiguous Petri nets over infinite words*, Fundamenta Informaticae 183(3–4), 2021, pp. 243–291, doi:10.3233/FI-2021-2088; read as arXiv:2107.04025v2, <https://arxiv.org/abs/2107.04025v2>, which carries the journal page numbers used here, supplies the automata and their Gödel numbering (§2.1, pp. 247–248; §5, pp. 262–263); the membership in $\Pi^1_2$ is derived here.
