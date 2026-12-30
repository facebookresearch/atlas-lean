# The block coding preserves inclusion and equality of one-counter languages

Let $\mathcal A$ and $\mathcal A'$ be [real-time Büchi one-counter automata](../omega-languages-of-one-counter-automata/real-time-buchi-one-counter-automata.md) over a finite alphabet $\Sigma$ with at least two letters, let $h$ be the [coding of infinite words by blocks of zeros](coding-of-words-by-blocks-of-zeros.md) and $\mathcal L$ its [exceptional language](words-outside-the-coding.md). Then

$$
L(\mathcal A) \subseteq L(\mathcal A') \iff h(L(\mathcal A)) \cup \mathcal L \subseteq h(L(\mathcal A')) \cup \mathcal L,
$$

and the same holds with equality in place of inclusion on both sides.

## Depends on

- [Real-time Büchi one-counter automata](../omega-languages-of-one-counter-automata/real-time-buchi-one-counter-automata.md)
- [The coding of infinite words by blocks of zeros](coding-of-words-by-blocks-of-zeros.md)
- [The exceptional language of the block coding](words-outside-the-coding.md)

## Proof depends on

None.

## Expansion

A good expansion adds, from a source that settles them, pages stating that the block coding is injective and that its image is disjoint from the exceptional language, or a page stating these equivalences.

## Sources

- Olivier Finkel and Michał Skrzypczak, *On the expressive power of non-deterministic and unambiguous Petri nets over infinite words*, Fundamenta Informaticae 183(3–4), 2021, pp. 243–291, doi:10.3233/FI-2021-2088; read as arXiv:2107.04025v2, <https://arxiv.org/abs/2107.04025v2>, which carries the journal page numbers used here, supplies the coding (§4, p. 252), the fixed alphabet with at least two letters (§5, p. 263) and the statement of the two equivalences in the proof of Theorem 6.1, for $\mathcal A_z$, $\mathcal A_{z'}$ and the automata $\mathcal P_{g(z)}$, $\mathcal P_{g(z')}$ that accept $h(L(\mathcal A_z)) \cup \mathcal L$ and $h(L(\mathcal A_{z'})) \cup \mathcal L$ (§6, p. 264); their proof is derived here, using the disjoint decomposition of all infinite words over the enlarged alphabet that the source records (§4, p. 258).
