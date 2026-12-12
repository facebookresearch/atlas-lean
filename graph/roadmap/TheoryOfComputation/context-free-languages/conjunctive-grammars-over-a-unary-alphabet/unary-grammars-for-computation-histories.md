# Unary conjunctive grammars for the valid and invalid computations of a Turing machine

For every Turing machine, conjunctive grammars over $\{a\}$ generate the unary notations of its valid accepting computations and of the strings that are not valid ones.

Use the notation $(w)_k$ and $(L)_k$ of the page on [finite automaton notations](unary-equations-for-finite-automaton-notations.md). For a Turing machine $T$ with input alphabet $\Omega$, take the encoding $C_T$ of [valid computations](valid-computations-are-trellis-recognized.md), written over an alphabet of digits $\Sigma_k = \{0, \dots, k-1\}$ for a suitable $k$, with $0 \notin \Omega$, so that no string of $\mathrm{VALC}(T)$ has a leading zero. Put $\mathrm{INVALC}(T) = (\Sigma_k^* \setminus 0\Sigma_k^*) \setminus \mathrm{VALC}(T)$.

**Lemma (Jeż and Okhotin; Lemma 8 of the source).** For every Turing machine $T$ one can effectively construct [conjunctive grammars](conjunctive-grammars.md) $G$ and $G'$ over $\{a\}$ such that $L(G) = \{a^n : n \in (\mathrm{VALC}(T))_k\}$ and $L(G') = \{a^n : n \in (\mathrm{INVALC}(T))_k\}$, where $k$ is the size of the alphabet used for encoding the computations.

## Depends on

- [Conjunctive grammars](conjunctive-grammars.md)
- [The valid computations of a Turing machine form a trellis automaton language](valid-computations-are-trellis-recognized.md)

## Proof depends on

- [Unary conjunctive grammars for the numbers whose notations a trellis automaton accepts](unary-grammars-for-trellis-notations.md)

## Sources

- A. Jeż and A. Okhotin, "Conjunctive grammars over a unary alphabet: undecidability and unbounded growth", *Theory of Computing Systems* 46(1), 2010, pp. 27–58, doi:10.1007/s00224-008-9139-5; read in the authors' manuscript of this paper at <https://ii.uni.wroc.pl/~aje/prace/CSR2007.pdf>, in the numbering of that manuscript: Lemma 8 of Section 5 and the two paragraphs before it.
