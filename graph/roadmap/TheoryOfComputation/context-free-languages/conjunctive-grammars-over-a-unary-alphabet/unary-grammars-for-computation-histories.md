# Unary conjunctive grammars for the valid and invalid computations of a Turing machine

For every Turing machine, conjunctive grammars over $\{a\}$ generate the unary notations of its valid accepting computations and of the strings that are not valid ones.

Fix $k \ge 2$ and the alphabet $\Sigma_k = \{0, 1, \dots, k-1\}$ of $k$-ary digits. A string $w = d_{n-1} \cdots d_1 d_0$ over $\Sigma_k$ denotes the number $(w)_k = \sum_{i=0}^{n-1} d_i k^i$, so that the empty string denotes $0$, and a language $L \subseteq \Sigma_k^*$ denotes the set $(L)_k = \{(w)_k : w \in L\}$ of natural numbers. For a Turing machine $T$ with input alphabet $\Omega$, take the encoding $C_T$ asserted by Proposition 1 of the source, on the page about [valid computations](valid-computations-are-trellis-recognized.md), which the source does not fix, written over an alphabet of digits $\Sigma_k = \{0, \dots, k-1\}$ for a suitable $k$, with $0 \notin \Omega$, so that no string of $\mathrm{VALC}(T)$ has a leading zero. Put $\mathrm{INVALC}(T) = (\Sigma_k^* \setminus 0\Sigma_k^*) \setminus \mathrm{VALC}(T)$.

**Lemma (Jeż and Okhotin; Lemma 8 of the source).** For every Turing machine $T$ one can effectively construct [conjunctive grammars](conjunctive-grammars.md) $G$ and $G'$ over $\{a\}$ such that $L(G) = \{a^n : n \in (\mathrm{VALC}(T))_k\}$ and $L(G') = \{a^n : n \in (\mathrm{INVALC}(T))_k\}$, where $k$ is the size of the alphabet used for encoding the computations.

## Remarks

The source's claims beyond the statement above. "Define the language INVALC(T) as (Σk∗ \ 0Σk∗) \ VALC(T). These elaborations do not affect Proposition 1, so that Theorem 3 can be used to obtain the following result:" (Section 5, before Lemma 8). "The family of linear conjunctive languages is known to be closed under all Boolean operations." (Section 2, before Lemma 1; with Theorem 1, which makes linear conjunctive grammars and trellis automata effectively interchangeable).

## Depends on

- [Conjunctive grammars](conjunctive-grammars.md)
- [The valid computations of a Turing machine form a trellis automaton language](valid-computations-are-trellis-recognized.md)

## Proof depends on

- [Unary conjunctive grammars for the numbers whose notations a trellis automaton accepts](unary-grammars-for-trellis-notations.md)

## Sources

- A. Jeż and A. Okhotin, "Conjunctive grammars over a unary alphabet: undecidability and unbounded growth", *Theory of Computing Systems* 46(1), 2010, pp. 27–58, doi:10.1007/s00224-008-9139-5; read in the authors' manuscript of this paper at <https://ii.uni.wroc.pl/~aje/prace/CSR2007.pdf>, in the numbering of that manuscript: Lemma 8 of Section 5 and the two paragraphs before it.
