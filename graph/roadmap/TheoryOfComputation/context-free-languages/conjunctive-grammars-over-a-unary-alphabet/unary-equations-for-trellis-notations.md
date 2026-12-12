# Unary equations for notations recognized by trellis automata

For every trellis automaton on base-$k$ notations that accepts no string with a leading zero, a system of equations over sets of numbers has the accepted numbers as a component of its least solution.

Use the notation $(w)_k$, $(L)_k$ and the systems of equations over sets of numbers of the page on [finite automaton notations](unary-equations-for-finite-automaton-notations.md).

**Theorem (Jeż and Okhotin; Theorem 3 of the source).** Let $k \ge 2$ and let $M$ be a [trellis automaton](trellis-automata.md) over $\Sigma_k = \{0, \dots, k-1\}$ such that $L(M) \cap 0\Sigma_k^* = \varnothing$, that is, $M$ accepts no string with a leading zero. Then one can effectively construct a resolved system of equations over sets of numbers, using the operations $\cup$, $\cap$ and $+$ and singleton constants, whose least solution has a component $(L(M))_k = \{n : \text{the } k\text{-ary notation of } n \text{ is in } L(M)\}$.

## Depends on

- [Trellis automata](trellis-automata.md)

## Proof depends on

- [Unary equations for notations recognized by finite automata](unary-equations-for-finite-automaton-notations.md)

## Expansion

For $k \ge 4$ the source proves the theorem in three steps, each giving a system that still uses constant sets with a regular base-$k$ notation. Its Lemma 5 yields a component equal to the set of numbers $(1 w 1 0^\ell)_k$ for the strings $w$ with $w \ominus 1 \in L(M)$, where $\ominus 1$ subtracts one from the notation without changing its length. Its Lemma 6 yields $(1 \cdot L(M))_k$, and its Lemma 7 yields $(L(M))_k$ under the hypothesis on leading zeros. Theorem 2, on the page cited under "Proof depends on", then replaces each regular constant by a system with singleton constants. The bases $k = 2, 3$ go through its Lemma 3, which changes to base $k^2$ and replaces $M$ by a trellis automaton for the base-$k^2$ notations. The proofs rest on the closure of trellis automata under quotients by single strings and under block codes, on the fact that a unary trellis automaton language is regular (its Lemma 1), and on a distributivity lemma (its Lemma 4). A good expansion has a page for each of Lemmas 5, 6 and 7, one for the base change, and one for each of the supporting lemmas it uses.

## Sources

- A. Jeż and A. Okhotin, "Conjunctive grammars over a unary alphabet: undecidability and unbounded growth", *Theory of Computing Systems* 46(1), 2010, pp. 27–58, doi:10.1007/s00224-008-9139-5; read in the authors' manuscript of this paper at <https://ii.uni.wroc.pl/~aje/prace/CSR2007.pdf>, in the numbering of that manuscript: Theorem 3 of Section 4 with Lemmas 1, 3, 4, 5, 6 and 7, and the proof of Theorem 3.
