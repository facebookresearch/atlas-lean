# Unary equations for notations recognized by trellis automata

For every trellis automaton on base-$k$ notations that accepts no string with a leading zero, a system of equations over sets of numbers has the accepted numbers as a component of its least solution.

Fix $k \ge 2$ and the alphabet $\Sigma_k = \{0, 1, \dots, k-1\}$ of $k$-ary digits. A string $w = d_{n-1} \cdots d_1 d_0$ over $\Sigma_k$ denotes the number $(w)_k = \sum_{i=0}^{n-1} d_i k^i$, so that the empty string denotes $0$, and a language $L \subseteq \Sigma_k^*$ denotes the set $(L)_k = \{(w)_k : w \in L\}$ of natural numbers. A *system of equations over sets of numbers* has variables $X_1, \dots, X_n$ ranging over subsets of $\mathbb{N}$ and, for each variable, one equation $X_i = \varphi_i(X_1, \dots, X_n)$ whose right-hand side is built from the variables and the singleton constants $\{m\}$ by union $\cup$, intersection $\cap$ and the addition of sets $S + T = \{m + n : m \in S,\ n \in T\}$. It has a least solution for componentwise inclusion.

**Theorem (Jeż and Okhotin; Theorem 3 of the source).** Let $k \ge 2$ and let $M$ be a [trellis automaton](trellis-automata.md) over $\Sigma_k = \{0, \dots, k-1\}$ such that $L(M) \cap 0\Sigma_k^* = \varnothing$, that is, $M$ accepts no string with a leading zero. Then one can effectively construct a resolved system of equations over sets of numbers, using the operations $\cup$, $\cap$ and $+$ and singleton constants, whose least solution has a component $(L(M))_k = \{n : \text{the } k\text{-ary notation of } n \text{ is in } L(M)\}$.

## Depends on

- [Trellis automata](trellis-automata.md)

## Proof depends on

- [Unary equations for notations recognized by finite automata](unary-equations-for-finite-automaton-notations.md)

## Expansion

For $k \ge 4$ the source proves the theorem in three steps, each giving a system that still uses constant sets with a regular base-$k$ notation. Its Lemma 5 yields a component equal to the set of numbers $(1 w 1 0^\ell)_k$ with $\ell \ge 0$, $w \notin (k-1)^*$ and $w \oplus 1 \in L(M)$, where $w \oplus 1$ is the string of the same length as $w$ that denotes the number one larger. Its Lemma 6 yields $(1 \cdot L(M))_k$, and its Lemma 7 yields $(L(M))_k$ under the hypothesis on leading zeros. Theorem 2, on the page cited under "Proof depends on", then replaces each regular constant by a system with singleton constants. The bases $k = 2, 3$ go through its Lemma 3, which changes to base $k^2$ and replaces $M$ by a trellis automaton for the base-$k^2$ notations. The proofs rest on the closure of trellis automata under quotients by single strings and under block codes, on its Lemma 1, that the intersection of a linear conjunctive language with $u a^* v$ is regular, which it derives from the fact, cited to its reference [13], that a trellis automaton language over a unary alphabet is regular, and on a distributivity lemma (its Lemma 4). A good expansion has a page for each of Lemmas 5, 6 and 7, one for the base change, and one for each of the supporting lemmas it uses.

## Sources

- A. Jeż and A. Okhotin, "Conjunctive grammars over a unary alphabet: undecidability and unbounded growth", *Theory of Computing Systems* 46(1), 2010, pp. 27–58, doi:10.1007/s00224-008-9139-5; read in the authors' manuscript of this paper at <https://ii.uni.wroc.pl/~aje/prace/CSR2007.pdf>, in the numbering of that manuscript: Theorem 3 of Section 4 with Lemmas 1, 3, 4, 5, 6 and 7, and the proof of Theorem 3.
