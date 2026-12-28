# Effective closure of conjunctive languages under union, intersection and concatenation

Let $\Sigma$ be a finite nonempty alphabet. There is an algorithm that, given two [conjunctive grammars](conjunctive-grammars.md) $G_1$ and $G_2$ over $\Sigma$, constructs conjunctive grammars over $\Sigma$ for the languages

$$
L(G_1) \cup L(G_2), \qquad L(G_1) \cap L(G_2), \qquad L(G_1)\, L(G_2) = \{uv : u \in L(G_1),\ v \in L(G_2)\} .
$$

There is also an algorithm that constructs, for a finite language $F \subset \Sigma^*$ given by the list of its strings, a conjunctive grammar that generates $F$; the empty language is included.

## Depends on

- [Conjunctive grammars](conjunctive-grammars.md)

## Proof depends on

- [Nonterminal Languages eq lfp](nonterminal-languages-eq-lfp.md)

## Expansion

A good expansion first finds the locator of these closure properties in the paper of Jeż and Okhotin, or in the literature on conjunctive grammars that it cites, and compares the constructions, then gives a page for the disjoint union of two grammars, in which each nonterminal keeps its language.

## Sources

- A. Jeż and A. Okhotin, *Conjunctive grammars over a unary alphabet: undecidability and unbounded growth*, Theory of Computing Systems 46(1) (2010), 27–58, <https://doi.org/10.1007/s00224-008-9139-5>, Section 2 (not read; unverified), for conjunctive grammars and their language equations.

The closure statement is derived here.
