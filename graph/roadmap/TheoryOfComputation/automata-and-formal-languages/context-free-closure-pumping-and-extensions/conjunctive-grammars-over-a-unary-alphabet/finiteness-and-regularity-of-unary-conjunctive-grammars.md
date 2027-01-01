# Finiteness and regularity of unary conjunctive grammars are undecidable

There is no algorithm that decides, given a [conjunctive grammar](conjunctive-grammars.md) $G$ over the alphabet $\{a\}$, whether $L(G)$ is finite, and none that decides whether $L(G)$ is regular.

More precisely, there is a computable function that assigns to every Turing machine $T$ a conjunctive grammar $G_T$ over $\{a\}$ such that $L(G_T)$ is empty if $T$ accepts no input, and is infinite and not regular if $T$ accepts some input. Hence neither the set of grammars $G$ over $\{a\}$ with $L(G)$ finite nor the set of those with $L(G)$ regular is recursively enumerable.

## Depends on

- [Conjunctive grammars](conjunctive-grammars.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Accepting computations of a Turing machine as a unary conjunctive language](unary-encodings-of-turing-machine-computations.md)
- [Effective closure of conjunctive languages under union, intersection and concatenation](effective-closure-of-conjunctive-languages.md)
- [Mem language powers Of Four Grammar iff](mem-language-powers-of-four-grammar-iff.md)
- [Not is Regular language powers Of Four Grammar](not-is-regular-language-powers-of-four-g.md)
- [Emptiness is not recognizable](../../../computability/undecidable-properties-of-programs/emptiness-and-equivalence-problems-for-programs/not-tm2-recognizable-empty.md)

## Expansion

A good expansion first compares the statement with Theorem 5 of the paper of Jeż and Okhotin, then gives a page for the construction, from a Turing machine $T$, of a deterministic machine that accepts the empty string if $T$ accepts some input and accepts nothing otherwise.

## Sources

- A. Jeż and A. Okhotin, *Conjunctive grammars over a unary alphabet: undecidability and unbounded growth*, Theory of Computing Systems 46(1) (2010), 27–58, <https://doi.org/10.1007/s00224-008-9139-5>, Theorem 5 (not read; unverified), for the undecidability of finiteness and of regularity.

The statement on $G_T$ and the last sentence are derived here.
