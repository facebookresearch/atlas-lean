# Membership for conjunctive grammars is decidable, and equivalence is co-recursively enumerable

Let $\Sigma$ be a finite nonempty alphabet.

1. There is an algorithm that decides, given a [conjunctive grammar](conjunctive-grammars.md) $G$ over $\Sigma$ and a string $w \in \Sigma^*$, whether $w \in L(G)$.
2. The set of pairs $(G, G')$ of conjunctive grammars over $\Sigma$ with $L(G) = L(G')$ is co-recursively enumerable: its complement is recursively enumerable.
3. For every fixed conjunctive language $L_0 \subseteq \Sigma^*$ the set of conjunctive grammars $G$ over $\Sigma$ with $L(G) = L_0$ is co-recursively enumerable.

## Depends on

- [Conjunctive grammars](conjunctive-grammars.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Co-recognizability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)

## Proof depends on

- [Nonterminal Languages eq lfp](nonterminal-languages-eq-lfp.md)

## Expansion

A good expansion first finds the locator in the paper of Jeż and Okhotin at which membership of the equivalence problem in co-r.e. is used, then gives a page for the language equations restricted to the strings of length at most $m$, whose least solution is reached after finitely many steps and is the restriction of the least solution of the full system.

## Sources

- A. Jeż and A. Okhotin, *Conjunctive grammars over a unary alphabet: undecidability and unbounded growth*, Theory of Computing Systems 46(1) (2010), 27–58, <https://doi.org/10.1007/s00224-008-9139-5>, Theorem 4 (not read; unverified), for equivalence to a fixed language as a co-r.e. problem.

The main result is derived here.
