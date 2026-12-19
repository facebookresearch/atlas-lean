# Testing equality by mutual acceptance

Fix an inverse semigroup presentation $\mathrm{Inv}\langle X\mid R\rangle$. For every nonempty word $w$ on the generators and their formal inverses, write $[w]$ for its image in the presented semigroup and $\mathcal A_w$ for its Schützenberger automaton. For any two such words $u,v$ the following are equivalent:

1. $[u]=[v]$.
2. $\mathcal A_u$ and $\mathcal A_v$ are the same automaton, with both distinguished vertices taken into account.
3. $\mathcal A_u$ accepts $v$ and $\mathcal A_v$ accepts $u$.

The two acceptance tests concern the words themselves, not a search for alternative representatives. This criterion does not require the automata to be finite.

## Depends on

- [The Schützenberger automaton of a nonempty word](schutzenberger-automaton.md)
- [The inverse semigroup word problem](../semigroup-word-problem.md)

## Proof depends on

- [Uniqueness and existence of inverses in a presented inverse semigroup](../semigroup-exists-unique-inverse.md)

## Sources

- E. Rodaro and P. V. Silva, *Amalgams of inverse semigroups and reversible two-counter machines*, Journal of Pure and Applied Algebra 217 (2013), read as [arXiv:1105.1905v1](https://arxiv.org/abs/1105.1905v1), §2, p. 4, the equivalences following the definition of the Schützenberger automaton.
