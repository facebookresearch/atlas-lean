# Uniform word problem for finitely presented residually finite groups

There is a partial computable function on pairs $(P,w)$, where $P=\langle a_1,\ldots,a_n\mid r_1,\ldots,r_m\rangle$ is an encoded finite group presentation and $w$ is a word in its generators and their inverses, with the following property: whenever the group presented by $P$ is residually finite, the computation halts and returns whether $w$ represents its identity.

One algorithm works for all such presentations. No procedure recognizing residual finiteness is asserted, and no termination guarantee is made for presentations of groups that are not residually finite.

## Depends on

- [Finitely presented group](../finite-generation-and-presentation/finitely-presented-group.md)
- [Residually finite groups](../../../Geometry/geometric-group-theory/branch-and-thompson-groups/just-infinite-groups/is-residually-finite.md)

## Proof depends on

The prerequisites to separate are described under Expansion.

## Expansion

Specify an effective encoding of finite presentations, words and Boolean outputs. Separate effective enumeration of consequences of the relators and of maps to finite groups; prove termination of their interleaving under the residual-finiteness promise. This is a uniform partial algorithm on presentation-word pairs, not merely a computable predicate for one fixed quotient map.

## Sources

- M. Aschenbrenner, S. Friedl and H. Wilton, *Decision problems for 3-manifolds and their fundamental groups*, [arXiv:1405.6274](https://arxiv.org/abs/1405.6274), Definition 1.2 and Lemma 4.3 with its proof.
