# The rational numbers as a dense subspace of the real line

The inclusion $\mathbb Q\to\mathbb R$ with the usual topologies is a dense embedding: it is injective, the rational topology is the topology induced by the inclusion, and its image is dense in $\mathbb R$.

## Idea

Every open interval of reals contains a rational, which gives density. A limit of rationals can be irrational, so the embedding induces the usual topology on the rationals but its image is not closed in the real line.

## Statements

- [The rationals embed densely into the real line (`Rat.isDenseEmbedding_coe_real`)](the-rationals-embed-densely-into-the-real-line.md)

## In Mathlib

- [Compact subsets of the rational subspace have empty interior there](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Instances/RatLemmas.lean#L48 "Rat.interior_compact_eq_empty")
