# The rational numbers as a dense subspace of the real line

The inclusion $\mathbb Q\to\mathbb R$ with the usual topologies is a dense embedding: it is injective, the rational topology is the topology induced by the inclusion, and its image is dense in $\mathbb R$.

## Idea

An open interval around a real number contains rationals, but it need not contain a particular real limit as a rational point. The embedding preserves the topology without making the rationals closed in the real line.

## Statements

- [The rationals embed densely into the real line (`Rat.isDenseEmbedding_coe_real`)](the-rationals-embed-densely-into-the-real-line.md)

## In Mathlib

- [Compact subsets of the rational subspace have empty interior there](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Instances/RatLemmas.lean#L48 "Rat.interior_compact_eq_empty")
