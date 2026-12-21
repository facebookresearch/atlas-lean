# Scott topology

Let $X$ be a preorder and $D$ a family of its subsets. A set $U$ is open in the Scott topology relative to $D$ if and only if it is upward closed and satisfies the following test: whenever a nonempty directed member of $D$ has a least upper bound in $U$, that member meets $U$. The usual Scott topology takes $D$ to be all subsets.

## Idea

An upward-closed set can recognize membership by a finite stage of an increasing approximation only if it cannot contain the supremum while missing every approximant. The directed-set test captures this restriction without choosing a sequence.

## Statements

- [The Scott topology relative to a family of sets (`Topology.scott`)](the-scott-topology-relative-to-a-family-of-sets.md)

## In Mathlib

- [For orders with countable chain suprema, openness tested by a monotone predicate preserving these suprema](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/OmegaCompletePartialOrder.lean#L50 "Scott.IsOpen")
