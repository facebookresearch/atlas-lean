# Independent Bernoulli sampling of a subset

Fix a set $U$ of indices and $p∈[0,1]$. The Bernoulli subset measure is the product law in which each index in $U$ is included independently with probability $p$, and each fixed index outside $U$ has inclusion probability zero. Mathlib transports the product of the two-valued coordinate laws to the space of sets by identifying a subset with its membership predicate. At $p=0$ this law equals the Dirac measure at the empty set; at $p=1$ it equals the Dirac measure at $U$.

## Idea

At a finite set of tested indices, specifying membership gives a cylinder event. The sampling rule concerns these coordinates and does not require listing every possible subset of an infinite index set.

## Statements

- [The Bernoulli subset measure](the-bernoulli-subset-measure.md) (`ProbabilityTheory.setBernoulli`)
