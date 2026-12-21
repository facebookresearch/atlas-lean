# Discrete uniformity

A uniform space $X$ has discrete uniformity when its entourages are exactly the subsets of $X\times X$ containing the diagonal $\{(x,x):x\in X\}$.

## Idea

The subspace $\{1/n:n=1,2,\ldots\}$ of the real line has discrete topology: each point is isolated. Yet the gaps between consecutive points tend to zero, so no positive distance threshold captures only equal pairs. Its metric uniformity is not discrete.

## Statements

- [Exact equality as a test of closeness (`DiscreteUniformity`)](exact-equality-as-a-test-of-closeness.md)

## In Mathlib

- [Every map from a space with discrete uniformity to a uniform space is uniformly continuous](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/UniformSpace/DiscreteUniformity.lean#L74 "DiscreteUniformity.uniformContinuous").
