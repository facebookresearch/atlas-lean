# Averaging over a finite group projects onto the fixed submodule

Let $G$ be a finite group, $k$ a commutative ring with identity in which $|G|\cdot 1_k$ is invertible,
and $V$ a $k$-module with a representation $\rho$ of $G$ by $k$-linear automorphisms. The average

$$
P=(|G|\cdot 1_k)^{-1}\sum_{g\in G}\rho(g)
$$

is a projection onto $V^G=\{v\in V:\rho(g)v=v\text{ for every }g\in G\}$: it sends every vector
into $V^G$ and restricts to the identity on $V^G$.

## Sources

- Mathlib, [`Representation.isProj_averageMap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Invariants.lean#L141 "Representation.isProj_averageMap").
