# Iterates preserve an invariant subset

Let $f\colon X\to X$ be a function and $S\subseteq X$ a subset, possibly empty. Suppose that $f(x)\in S$ whenever $x\in S$. For every natural number $n$,

$$
f^{\circ n}(x)\in S \qquad\text{for every }x\in S,
$$

where $f^{\circ 0}$ is the identity on $X$ and $f^{\circ(n+1)}=f^{\circ n}\circ f$. Only forward invariance is required, not equality of $f(S)$ with $S$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`Set.MapsTo.iterate`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Function.lean#L154-L156 "Set.MapsTo.iterate").
