# Finite set

Let $\alpha$ be a type and $s$ a subset of $\alpha$. The set $s$ is *finite* if there are a natural number $n$ and a bijection between the elements of $s$ and $\{0, 1, \dots, n - 1\}$. Mathlib states this through the type of elements of $s$: it calls a type finite when it is in bijection with $\operatorname{Fin} n$, the type of the natural numbers below $n$, for some natural number $n$.

## Sources

- Herbert B. Enderton, Elements of Set Theory, Academic Press, 1977.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for a set as finite when the type of its elements is equivalent to $\operatorname{Fin} n$ for some $n$: `Set.Finite`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Finite/Defs.lean#L183-L185.
