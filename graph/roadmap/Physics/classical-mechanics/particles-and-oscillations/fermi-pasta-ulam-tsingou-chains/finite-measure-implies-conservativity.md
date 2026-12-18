# Conservativity of a map preserving finite measure

Let $\mu$ be a finite measure on a measurable space $X$ and let $T:X\to X$ be measurable with $\mu(T^{-1}B)=\mu(B)$ for every measurable $B$. Then $T$ is conservative: preimages of null sets are null, and for each measurable $A$ of positive measure some $x\in A$ satisfies $T^m x\in A$ for some integer $m\ge1$.

## Sources

- [Mathlib, `MeasureTheory.MeasurePreserving.conservative`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Dynamics/Ergodic/Conservative.lean#L53-L65).
