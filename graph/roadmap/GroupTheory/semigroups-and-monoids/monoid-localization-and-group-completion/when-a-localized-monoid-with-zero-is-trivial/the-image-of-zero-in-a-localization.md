# The image of zero in a localization

Let $M,N$ be commutative monoids with absorbing zeros, $S$ a submonoid of $M$, and $f:M\to N$ a localization map at $S$. This means that $f$ is a monoid homomorphism, each $f(s)$ for $s\in S$ is invertible, each $z\in N$ satisfies $z f(s)=f(a)$ for some $s\in S$ and $a\in M$, and $f(a)=f(b)$ implies $ta=tb$ for some $t\in S$. Then $f(0)=0$.

Source: [Mathlib, `Submonoid.LocalizationMap.map_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/MonoidWithZero.lean#L41 "Submonoid.LocalizationMap.map_zero").
