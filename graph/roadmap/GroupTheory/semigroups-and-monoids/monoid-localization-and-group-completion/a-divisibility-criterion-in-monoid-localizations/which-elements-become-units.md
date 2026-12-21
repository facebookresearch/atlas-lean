# Which elements become units?

Let $M,N$ be commutative monoids, $S$ a submonoid of $M$, and $f:M\to N$ a localization map at $S$. This means that $f$ is a monoid homomorphism, each $f(s)$ for $s\in S$ is invertible, each $z\in N$ satisfies $z f(s)=f(a)$ for some $s\in S$ and $a\in M$, and $f(a)=f(b)$ implies $ta=tb$ for some $t\in S$. For $a\in M$, the image $f(a)$ is invertible precisely when $a$ divides some element of $S$: there exist $s\in S$ and $b\in M$ with $s=ab$.

Source: [Mathlib, `Submonoid.LocalizationMap.map_isUnit_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/Divisibility.lean#L24 "Submonoid.LocalizationMap.map_isUnit_iff").
