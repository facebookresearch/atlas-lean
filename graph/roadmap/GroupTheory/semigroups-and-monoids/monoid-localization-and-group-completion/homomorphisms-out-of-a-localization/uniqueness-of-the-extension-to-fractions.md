# Uniqueness of the extension to fractions

Let $M,N$ be commutative monoids, $S$ a submonoid of $M$, and $f:M\to N$ a localization map at $S$. This means that $f$ is a monoid homomorphism, each $f(s)$ for $s\in S$ is invertible, each $z\in N$ satisfies $z f(s)=f(a)$ for some $s\in S$ and $a\in M$, and $f(a)=f(b)$ implies $ta=tb$ for some $t\in S$. Let $P$ be a commutative monoid and $g:M\to P$ a monoid homomorphism taking each $s\in S$ to a unit. If a monoid homomorphism $j:N\to P$ satisfies $j(f(a))=g(a)$ for every $a\in M$, then the induced homomorphism extending $g$ to $N$ equals $j$.

Source: [Mathlib, `Submonoid.LocalizationMap.lift_unique`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/Maps.lean#L188 "Submonoid.LocalizationMap.lift_unique").
