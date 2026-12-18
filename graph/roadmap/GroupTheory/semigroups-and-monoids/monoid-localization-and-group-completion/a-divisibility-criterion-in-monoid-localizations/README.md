# A divisibility criterion in monoid localizations

Let $M,N$ be commutative monoids, $S$ a submonoid of $M$, and $f:M\to N$ a localization map at $S$. This means that $f$ is a monoid homomorphism, each $f(s)$ for $s\in S$ is invertible, each $z\in N$ satisfies $z f(s)=f(a)$ for some $s\in S$ and $a\in M$, and $f(a)=f(b)$ implies $ta=tb$ for some $t\in S$. For any $a,b\in M$, the element $f(a)$ divides $f(b)$ in $N$ if and only if there exists $s\in S$ such that $a$ divides $sb$ in $M$. Here $u$ divides $v$ if $v=uw$ for some $w$ in the same monoid.

## Idea

The extra factor on the right is allowed to be any denominator, rather than a fixed element of the original monoid.

Source: [Mathlib, `Submonoid.LocalizationMap.map_dvd_map`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/Divisibility.lean#L33 "Submonoid.LocalizationMap.map_dvd_map").

## Statements

- [Testing divisibility by clearing a denominator](testing-divisibility-by-clearing-a-denominator.md)
- [Which elements become units?](which-elements-become-units.md)
