# A divisibility criterion in monoid localizations

Let $M,N$ be commutative monoids, $S$ a submonoid of $M$, and $f:M\to N$ a localization map at $S$. This means that $f$ is a monoid homomorphism, each $f(s)$ for $s\in S$ is invertible, each $z\in N$ satisfies $z f(s)=f(a)$ for some $s\in S$ and $a\in M$, and $f(a)=f(b)$ implies $ta=tb$ for some $t\in S$. For any $a,b\in M$, the element $f(a)$ divides $f(b)$ in $N$ if and only if there exists $s\in S$ such that $a$ divides $sb$ in $M$. Here $u$ divides $v$ if $v=uw$ for some $w$ in the same monoid.

## Idea

The quotient witnessing divisibility in $N$ may itself have a denominator. Write it as a fraction and clear that denominator; if two elements of $M$ then have the same image, a further factor from $S$ makes them equal in $M$.

Sources:

- [Mathlib, `Submonoid.LocalizationMap.map_dvd_map`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/Divisibility.lean#L33 "Submonoid.LocalizationMap.map_dvd_map").
- [Mathlib, `Submonoid.LocalizationMap.map_isUnit_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/Divisibility.lean#L24 "Submonoid.LocalizationMap.map_isUnit_iff").

## Statements

- [Testing divisibility by clearing a denominator](testing-divisibility-by-clearing-a-denominator.md)
- [Which elements become units?](which-elements-become-units.md) — Taking $b=1$ tests invertibility: $f(a)$ is a unit exactly when it divides $f(1)=1$.
