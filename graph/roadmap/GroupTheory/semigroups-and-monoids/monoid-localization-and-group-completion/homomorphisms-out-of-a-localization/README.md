# Homomorphisms out of a localization

Let $M,N$ be commutative monoids, $S$ a submonoid of $M$, and $f:M\to N$ a localization map at $S$. This means that $f$ is a monoid homomorphism, each $f(s)$ for $s\in S$ is invertible, each $z\in N$ satisfies $z f(s)=f(a)$ for some $s\in S$ and $a\in M$, and $f(a)=f(b)$ implies $ta=tb$ for some $t\in S$. Let $P$ be a commutative monoid and $g:M\to P$ a monoid homomorphism that sends $S$ to invertible elements of $P$. The induced homomorphism $N\to P$ sends $z$ to $g(a)g(s)^{-1}$, using a representative $a\in M$, $s\in S$ with $z f(s)=f(a)$.

## Idea

To evaluate at a fraction, apply the original map separately to its numerator and denominator. Only the denominator image needs to be inverted.

Source: [Mathlib, `Submonoid.LocalizationMap.lift`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/Maps.lean#L83 "Submonoid.LocalizationMap.lift").

## Statements

- [Extending a map to fractions](extending-a-map-to-fractions.md)
- [Uniqueness of the extension to fractions](uniqueness-of-the-extension-to-fractions.md)
