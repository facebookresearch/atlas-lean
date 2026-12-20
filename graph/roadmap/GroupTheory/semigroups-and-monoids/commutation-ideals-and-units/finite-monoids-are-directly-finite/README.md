# Finite monoids are directly finite

Every finite monoid $M$ is directly finite: whenever $a,b\in M$ satisfy $ab=1$, they also satisfy $ba=1$. Commutativity is not assumed.

## Idea

From $ab=1$, left multiplication by $b$ has a left inverse, so it is injective. On a finite carrier it is also onto: there is a $c$ with $bc=1$, and $a=a(bc)=(ab)c=c$.

Source: [Mathlib, `instIsDedekindFiniteMonoidOfFinite`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/DedekindFinite.lean#L17 "instIsDedekindFiniteMonoidOfFinite").

## Statements

- [One-sided inverses in a finite monoid are two-sided](one-sided-inverses-in-a-finite-monoid-are-two-si.md)
