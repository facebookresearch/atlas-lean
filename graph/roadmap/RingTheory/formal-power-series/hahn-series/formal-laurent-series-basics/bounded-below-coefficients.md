# Formal Laurent series

Fix a set $A$ with a distinguished element $0$. A **formal Laurent series** with coefficients in $A$ is an integer-indexed family $(a_i)_{i\in\mathbb Z}$ such that $a_i=0$ for all $i$ below some integer bound. It is denoted by $\sum_{i\in\mathbb Z}a_iX^i$. This is the integer-exponent case of a Hahn series: its support is the set of indices with nonzero coefficient. No addition or multiplication on the coefficient set is needed to define the series itself.

## Sources

- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2 (16 June 2008), §16.8.2, pp. 447–448, for a commutative coefficient ring; the underlying coefficient-family definition here requires only a zero.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [LaurentSeries](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LaurentSeries.lean#L100 "LaurentSeries").
