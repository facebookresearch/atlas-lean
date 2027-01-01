# Clearing polynomial denominators by scaling the roots

Let $A$ be a commutative ring with identity, $S\subseteq A$ a multiplicatively closed set containing $1$, and $\iota:A\to B$ a localization of $A$ at $S$. Let $p=\sum_i a_i X^i\in B[X]$ have leading coefficient in $\iota(A)$. Write $I=\{i\in\mathbb N:a_i\ne 0\}$ and $d=\max I$ when $I$ is nonempty. For $p=0$ take $d=0$ and the leading coefficient to be $0$.

Let $s\in S$ be the chosen common denominator of the family $(a_i)_{i\in I}$, so $\iota(s)a_i\in\iota(A)$ for every $i\in I$. Then the polynomial

$$\sum_{i\in I} a_i\,\iota(s)^{d-i} X^i$$

is the image of a polynomial in $A[X]$ under the map that applies $\iota$ to each coefficient. The sum is empty for $p=0$. Neither injectivity of $\iota$ nor regularity of the elements of $S$ is required.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsLocalization.scaleRoots_commonDenom_mem_lifts](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/Integral.lean#L244 "IsLocalization.scaleRoots_commonDenom_mem_lifts"), with the choice [IsLocalization.commonDenom](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/Integer.lean#L116 "IsLocalization.commonDenom").
