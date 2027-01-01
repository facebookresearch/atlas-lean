# Pair energy after removing one particle

Let $\mathcal F_M$ be the [fermionic Fock space](fermionic-creation-and-annihilation-operators.md) of $M\ge1$ modes with the annihilation operators $a_1,\dots,a_M$. Let $P_1,\dots,P_r$ be linear combinations of the products $a_ja_i$, $1\le i,j\le M$, with complex coefficients, and put

$$
\mathcal E(x)=\sum_{p=1}^r\|P_px\|^2\qquad(x\in\mathcal F_M).
$$

Let $k\ge0$ be an integer. If $x$ lies in the $k$-particle sector, that is, in the span of the basis vectors with $k$ occupied modes, then

$$
\sum_{j=1}^M\|a_jx\|^2=k\,\|x\|^2\qquad\text{and}\qquad\sum_{j=1}^M\mathcal E(a_jx)=(k-2)\,\mathcal E(x).
$$

For $k\le1$ both sides of the second identity are $0$.

## Depends on

- [Fermionic creation and annihilation operators](fermionic-creation-and-annihilation-operators.md)

## Proof depends on

- [Canonical anticommutation relations](canonical-anticommutation-relations.md), for the signs in $a_ja_ia_l=a_ia_la_j$
- [Fermionic creation and annihilation operators](fermionic-creation-and-annihilation-operators.md), for the number operator

## Expansion

Compare the identity with the recursion in the cited article.

## Sources

- M. Lemm, B. Nachtergaele, S. Warzel and A. Young, *Recursive spectral relations and the charge vs neutral gap in fractional quantum Hall systems*, Journal of Mathematical Physics 67 (2026), 011901, <https://doi.org/10.1063/5.0292975>, Theorem 2.1(I) in the numbering of arXiv:2507.18814v1 (not read; unverified): background.
The statement in this form and its proof are derived here.
