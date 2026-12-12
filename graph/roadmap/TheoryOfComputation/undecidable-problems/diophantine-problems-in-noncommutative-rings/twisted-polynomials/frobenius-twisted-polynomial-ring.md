# The Frobenius-twisted polynomial ring

Let $K$ be a field of characteristic $p>0$ and let $q=p^e$ with an integer $e\geq 1$. The ring $K\{\tau\}$ consists of finite sums $\sum_{i\geq 0} a_i\tau^i$ with coefficients $a_i\in K$ on the left. Addition is coefficientwise, the constant polynomials form a copy of $K$, and multiplication is distributive with

$$
\tau a=a^q\tau \qquad(a\in K).
$$

The zero polynomial has all coefficients zero; the constant polynomial $1$ is the multiplicative identity.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Univariate skew-polynomial Ore ring](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/skew-polynomial-ore-ring.md)

## Proof depends on

None.

## Sources

- A. Eggink, [*Hilbert’s Tenth Problem for some Noncommutative Rings*](https://arxiv.org/abs/2410.03485v1), arXiv:2410.03485v1, Definition 1.2.1 and the coefficient formula in the proof of Lemma 6.1.6.
- A. Eggink, [*Diophantine Maps*](https://studenttheses.uu.nl/handle/20.500.12932/47603), Utrecht University master’s thesis (2024), Definition 1.3.1 and Notation 7.1.1.
- The general skew-polynomial construction in pinned Mathlib is [`SkewPolynomial`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/SkewPolynomial/Basic.lean#L94 "SkewPolynomial"); the endomorphism here is the $q$-power Frobenius.
