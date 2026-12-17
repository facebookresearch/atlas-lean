# Binomial structure from rising factorials

Let $M$ be a commutative additive monoid equipped with operations $x\mapsto x^j$ for all $j\geq0$. For $n\geq0$, form the polynomial $P_n(T)=\prod_{i=0}^{n-1}(T+i)=\sum_j c_{n,j}T^j$ over $\mathbb N$, taking $P_0=1$. A binomial structure on $M$ consists of the condition that $x\mapsto m\cdot x$ is injective for each positive integer $m$, together with operations $B:M\times\mathbb N\to M$ satisfying

$$
n!\cdot B(x,n)=\sum_j c_{n,j}\cdot x^j.
$$

Here natural numbers act by repeated addition. The evaluation on the right uses only this action and the specified powers; a multiplication on $M$ is not required.

## Related results

- [Divided-power ideal](../../../../Algebra/polynomials/multivariate-polynomials/deep-power-sum-congruences/is-divided-power-ideal.md)
- [Ideals with divided powers are divided-power ideals](../../../../Algebra/polynomials/multivariate-polynomials/deep-power-sum-congruences/is-divided-power-ideal-2.md)

## Sources

- Q. R. Xantcha, [*Binomial Rings: Axiomatisation, Transfer and Classification*](https://arxiv.org/pdf/1104.1931v4), arXiv:1104.1931v4, §1, Definition 1, p. 4, for the classical condition on commutative unital rings using falling factorials. The additive-monoid structure with rising factorials and prescribed powers is the generality of the declaration.
- G. Horel, [*Binomial rings and homotopy theory*](https://arxiv.org/pdf/2211.02349v1), arXiv:2211.02349v1, §1, Definition 1.1, p. 3, including the torsion-free hypothesis in the classical case.
- Mathlib: [BinomialRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Binomial.lean#L75 "BinomialRing").
