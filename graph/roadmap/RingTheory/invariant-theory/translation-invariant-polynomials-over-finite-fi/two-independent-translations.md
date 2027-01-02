# Composition forced by two independent translations

Let $q=p^k$ with $p$ prime and $k\ge1$. Let $S\subseteq\mathbb F_q$ be an $\mathbb F_p$-subspace containing $1$ and an element $a\notin\mathbb F_p$. Put $u=(a-a^p)^{p-1}$. For every $g\in\mathbb F_q[X]$ satisfying $g(X+s)=g(X)$ for all $s\in S$, there exists $f\in\mathbb F_q[X]$ such that

$$
g(X)=f\bigl(X^{p^2}-(1+u)X^p+uX\bigr).
$$

The equalities are polynomial identities. The subspace need not be spanned by $1$ and $a$.

## Depends on

- [The Galois field with pⁿ elements](../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Submodule](../../../Algebra/modules/submodule.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Polynomial shift](../../../Analysis/special-functions/bernoulli-polylog-clausen/inverting-shift-and-difference-operators/chapter5-polynomial-shift.md)
- [Substitution of one univariate polynomial into another](../../../Algebra/polynomials/univariate-polynomial-arithmetic/functional-decomposition-of-polynomials/composition.md)

## Proof depends on

- [The polynomial ring fixed by a translation subspace](the-fixed-polynomial-ring.md), for the subspace spanned by $1$ and $a$.
- [The roots of $X^p-X$ are the prime subfield](../../../FieldTheory/galois-theory/hilbert-90-and-galois-descent/additive-hilbert-s-theorem-90/roots-of-x-p-minus-x.md)
- [The Artin–Schreier map](../../../FieldTheory/galois-theory/hilbert-90-and-galois-descent/additive-hilbert-s-theorem-90/artin-schreier-map.md)
- [The $q$-th power map is an automorphism fixing exactly $\mathbb{F}_q$](../../../FieldTheory/finite-fields/structure-of-finite-fields/frobenius-is-an-automorphism.md)

## Sources

- Lucas da Silva Reis, [*Contemporary Topics in Finite Fields: Existence, Characterization, Construction and Enumeration Problems*](https://www.mat.ufmg.br/posgrad/wp-content/uploads/TesesDissertacoes/Tese114.pdf), PhD dissertation, Federal University of Minas Gerais, July 2018, §6.3.1, Corollary 6.3.4 and its proof, p. 71.
