# No irreducible polynomial is fixed by a translation space of dimension at least two

Let $q=p^k$ with $p$ prime and $k\ge1$. Let $S\subseteq\mathbb F_q$ be an $\mathbb F_p$-subspace with $\dim_{\mathbb F_p} S\ge2$. There is no irreducible $g\in\mathbb F_q[X]$ for which $g(X+s)=g(X)$ for all $s\in S$. This includes characteristic two and does not require $g$ to be monic.

## Depends on

- [The Galois field with pⁿ elements](../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Submodule](../../../Algebra/modules/submodule.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Irreducible elements in a monoid](../../../Algebra/divisibility-and-gcd/irreducible-elements.md)
- [Polynomial shift](../../../Analysis/special-functions/bernoulli-polylog-clausen/inverting-shift-and-difference-operators/chapter5-polynomial-shift.md)
- [Composition forced by two independent translations](two-independent-translations.md)

## Proof depends on

- [Rescaling the translation subspace preserves the irreducible count](rescaling-the-translation-space.md), for rescaling the translation space after normalizing the leading coefficient.
- [Substitution of one univariate polynomial into another](../../../Algebra/polynomials/univariate-polynomial-arithmetic/functional-decomposition-of-polynomials/composition.md)
- [Natural degree is multiplicative under polynomial composition](../../../Algebra/polynomials/univariate-polynomial-arithmetic/functional-decomposition-of-polynomials/degree.md)
- [Trace of an element of a commutative algebra](../../algebras-and-differentials/norm-and-trace-of-algebras/algebra-trace.md)
- [Trace as a sum over the embeddings of a separable extension](../../algebras-and-differentials/norm-and-trace-of-algebras/trace-sum-of-embeddings.md)
- [The $q$-th power map is an automorphism fixing exactly $\mathbb{F}_q$](../../../FieldTheory/finite-fields/structure-of-finite-fields/frobenius-is-an-automorphism.md)
- The necessary conditions for irreducibility after composition in Lemma 6.3.7, with exponent parameter one.

## Expansion

Normalize a nonzero direction to $1$. For a second direction $a\notin\mathbb F_p$, apply the composition criterion to the polynomial in the two-direction formula. Separate odd characteristic from characteristic two. In the latter case classify the solutions of (6.4) and check the absolute trace obstruction for each one.

## Sources

- Lucas da Silva Reis, [*Contemporary Topics in Finite Fields: Existence, Characterization, Construction and Enumeration Problems*](https://www.mat.ufmg.br/posgrad/wp-content/uploads/TesesDissertacoes/Tese114.pdf), PhD dissertation, Federal University of Minas Gerais, July 2018, §6.3.1, Theorem 6.3.5 and Lemma 6.3.7, p. 72, and §6.3.1.1, proof of Theorem 6.3.5, pp. 72–73.
