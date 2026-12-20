# Counting irreducible polynomials fixed by translations

Let $q=p^k$ with $p$ prime and $k\ge1$. Fix a nonzero $\mathbb F_p$-subspace $S\subseteq\mathbb F_q$, and put $r=\dim_{\mathbb F_p}S$. For $n\ge1$, write $C_S(n)$ for the monic irreducible $g\in\mathbb F_q[X]$ of degree $n$ for which $g(X+s)=g(X)$ for every $s\in S$.

- If $r>1$, then $C_S(n)$ is empty for every $n$.
- If $r=1$ and $p\nmid n$, then $C_S(n)$ is empty.
- If $r=1$ and $n=pm$ with $m\ge1$, then

$$|C_S(n)|=\frac{p-1}{pm}\sum_{\substack{d\mid m\\\gcd(d,p)=1}}q^{m/d}\mu(d),$$

where $\mu$ is the arithmetic Möbius function. The sum uses divisors of $m$, not of $n$, and omits divisors divisible by $p$.

## Depends on

- [The Galois field with pⁿ elements](../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Submodule](../../../Algebra/modules/submodule.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Polynomial shift](../../../Analysis/special-functions/bernoulli-polylog-clausen/inverting-shift-and-difference-operators/chapter5-polynomial-shift.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Möbius function](../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md)
- [Irreducible elements in a monoid](../../../Algebra/divisibility-and-gcd/irreducible-elements.md)

## Proof depends on

- [The polynomial ring fixed by a translation subspace](the-fixed-polynomial-ring.md)
- [Rescaling the translation subspace preserves the irreducible count](rescaling-the-translation-space.md)
- [The roots of $X^p-X$ are the prime subfield](../../../FieldTheory/galois-theory/hilbert-90-and-galois-descent/additive-hilbert-s-theorem-90/roots-of-x-p-minus-x.md), to identify the root product for the normalized one-dimensional space with $X^p-X$.
- [The Artin–Schreier map](../../../FieldTheory/galois-theory/hilbert-90-and-galois-descent/additive-hilbert-s-theorem-90/artin-schreier-map.md), for the composition in the trace test.

## Expansion

Formalize Reis, §2, Theorem 2(a)–(c) (p. 3), using the composition criteria and the count of irreducibles with prescribed nonzero trace recalled in Lemmas 2–4 (§2.1, p. 4), as applied in §2.2, pp. 4–5.

## Related results

- [An Artin–Schreier polynomial splits or is irreducible](../../../FieldTheory/galois-theory/hilbert-90-and-galois-descent/additive-hilbert-s-theorem-90/irreducibility-or-complete-splitting.md)
- [The Galois group of an Artin–Schreier polynomial acts by translations](../../../FieldTheory/galois-theory/hilbert-90-and-galois-descent/additive-hilbert-s-theorem-90/galois-action-by-translations.md)
- [The monic polynomial attached to a finite-field subspace](https://github.com/facebookresearch/atlas-lean/blob/79383ce606882d0fa339590c7b66a76c84b6e166/graph/roadmap/Algebra/zeros-of-polynomials/subspace-polynomials-over-finite-fields/root-product.md)

## Sources

- Lucas Reis, [*The action of GL₂(𝔽q) on irreducible polynomials over 𝔽q*](https://arxiv.org/pdf/1608.03915v2), arXiv:1608.03915v2 (4 September 2016), §2, Theorem 2(a)–(c), p. 3; §2.2, pp. 4–5, for the proof using the results recalled in §2.1. In the [journal version](https://doi.org/10.1016/j.jpaa.2017.06.008), *The action of GL₂(𝔽q) on irreducible polynomials over 𝔽q, revisited*, Journal of Pure and Applied Algebra 222 (2018), Theorem 2.7(a)–(c), pp. 1089–1090, uses the convention $n\ge2$ from p. 1088. The degree-one case also follows from Theorem 2.5, p. 1089: the degree of a nonconstant invariant is divisible by $|S|\ge p$.
