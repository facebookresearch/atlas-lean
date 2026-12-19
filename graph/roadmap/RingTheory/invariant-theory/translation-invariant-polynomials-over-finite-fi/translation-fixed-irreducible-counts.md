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
- [No irreducible polynomial is fixed by a translation space of dimension at least two](no-irreducible-in-two-directions.md)
- [Counting irreducibles fixed by the unit shift in degrees above two](count-for-the-unit-shift.md)

## Proof depends on

- [The polynomial ring fixed by a translation subspace](the-fixed-polynomial-ring.md)
- [Rescaling the translation subspace preserves the irreducible count](rescaling-the-translation-space.md)
- [The roots of $X^p-X$ are the prime subfield](../../../FieldTheory/galois-theory/hilbert-90-and-galois-descent/additive-hilbert-s-theorem-90/roots-of-x-p-minus-x.md)
- [The Artin–Schreier map](../../../FieldTheory/galois-theory/hilbert-90-and-galois-descent/additive-hilbert-s-theorem-90/artin-schreier-map.md)
- [An Artin–Schreier polynomial splits or is irreducible](../../../FieldTheory/galois-theory/hilbert-90-and-galois-descent/additive-hilbert-s-theorem-90/irreducibility-or-complete-splitting.md)
- [Trace of an element of a commutative algebra](../../algebras-and-differentials/norms-traces-and-discriminants/norm-and-trace-of-algebras/algebra-trace.md)

## Expansion

Rescale a line to the prime subfield and identify invariance under all its translations with invariance under the unit shift. Use the degree divisibility of nonconstant fixed polynomials also in degrees one and two. The count for the unit shift above degree two leaves $p=2$, $n=2$ to check separately. For that case, compare the irreducible quadratics of the form $X^2-X+b$ with the absolute trace fibres. Keep the cases of Theorem 2(a)–(c) separate, with the composition and enumeration inputs of §§2.1–2.2.

## Related results

- [The Galois group of an Artin–Schreier polynomial acts by translations](../../../FieldTheory/galois-theory/hilbert-90-and-galois-descent/additive-hilbert-s-theorem-90/galois-action-by-translations.md)
- [The monic polynomial attached to a finite-field subspace](../../../Algebra/zeros-of-polynomials/subspace-polynomials-over-finite-fields/root-product.md), for its stated range of subspace dimensions.

## Sources

- Lucas da Silva Reis, [*Contemporary Topics in Finite Fields: Existence, Characterization, Construction and Enumeration Problems*](https://www.mat.ufmg.br/posgrad/wp-content/uploads/TesesDissertacoes/Tese114.pdf), PhD dissertation, Federal University of Minas Gerais, July 2018, §6.3.1, Theorem 6.3.5, pp. 72–73, for dimension at least two; §6.4, Corollary 6.4.3, p. 82, for the unit shift; §6.5, Lemma 6.5.1, p. 89, for the type 2 count in degrees above two.
- Lucas Reis, [*The action of GL₂(𝔽q) on irreducible polynomials over 𝔽q*](https://arxiv.org/pdf/1608.03915v2), arXiv:1608.03915v2 (4 September 2016), §2, Theorem 2(a)–(c), p. 3, §2.1, Lemmas 2–4, p. 4, and §2.2, pp. 4–5, for the original statement and its proof outline.
- Lucas Reis, [*The action of GL₂(𝔽q) on irreducible polynomials over 𝔽q, revisited*](https://doi.org/10.1016/j.jpaa.2017.06.008), *Journal of Pure and Applied Algebra* **222** (2018), no. 5, 1087–1094, degree convention on p. 1088, Theorem 2.5, p. 1089, and Theorem 2.7(a)–(c), pp. 1089–1090 (not read; unverified).
