# Counting irreducibles fixed by the unit shift in degrees above two

Let $q=p^k$ with $p$ prime and $k\ge1$. For an integer $n>2$, let $N(n)$ count the monic irreducible polynomials $g\in\mathbb F_q[X]$ of degree $n$ such that $g(X+1)=g(X)$. If $p\nmid n$, then $N(n)=0$. If $n=pm$ with $m\ge1$, then

$$
N(pm)=\frac{p-1}{pm}\sum_{\substack{d\mid m\\\gcd(d,p)=1}}\mu(d)q^{m/d},
$$

where $\mu$ is the arithmetic Möbius function and $d$ ranges over positive divisors of $m$ prime to $p$.

## Depends on

- [The Galois field with pⁿ elements](../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Irreducible elements in a monoid](../../../Algebra/divisibility-and-gcd/irreducible-elements.md)
- [Polynomial shift](../../../Analysis/special-functions/bernoulli-polylog-clausen/inverting-shift-and-difference-operators/chapter5-polynomial-shift.md)
- [Möbius function](../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md)
- [Irreducibles fixed by the unit shift as Artin–Schreier compositions](unit-shift-irreducibles.md)

## Proof depends on

- [The polynomial ring fixed by a translation subspace](the-fixed-polynomial-ring.md)
- [Möbius inversion formula for divisor sums](../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-inversion.md)
- [Trace of an element of a commutative algebra](../../algebras-and-differentials/norms-traces-and-discriminants/norm-and-trace-of-algebras/algebra-trace.md)
- [The Artin–Schreier map](../../../FieldTheory/galois-theory/hilbert-90-and-galois-descent/additive-hilbert-s-theorem-90/artin-schreier-map.md)

## Expansion

- Missing proof input: state the Artin–Schreier substitution test for a monic irreducible $f\in\mathbb F_q[X]$ of degree $m$. Determine when $f(X^p-X)$ is irreducible using the trace of a root from $\mathbb F_{q^m}$ to $\mathbb F_p$. The composition form alone does not provide this test.
- Missing proof input: for each $b\in\mathbb F_q$ with $b\ne 0$, count monic irreducibles of degree $m$ whose roots have trace $b$ from $\mathbb F_{q^m}$ to $\mathbb F_q$. Distinguish this root trace from the coefficient of $X^{m-1}$, which uses the opposite sign.
- Separate the degree obstruction from the enumeration in degrees $pm>2$. Combine the two inputs by grouping $b$ according to its trace to $\mathbb F_p$, and account for the restriction on divisors in the inversion.

## Sources

- Lucas da Silva Reis, [*Contemporary Topics in Finite Fields: Existence, Characterization, Construction and Enumeration Problems*](https://www.mat.ufmg.br/posgrad/wp-content/uploads/TesesDissertacoes/Tese114.pdf), PhD dissertation, Federal University of Minas Gerais, July 2018, Definitions 6.0.1 and 6.0.4 and Theorem 6.0.5, equation (6.1), case 1 with equal eigenvalues, pp. 61–62; Definition 6.2.6 and Theorem 6.2.7(ii), pp. 67–68; Corollary 6.4.3, p. 82; §6.5, Lemma 6.5.1 and Remark 6.5.2, p. 89, for the type 2 representative acting by $X\mapsto X+1$.
