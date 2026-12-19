# Hilbert’s tenth problem over a finite-field polynomial ring with the indeterminate named

Let $q=p^e$ for a prime $p$ and an integer $e\geq 1$. In the ordinary polynomial ring $A=\mathbb F_q[T]$, use the language with equality, addition, multiplication and constants $0,1,T$. There is no algorithm that, given a finite system of equations between terms in this language, decides whether it has a simultaneous solution in $A$. Coefficients from $\mathbb F_q\setminus\mathbb F_p$ need not be named.

## Depends on

- [The Galois field with pⁿ elements](../../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Finite systems of equations in a ring with named constants](systems-of-ring-equations.md)

## Proof depends on

Denef’s positive-characteristic polynomial-ring theorem, cited as [4] in the proof of Theorem 6.1.7.

## Expansion

The proof prerequisite is Denef’s positive-characteristic theorem: for every commutative integral domain $R$ of characteristic $p>0$, no algorithm decides whether a finite system of equations in the language $\{0,1,T,+,\cdot\}$ has a solution in $R[T]$. The constant $T$ denotes the indeterminate; the statement above is the case $R=\mathbb F_q$. This prerequisite concerns systems of equations, not the [full existential theory of polynomial rings](../../../../NumberTheory/function-fields/undecidability-in-function-fields/polynomial-rings-are-existentially-undecidable.md).

## Sources

- A. Eggink, [“Hilbert’s tenth problem for some noncommutative rings”](https://doi.org/10.1016/j.apal.2026.103745), *Annals of Pure and Applied Logic* 177 (2026), article 103745. Version read and numbered here: [arXiv:2410.03485v1](https://arxiv.org/abs/2410.03485v1), §§1.1 and 4 and proof of Theorem 6.1.7, citing Denef [4] in the language with $T$ named.
