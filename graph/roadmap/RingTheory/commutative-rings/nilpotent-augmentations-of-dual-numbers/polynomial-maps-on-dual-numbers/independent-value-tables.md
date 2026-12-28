# Three independent tables for polynomial maps on dual numbers

Let $K$ be a finite field and $D=K[T]/(T^2)$, with $\varepsilon$ the class of $T$. For $A=K$ or $A=D$ and $g\in A[X]$, write $[g]_A$ for the function $a\mapsto g(a)$ on $A$. Let $\mathcal F(D)$ be the set of functions $[g]_D$ with $g\in D[X]$.

Write a polynomial over $D$ as $f_0+\varepsilon f_1$ with $f_0,f_1\in K[X]$, and let $f_0'$ denote the formal derivative of $f_0$. The assignment

$$
[f_0+\varepsilon f_1]_D\longmapsto
\bigl([f_0]_K,[f_0']_K,[f_1]_K\bigr)
$$

is a well-defined bijection from $\mathcal F(D)$ onto the set of **all** ordered triples of functions $K\to K$.

## Depends on

- [Interpolating values and first derivatives over a finite field](value-and-derivative-interpolation.md), for the value and derivative tables.
- [Quotient ring of a commutative ring by an ideal](../../ideals-and-ideal-operations/quotient-ring.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)

## Proof depends on

- [Three value tables determine a polynomial function on dual numbers](equality-of-functions.md), for well-definedness and injectivity.
- [Interpolating values and first derivatives over a finite field](value-and-derivative-interpolation.md), for surjectivity.

## Sources

- Hasan Al-Ezeh, Amr Ali Al-Maktry and Sophie Frisch, [*Polynomial functions on rings of dual numbers over residue class rings of the integers*](https://arxiv.org/abs/1910.00238v4), *Mathematica Slovaca* 71 (2021), no. 5, 1063–1088. In arXiv:1910.00238v4: §2, Definitions 2.1, 2.2 and 2.4 and Lemma 2.7(1), p. 3; §3, Corollary 3.7, p. 5, and Remark 3.9, p. 6, for the bijection with realizable triples; §4, the paragraph preceding Lemma 4.9 and Lemma 4.9, p. 10, for unrestricted tables over a finite field.
