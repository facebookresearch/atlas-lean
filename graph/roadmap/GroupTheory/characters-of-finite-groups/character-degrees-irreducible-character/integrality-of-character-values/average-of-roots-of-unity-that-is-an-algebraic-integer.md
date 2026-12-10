# An average of roots of unity that is an algebraic integer

Let $n \ge 1$ and let $\varepsilon_1, \dots, \varepsilon_n$ be roots of unity in $\mathbb{C}$, that is, complex numbers each of which satisfies $\varepsilon_i^{N} = 1$ for some positive integer $N$. If
$\tfrac{1}{n}(\varepsilon_1 + \dots + \varepsilon_n)$ is an algebraic integer, then either $\varepsilon_1 = \varepsilon_2 = \dots = \varepsilon_n$ or $\varepsilon_1 + \dots + \varepsilon_n = 0$.

## Depends on

- [The elements integral over a commutative ring form a subalgebra](../../../../RingTheory/integral-extensions/algebraic-integers-ring.md), for algebraic integers, the complex numbers integral over $\mathbb{Z}$

## Proof depends on

- [Strict triangle inequality for unit complex numbers](../../burnside-s-p-a-q-b-theorem/abs-sum-roots-of-unity-lt.md), so that the average has absolute value less than $1$ when the $\varepsilon_i$ are not all equal
- [Algebraic conjugates of an algebraic number](algebraic-conjugates.md), for the conjugates of the average
- [Algebraic conjugates of a sum of algebraic numbers](algebraic-conjugates-of-a-sum.md), so that each conjugate of the average is again an average of $n$ roots of unity and has absolute value at most $1$
- [Integrality via the coefficients of the minimal polynomial](../../../../FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/is-integral-iff-coeff-mem-range.md), so that the minimal polynomial of the average has integer coefficients and the product of its conjugates is an integer
- [Rational algebraic integers are integers](rational-algebraic-integers-are-integers.md), for the integrality of that product

## Sources

- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to representation theory*, arXiv:0901.0827v5, <https://arxiv.org/abs/0901.0827v5>: Lemma 4.22 and its proof, p. 53. Published as Student Mathematical Library 59, American Mathematical Society, 2011; numbering and pages here are those of the arXiv version.
