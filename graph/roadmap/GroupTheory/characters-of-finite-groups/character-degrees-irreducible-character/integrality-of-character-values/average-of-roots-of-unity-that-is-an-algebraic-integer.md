# An average of roots of unity that is an algebraic integer

Let $n \ge 1$ and let $\varepsilon_1, \dots, \varepsilon_n$ be roots of unity in $\mathbb{C}$, that is, complex numbers each of which satisfies $\varepsilon_i^{N} = 1$ for some positive integer $N$. If
$\tfrac{1}{n}(\varepsilon_1 + \dots + \varepsilon_n)$ is an algebraic integer, then either $\varepsilon_1 = \varepsilon_2 = \dots = \varepsilon_n$ or $\varepsilon_1 + \dots + \varepsilon_n = 0$.

## Depends on

- [The elements integral over a commutative ring form a subalgebra](../../../../RingTheory/integral-extensions/algebraic-integers-ring.md), for algebraic integers, the complex numbers integral over $\mathbb{Z}$

## Proof depends on

- [Strict triangle inequality for unit complex numbers](../../burnside-s-p-a-q-b-theorem/abs-sum-roots-of-unity-lt.md), so that the average has absolute value less than $1$ when the $\varepsilon_i$ are not all equal
- [Conjugates](../../../../NumberTheory/heights-mahler-measure/schur-siegel-smyth-trace-problem/conjugates.md), for the roots of the minimal polynomial over $\mathbb{Q}$.
- Etingof et al., Lemma 4.14 (p. 51), for conjugates of a sum. Since rational scaling commutes with conjugation and conjugates of roots of unity are roots of unity, every conjugate of the average has absolute value at most $1$.
- [Integrality via the coefficients of the minimal polynomial](../../../../FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/is-integral-iff-coeff-mem-range.md), for the integer coefficients; by Viète's formula the product of the conjugates is the constant coefficient up to sign.

## Sources

- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to representation theory*, arXiv:0901.0827v5, <https://arxiv.org/abs/0901.0827v5>: Lemma 4.22 and its proof, p. 53. Published as Student Mathematical Library 59, American Mathematical Society, 2011; numbering and pages here are those of the arXiv version.
