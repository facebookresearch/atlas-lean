# Presburger arithmetic with a rounded Hardy field function of polynomial growth is undecidable

Adding to the integers with order and addition the nearest-integer rounding of a Hardy field function that grows polynomially but is not asymptotically linear or slower than every positive power gives an undecidable theory.

**Theorem (Brown and Konieczny).** Call two continuous real functions equivalent if they agree on some interval $[x_0, \infty)$; the equivalence classes (germs) form a ring, a *Hardy field* is a subfield of this ring closed under differentiation, and a *Hardy field function* is a function whose germ lies in some Hardy field, extended by $0$ outside its domain $[x_0, \infty)$. For a real function $f$ let $\lfloor f\rceil(n) = \lceil f(n) - 1/2\rceil$, the nearest integer to $f(n)$, rounding half down, as the source defines the function of its theorems (Sections 1.2 and 1.5 of arXiv:2508.19206v1; Sections 1.1 and 1.4 of the STACS version). Let $f$ be a Hardy field function. Then the first-order theory $\mathrm{Th}(\mathbb Z; <, +, \lfloor f\rceil)$ is undecidable in each of the following cases:

1. $\lim_{x \to \infty} f(x)/x = \infty$ and $\lim_{x \to \infty} f(x)/x^d = 0$ for some integer $d \ge 2$ (Theorem A of the source);
2. $\lim_{x \to \infty} f(x)/x^{\varepsilon} = \infty$ for some $\varepsilon > 0$ and $\lim_{x \to \infty} f(x)/x = 0$ (Theorem B).

Hardy field functions include all logarithmico-exponential functions. Presburger arithmetic itself is decidable ([quantifier elimination for Presburger arithmetic](../../../first-order-logic/quantifier-elimination-for-presburger-arithmetic/quantifier-elimination-for-presburger-arithmetic.md)), and $\mathrm{Th}(\mathbb Z; <, +)$ is equivalent to it. For integer-valued polynomials of degree at least $2$ undecidability was classical, since they define multiplication. The source suggests, without proof, that functions of exponential growth and their inverses give decidable extensions, by ideas similar to Semënov's.

## Depends on

- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Subfield](../../../../Algebra/rings-and-fields/subfield.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [The first-order theory of the ring of integers is undecidable](../../../proof-theory/g-del-s-incompleteness-theorems/first-order-theory-of-the-integers-is-undecidable.md)
- [Mixed differences of a polynomial recover a scaled product](mixed-differences-of-a-polynomial.md)
- [Iterated forward differences of a bounded sequence](iterated-difference-error-bound.md)

## Expansion

For growth at least quadratic (Section 3), the mixed-difference identity gives a product test on a polynomial interval, and the iterated-difference bound controls the error when that test is applied to rounded values. It remains to establish Taylor approximation on arbitrarily long intervals and turn these tests into first-order definitions of multiplication. Between consecutive integer powers, this requires modulo-one density of the Taylor coefficients, exact agreement of the rounded function with integer-valued polynomials on long intervals, and first-order detection of those intervals. At exactly polynomial growth (Section 3.5), the leading Taylor coefficient converges, so the density argument does not apply; the proof instead uses a fixed limiting leading coefficient and rescales the product test to separate a nonzero integer discrepancy from the rounding error.

For growth strictly between linear and quadratic (Section 4), the remaining steps are to obtain rounded arithmetic progressions of each prescribed length for all sufficiently large integer slopes, define restricted multiplication from those progressions, and use differences of sufficiently large slopes and sign changes to extend it to all of $\mathbb Z\times\mathbb Z$. The progression argument uses local control of the values modulo one; the general Hardy-sequence density theorem is used in the between-powers argument of Section 3.

For sublinear growth (Section 5), the remaining reduction must recover the rounding of a suitable shifted inverse from a definable integer threshold, with the inequality at half-integers consistent with half-down rounding. It must also justify Hardy field membership and show that the inverse grows faster than linearly while remaining polynomially bounded. This reduces the sublinear case to the superlinear case. In each branch the resulting definition of multiplication must give an interpretation of the integer ring.

## Sources

- H. Brown and J. Konieczny, "Decidability of Extensions of Presburger Arithmetic by Hardy Field Functions", in *43rd International Symposium on Theoretical Aspects of Computer Science (STACS 2026)*, Leibniz International Proceedings in Informatics, Schloss Dagstuhl, 2026, paper 21, <https://doi.org/10.4230/LIPIcs.STACS.2026.21>, where Theorems A and B are Theorems 1.1 and 1.2 (open copy checked); numbers from arXiv:2508.19206v1, <https://arxiv.org/abs/2508.19206v1>: Section 1 (background, Theorems A and B, proof outline, future directions) and Section 2 (Hardy fields).
