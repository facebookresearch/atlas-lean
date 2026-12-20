# Hilbert–Serre rationality for a graded module

Suppose the commutative Noetherian ring $S=\bigoplus_{n\geq0}S_n$ has homogeneous algebra generators $x_1,\ldots,x_s$ over $S_0$, of positive degrees $e_1,\ldots,e_s$. Let $M=\bigoplus_{n\geq0}M_n$ be a finitely generated graded $S$-module. For every integer-valued additive function $\lambda$ on finitely generated $S_0$-modules, the Poincaré series of $M$ satisfies

$$
\left(\prod_{i=1}^s (1-t^{e_i})\right)P_{\lambda,M}(t)=q(t)
$$

for some polynomial $q(t)\in\mathbb Z[t]$. The equality is in $\mathbb Z[[t]]$.

## Depends on

- [Internal grading of a semiring](internal-ring-grading.md)
- [Graded Module Cat](../../../../Algebra/graded-structures/integer-graded-modules-and-degree-zero-homogeneo/graded-module-cat.md)
- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [Finitely generated algebra](../../../algebras-and-differentials/generators-and-presentations-of-algebras/finitely-generated-algebra.md)
- [Poincaré series for an additive function on graded pieces](poincare-series-of-a-graded-module.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [Finite generation of the homogeneous pieces](finite-graded-pieces.md)
- [Finitely generated modules over a Noetherian ring are Noetherian](../../../noetherian-and-artinian-rings/finitely-generated-module-noetherian.md)
- [Exact pair of maps and exact sequences of groups](../../../../Algebra/modules/exact-sequence-groups.md)
- [Graded Algebra](../../../commutative-rings/homogeneous-ideals-and-their-radicals/graded-algebra.md)
- [Quotient module](../../../../Algebra/modules/quotient-module.md)

## Sources

- Z. Rosen, [*Commutative Algebra: Graded Rings & Modules*](https://www.zvihrosen.com/commAlg/lecture21-gradedModules.pdf), PDF of 26 July 2023, slide 15 (rationality), with the grading convention on slide 5.
- NISER, [*Commutative Algebra: Hilbert Polynomial*](https://www.niser.ac.in/~chitrabhanu/CA/HilbertPolynomial.pdf), 16 June 2020, §2, Theorem 7 and proof, pp. 4–5, under the finite-generation assumption on the module used in §2.
