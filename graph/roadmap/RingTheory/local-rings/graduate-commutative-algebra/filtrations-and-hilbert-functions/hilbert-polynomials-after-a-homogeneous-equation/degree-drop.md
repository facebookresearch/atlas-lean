# Hilbert degree drops when a graded module vanishes after inverting a nonzerodivisor

Let $R=\bigoplus_{n\ge0}R_n$ be a commutative ring with identity. Assume $R_0$ is Artinian and $R$ is generated as an $R_0$-algebra by finitely many degree-one elements. Let $M\ne0$ be a finitely generated $R$-module with a compatible $\mathbb Z$-grading. For $E=R$ or $M$, write $h_E(T)\in\mathbb Q[T]$ for the polynomial whose value at every sufficiently large integer $n$ is the length of $E_n$ over $R_0$.

Suppose a homogeneous element $f\in R$ acts injectively on $R$ by multiplication and $M_f=0$, where the subscript means localization at the powers of $f$. Then

$$\deg h_M<\deg h_R.$$

Regularity is required on the ring, not on $M$. The localization hypothesis does not require multiplication by $f$ itself to annihilate $M$. The inequality includes the case in which $M_n=0$ for all large $n$: its Hilbert polynomial is then zero, with degree taken below every nonnegative degree.

## Depends on

- [Artinian ring](../../../../noetherian-and-artinian-rings/artinian-rings-and-modules/artinian-ring.md)
- [Finitely generated algebra](../../../../algebras-and-differentials/finitely-generated-algebra.md), here with generators of degree one.
- [Finitely generated module](../../../../modules/finitely-generated-module.md)
- [Graded Module Cat](../../../../../Algebra/graded-structures/integer-graded-modules-and-degree-zero-homogeneo/graded-module-cat.md), for the compatible integer grading.
- [Regular sequence on a module](../../../regular-sequence.md), for the injectivity condition on the regular module $R$; no regular sequence on $M$ is assumed.
- [Localization of a module at a multiplicatively closed subset](../../../../../Algebra/modules/module-localization.md), with the multiplicative set of powers of $f$.
- [Length of a module](../module-length.md)
- [Hilbert polynomial of a finitely generated graded module](../hilbert-polynomial-graded-module.md), for eventual agreement with graded lengths. That page assumes a local degree-zero ring; the degree comparison here does not.

## Proof depends on

- [Localization of a module at a multiplicatively closed subset](../../../../../Algebra/modules/module-localization.md), for the zero test on fractions with denominator one.
- [Finitely generated module](../../../../modules/finitely-generated-module.md), to pass from powers killing individual generators to one power killing $M$.
- [Shift](../../../../../Algebra/graded-structures/integer-graded-modules-and-degree-zero-homogeneo/shift.md), to describe multiplication by a homogeneous power as a degree-zero map on a shifted copy of $R$.
- [Exact pair of maps and exact sequences of groups](../../../../../Algebra/modules/exact-sequence-groups.md), for the multiplication sequence with cokernel $R/(f^a)$.
- [Length of a module](../module-length.md), for addition of graded-piece lengths in an exact sequence and the bound from a surjection.

## Expansion

Use the localization criterion in (12.7) to obtain an integer $a\ge1$ with $f^aM=0$. The solution to (20.10) computes the Hilbert polynomial of $R/(f^a)$ by subtracting a translate of $h_R$, using the injectivity of multiplication by $f^a$. Supply the finite-difference degree comparison and the surjection from finitely many shifts of $R/(f^a)$ to $M$ given by homogeneous generators. For the eventual length polynomials over an Artinian $R_0$ not assumed local, use (20.7)–(20.8).

## Related results

- [Finite generation of the homogeneous pieces](https://github.com/facebookresearch/atlas-lean/blob/853c1e9c340402751b42c91c7bb7b15c441e72a1/graph/roadmap/RingTheory/local-rings/graduate-commutative-algebra/filtrations-and-hilbert-functions/finite-graded-pieces.md)
- [Hilbert–Serre rationality for a graded module](https://github.com/facebookresearch/atlas-lean/blob/853c1e9c340402751b42c91c7bb7b15c441e72a1/graph/roadmap/RingTheory/local-rings/graduate-commutative-algebra/filtrations-and-hilbert-functions/hilbert-serre-rationality.md)
- [Eventual polynomial for coefficients with denominator a power of one minus the variable](https://github.com/facebookresearch/atlas-lean/blob/853c1e9c340402751b42c91c7bb7b15c441e72a1/graph/roadmap/RingTheory/local-rings/graduate-commutative-algebra/filtrations-and-hilbert-functions/eventual-coefficients-of-a-hilbert-series.md)

## Sources

- This degree comparison is posed as an exercise in Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, Exercise (20.10), p. 118, under the hypotheses of (20.8); solution pp. 227–228. The hypothesis there is vanishing after localization at $f$.
