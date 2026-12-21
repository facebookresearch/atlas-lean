# Three value tables determine a polynomial function on dual numbers

Let $R$ be a commutative ring with identity, and put $D=R[T]/(T^2)$. Write $\varepsilon$ for the class of $T$. Each polynomial $f\in D[X]$ is uniquely $f_0+\varepsilon f_1$ with $f_0,f_1\in R[X]$. For $h\in R[X]$, write $[h]_R$ for the function $a\mapsto h(a)$ on $R$, and $h'$ for the formal derivative in $X$.

The function induced by $f$ on $D$ is zero if and only if $[f_0]_R$, $[f_0']_R$ and $[f_1]_R$ are all zero functions. More generally, $f$ and $g=g_0+\varepsilon g_1$ induce the same function on $D$ if and only if

$$[f_0]_R=[g_0]_R,\qquad [f_0']_R=[g_0']_R,\qquad [f_1]_R=[g_1]_R.$$

These tests compare values at every element of $R$, not coefficients of the formal polynomials.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Quotient ring of a commutative ring by an ideal](../../ideals-and-ideal-operations/quotient-ring.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Basis Along](../basis-along.md), for the ordinary and infinitesimal coordinates.

## Proof depends on

- Lemma 2.7(1) (v4, pp. 3–4) evaluates $f$ at $a+b\varepsilon$ as $f_0(a)+(bf_0^{\prime}(a)+f_1(a))\varepsilon$. The proof uses $\varepsilon^2=0$.
- In the proof of Theorem 3.5 (v4, p. 5), first take $b=0$ and then $b=1$ to recover the two infinitesimal contributions separately. Corollary 3.7 applies the zero-function test to the difference of two polynomials.

## Expansion

Formalize the null-polynomial and equality tests of Al-Ezeh–Al-Maktry–Frisch, Theorem 3.5 and Corollary 3.7 (v4, p. 5).

## Related results

- [Exact first-order evaluation at a square-zero increment](https://github.com/facebookresearch/atlas-lean/blob/86a493501a39fe130054f2ceb467f8e79288ed8c/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/evaluating-polynomials-at-nilpotent-increments/square-zero-increment.md)
- [A dual number has zero scalar coefficient exactly when the infinitesimal divides it](https://github.com/facebookresearch/atlas-lean/blob/1c23c151221c626587a0d8ae3e69de270de5f3df/graph/roadmap/RingTheory/commutative-rings/nilpotent-augmentations-of-dual-numbers/the-augmentation-ideal-of-the-dual-numbers/zero-scalar-coefficient.md)
- [Polynomial functions over finite fields](https://github.com/facebookresearch/atlas-lean/blob/6d0e3ebb925930101b05a8e2d927c6bbf73aa67d/graph/roadmap/FieldTheory/finite-fields/permutation-polynomials/polynomial-functions-over-finite-fields/README.md)

## Sources

- Hasan Al-Ezeh, Amr Ali Al-Maktry and Sophie Frisch, [*Polynomial functions on rings of dual numbers over residue class rings of the integers*](https://doi.org/10.1515/ms-2021-0039), *Mathematica Slovaca* 71 (2021), no. 5, 1063–1088. Read as [arXiv:1910.00238v4](https://arxiv.org/abs/1910.00238v4); locators refer to that version: §2, Definition 2.4 and Lemma 2.7, pp. 3–4; §3, Theorem 3.5 and Corollary 3.7, p. 5.
