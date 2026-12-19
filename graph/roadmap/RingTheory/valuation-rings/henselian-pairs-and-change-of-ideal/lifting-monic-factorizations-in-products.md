# Coprime monic factorizations lift in products of Henselian pairs

**Lemma (The Stacks Project, proof of Lemma 15.11.11, converse).** Let $S$ be a set, and suppose $(A_s,I_s)$ is a Henselian pair for every $s\in S$. Put $A=\prod_{s\in S}A_s$ and $I=\prod_{s\in S}I_s$. Let $f\in A[T]$ be monic. Suppose its reduction in $(A/I)[T]$ is $g_0h_0$, where $g_0,h_0\in(A/I)[T]$ are monic and generate the unit ideal. Then $f=gh$ for monic $g,h\in A[T]$ whose reductions are $g_0$ and $h_0$, respectively.

In the componentwise argument, the degrees of the prescribed monic factors bound the degrees of the lifts uniformly. Thus the lifted coefficients assemble into two polynomials over $A$, even when $S$ is infinite.

## Depends on

- [A ring Henselian at an ideal](henselian-at-an-ideal.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Sources

- The Stacks Project, *More on Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 15.11.11, Tag 0ATD](https://stacks.math.columbia.edu/tag/0ATD), proof, converse paragraph, monic factorization step.
