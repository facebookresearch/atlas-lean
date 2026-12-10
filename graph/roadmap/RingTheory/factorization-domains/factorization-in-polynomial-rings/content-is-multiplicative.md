# The content of a product is the product of the contents

Let $A$ be a unique factorization domain with field of fractions $F$, and let $f, g \in F[X]$. Then the [content](content-of-a-polynomial.md) of $fg$ is the product of the contents of $f$ and $g$,

$$
c(fg) = c(f)\, c(g),
$$

up to multiplication by a unit of $A$. Consequently, if a [primitive polynomial](primitive-polynomial.md) of $A[X]$ is a product $gh$ with $g, h \in A[X]$, then $g$ and $h$ are primitive.

## Depends on

- [Content of a polynomial over the field of fractions of a unique factorization domain](content-of-a-polynomial.md)
- [Primitive polynomial over a unique factorization domain](primitive-polynomial.md)

## Proof depends on

- [Every polynomial over the field of fractions is a constant times a primitive polynomial](content-decomposition.md)
- [Gauss's lemma: a product of primitive polynomials is primitive](product-of-primitive-polynomials.md)

## Remarks

- For polynomials with coefficients in the ring itself, Mathlib proves that the content of $pq$ is the product of the contents of $p$ and $q$, with content the gcd of the coefficients, over a commutative ring with a strong normalized gcd structure ([Polynomial.content_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Content.lean#L366 "Polynomial.content_mul")).

## Sources

- J. S. Milne, *A Primer of Commutative Algebra*, version 4.03, 23 March 2020, https://www.jmilne.org/math/xnotes/CA.pdf, Section 4 (Unique factorization), Proposition 4.7, p. 17.
- J. S. Milne, *Fields and Galois Theory*, version 5.10, September 2022, https://www.jmilne.org/math/CourseNotes/FT.pdf, Chapter 9, subsection "Gauss's lemma", item 9.21, p. 118, which states $c(fg) = c(f) c(g)$ for $f, g \in R[T]$ over a unique factorization domain $R$.
