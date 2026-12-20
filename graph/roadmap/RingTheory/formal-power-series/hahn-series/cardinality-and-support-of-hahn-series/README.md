# Cardinality and support of Hahn series

Let $\Gamma$ be a partially ordered set and $R$ a set with a designated zero. A Hahn series $f$ assigns a coefficient $f_\gamma\in R$ to each $\gamma\in\Gamma$; the exponents with nonzero coefficient form a partially well-ordered set (every infinite sequence in it has two terms in order at increasing indices). The **support cardinality** of $f$ is

$$s(f)=\bigl|\{\gamma\in\Gamma:f_\gamma\ne0\}\bigr|.$$

It counts exponents, not distinct coefficient values. The cardinal of the empty support is zero. No arithmetic on $R$ is required.

## Idea

The support of a sum lies in the union of the two supports, and a product uses only pairwise sums of exponents. Thus a strict bound by an infinite cardinal is preserved by the ring operations. In a Hahn field inversion can introduce countably many exponents even for a series with finite support, so an uncountable cutoff is sufficient for the same construction to give a subfield.

## Statements

- [Counting the nonzero coefficients of one Hahn series](support-cardinality.md)
- [Support cardinality of a sum](bound-for-a-sum.md)
- [Support cardinality of a product](bound-for-a-product.md)
- [Support cardinality of a natural power](bound-for-a-power.md)
- [Support cardinality of a formally summable family](bound-for-a-formal-sum.md)
- [A countable allowance for the support of an inverse](bound-for-an-inverse.md)
- [Support cardinality of a quotient](bound-for-a-quotient.md)
- [The subring cut out by an infinite support bound](bounded-support-subring.md)
- [The subfield cut out by an uncountable support bound](bounded-support-subfield.md)

## Sources

- S. Kuhlmann and M. Serra, [*The automorphism group of a valued field of generalised formal power series*](https://arxiv.org/pdf/2107.03362v3), arXiv:2107.03362v3 (11 April 2022), §2, pp. 4–5 (classical Hahn field and its finite-support group ring); Example 3.6.4(ii), p. 17 (subfield at an uncountable regular cutoff).
