# A divisor test for uniqueness of a monomial quotient basis

Let $F$ be a field of characteristic zero, $R=F[x_1,\ldots,x_d]$ with $d\ge1$, and $I$ a zero-dimensional ideal of $R$. Let $O$ be a finite set of monomials closed under taking divisors, and suppose the family of residue classes $(t+I)_{t\in O}$, indexed by the monomials, is an $F$-basis of $R/I$. Such a set $O$ is called a **monomial order quotient basis**. This definition does not choose a term order.

A corner of $O$ is a monomial outside $O$ that is minimal under divisibility among the monomials outside $O$. In particular, $x^\alpha$ is a corner if it is outside $O$ and $x^\alpha/x_i\in O$ whenever $x_i$ divides $x^\alpha$.

Then $O$ is the only monomial order quotient basis for $I$ if and only if, for every corner $x^\alpha$, the family

$$(x^\beta+I)_{0\le\beta\le\alpha}$$

is linearly dependent over $F$. The inequalities are coordinatewise, so the test uses all divisors, including $x^\alpha$ itself, and dependence is tested in the quotient, not in $R$.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)

## Proof depends on

- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md), for the intersection-of-spans argument for subsets of an independent family in Lemma 2.
- [Monomial order](../../gr-bner-bases/monomial-order.md), for the variable elimination orders in the necessity argument.
- [Initial ideal for a monomial order](../../initial-ideals-of-determinantal-ideals/initial-ideal.md)

Li–Zhang–Dong use standard monomials for those orders to express a corner class in intersecting spans. In the other direction a different divisor-closed basis would contain a corner of $O$ together with all its divisors.
- [Intersections of spans of independent monomial classes](intersection-of-monomial-spans.md)
- [Monomials earlier than a corner in every elimination order divide it](common-elimination-predecessors-divide-the-corner.md)
- [A different monomial quotient basis contains a corner of the first](a-competing-basis-contains-a-corner.md)

## Expansion


The span-intersection lemma and the bound on common elimination-order predecessors supply the two intersection steps in the necessity proof of Proposition 3 (p. 4). The competing-basis lemma supplies the corner and its divisors for the converse (pp. 4–5). The remaining step is to show that, for each elimination order whose standard monomials are $O$, a corner class lies in the span of the members of $O$ that precede it in that order.

## Related results

- [A finite order ideal of monomials and its border](https://github.com/facebookresearch/atlas-lean/blob/291c448a0d8006d6b643f47ae0fa5a5253e937f9/graph/roadmap/RingTheory/ideals-and-constructions/gr-bner-bases/border-bases-and-multiplication-matrices/order-ideal-and-border.md)
- [When a border prebasis is a basis for an ideal](https://github.com/facebookresearch/atlas-lean/blob/291c448a0d8006d6b643f47ae0fa5a5253e937f9/graph/roadmap/RingTheory/ideals-and-constructions/gr-bner-bases/border-bases-and-multiplication-matrices/border-basis.md)

## Sources

- Zhe Li, Shugong Zhang and Tian Dong, [*Finite Sets of Affine Points with Unique Associated Monomial Order Quotient Bases*](https://arxiv.org/pdf/1102.2471v3), arXiv:1102.2471v3 (1 May 2011), §§1–2, pp. 1–3 (field, bases and corners), and §3.1, Proposition 3 with Lemma 2, pp. 3–5. Published in *Journal of Algebra and Its Applications* 11 (2012), article 1250025.
