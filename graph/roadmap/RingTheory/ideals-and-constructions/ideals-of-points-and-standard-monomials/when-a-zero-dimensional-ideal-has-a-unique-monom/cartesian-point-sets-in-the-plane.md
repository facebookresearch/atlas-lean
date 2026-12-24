# Cartesian point sets in the plane and uniqueness of the quotient basis

Take a finite set $\Xi$ of distinct points in $F^2$, where $F$ is a field of characteristic zero. Its vanishing ideal is $I(\Xi)=\{p\in F[x,y]:p(\xi)=0\text{ for every }\xi\in\Xi\}$.

Call $\Xi$ **Cartesian** if there are a finite lower set $A\subseteq\mathbb N_0^2$ and injective functions $u,v:\mathbb N_0\to F$ such that

$$\Xi=\{(u(i),v(j)):(i,j)\in A\}.$$

Here lower means that $(i,j)\in A$ forces $(i',j')\in A$ whenever $0\le i'\le i$ and $0\le j'\le j$. The two labelings need not describe a full rectangular grid.

The set $\Xi$ is Cartesian if and only if there is exactly one finite divisor-closed monomial set $O$ whose classes form an $F$-basis of $F[x,y]/I(\Xi)$. The equivalence concerns plane points and uniqueness among such monomial sets.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)

## Proof depends on

- [Testing uniqueness with one elimination order per variable](one-elimination-order-per-variable.md), for passing from agreement of the two elimination staircases to uniqueness among all divisor-closed monomial quotient bases.

For the Cartesian-to-unique implication, Li–Zhang–Dong give Proposition 10. Their proof of the planar equivalence in Theorem 11 refers to Crainic, Lemma 2.1, and Wang–Zhang–Dong, Theorem 6, for the bivariate interpolation input.
- [The unique monomial quotient basis of a Cartesian point set](cartesian-point-set-unique-monomial-basis.md), for the Cartesian-to-unique implication and the explicit basis.
- [Cartesian point sets and nested coordinate fibers](cartesian-point-sets-and-nested-coordinate-fibers.md), for recognizing Cartesian sets from their projected rows and columns.

## Expansion


Proposition 10 gives the forward implication and identifies the basis from the lower set. For the converse, give the bivariate interpolation argument that turns agreement of the two elimination staircases into nesting of the projected rows and columns. Li–Zhang–Dong, Theorem 11 (p. 9), cites Crainic, Lemma 2.1, and Wang–Zhang–Dong, Theorem 6, for the interpolation input.

## Related results

- [Vanishing ideal of a point](../../hilbert-s-nullstellensatz/vanishing-ideal-singleton-eq-ker-aeval.md), for evaluation at one complex point.
- [The ideal and coordinate polynomials of a Cartesian multiset grid](https://github.com/facebookresearch/atlas-lean/blob/5c9784419f7b8de38ad50545c8421d8f6928be27/graph/roadmap/RingTheory/ideals-and-constructions/ideals-of-points-and-standard-monomials/vanishing-ideals-of-cartesian-multiset-grids/multiset-grid.md)
- [A finite order ideal of monomials and its border](https://github.com/facebookresearch/atlas-lean/blob/291c448a0d8006d6b643f47ae0fa5a5253e937f9/graph/roadmap/RingTheory/ideals-and-constructions/gr-bner-bases/border-bases-and-multiplication-matrices/order-ideal-and-border.md)

## Sources

- Zhe Li, Shugong Zhang and Tian Dong, [*Finite Sets of Affine Points with Unique Associated Monomial Order Quotient Bases*](https://arxiv.org/pdf/1102.2471v3), arXiv:1102.2471v3 (1 May 2011), §2, Definition 1 (p. 3), and §3.2, Proposition 10 and Theorem 11 (pp. 8–9); the latter cites [7, Lemma 2.1] and [25, Theorem 6]. Published in *Journal of Algebra and Its Applications* 11 (2012), article 1250025.
