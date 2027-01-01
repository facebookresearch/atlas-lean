# The permutation character of a Cartesian product

Let $X$ and $Y$ be finite sets acted on by a finite group $G$, with complex permutation characters $\pi_X$ and $\pi_Y$. Give $X\times Y$ the diagonal action $g\cdot(x,y)=(g\cdot x,g\cdot y)$. The character of this action is the pointwise product: $\pi_{X\times Y}(g)=\pi_X(g)\pi_Y(g)$ for every $g\in G$.

## Depends on

- [A permutation character counts fixed points](permutation-character-counts-fixed-points.md)
- [Action of a monoid or a group on a set](../../../permutation-groups/group-actions/group-action.md)
- [Finite set](../../../../SetTheory/finite-sets/finite-set.md)
- [Diagonal monoid action on a pair](../../../permutation-groups/group-actions/actions-on-products-and-subsets/coordinatewise-actions-on-products/product-of-two.md)

## Proof depends on

- [Points fixed by one element under an action](../../../permutation-groups/group-actions/points-fixed-by-an-element.md)
- [Fixed points of a product map](../../../../Dynamics/topological-symbolic-dynamics/periodic-points-and-minimal-periods/fixed-points-of-a-product-map.md)
- [Counting a finite Cartesian product](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/counting-a-finite-cartesian-product/counting-a-finite-cartesian-product.md)

## Expansion

- Prove that for any finite $G$-set $Z$ and any $g \in G$, $\pi_Z(g) = |\{z \in Z : g \cdot z = z\}|$ ([A permutation character counts fixed points](permutation-character-counts-fixed-points.md)).
- Prove that for every $g \in G$, the number of pairs $(x, y) \in X \times Y$ fixed by $g$ under the diagonal action equals $|\{x \in X : g \cdot x = x\}| \cdot |\{y \in Y : g \cdot y = y\}|$ (Chua, 2016, Section 7, proof of lemma on p. 33).

## Sources

- P. J. Cameron, [*Notes on permutation characters*](https://webspace.maths.qmul.ac.uk/p.j.cameron/permgps/pc.pdf), May 2001, p. 1, orbit identities in the second paragraph, before Lemma 0.1.
- D. Chua, [*Part II — Representation Theory*](https://dec41.user.srcf.net/notes/II_L/representation_theory.pdf), Lent 2016, notes based on lectures by S. Martin, §7, lemma on the action on two sets, p. 33.
