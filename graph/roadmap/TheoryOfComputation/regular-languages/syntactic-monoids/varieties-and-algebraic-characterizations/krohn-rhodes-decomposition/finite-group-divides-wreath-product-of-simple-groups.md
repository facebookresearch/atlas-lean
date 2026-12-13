# A finite group divides a wreath product of simple groups

For every finite group $G$ there are $m \ge 0$ and groups $G_1, \dots, G_m$, each simple and [dividing](transformation-monoids-and-strong-division.md) $G$, such that

$$(G, G) \prec (G_1, G_1) \wr \cdots \wr (G_m, G_m) \qquad\text{and}\qquad |G_1| \cdots |G_m| = |G|,$$

where each group acts on itself by right multiplication, $\wr$ is the iterated wreath product (for $m = 0$ the trivial transformation monoid $(\{1\}, \{1\})$) and $\prec$ is strong division. Here, as in the source, a group is simple when its only normal subgroups are the trivial subgroup and the group itself, so that the trivial group counts as simple, unlike on the page [Simple group](../../../../../GroupTheory/group-basics/simple-group.md).

## Depends on

- [Transformation monoids, wreath products and strong division](transformation-monoids-and-strong-division.md)
- [Normal subgroup](../../../../../GroupTheory/group-basics/normal-subgroup.md)

## Proof depends on

- [A group divides the wreath product of a normal subgroup and its quotient](group-divides-wreath-product-of-normal-subgroup-and-quotient.md)
- [Lagrange's theorem: the order of a group is the number of cosets of a subgroup times its order](../../../../../GroupTheory/group-basics/lagrange-theorem.md)
- [Wreath products preserve strong division](wreath-product-preserves-strong-division.md)
- [The wreath product of transformation monoids is associative](wreath-product-of-transformation-monoids-is-associative.md)
- [Division and strong division are transitive](division-and-strong-division-are-transitive.md)

## Sources

- V. Diekert, M. Kufleitner and B. Steinberg, "The Krohn–Rhodes theorem and local divisors", *Fundamenta Informaticae* 116 (2012), 65–77, <https://doi.org/10.3233/FI-2012-669>, cited by the numbering of the authors' version arXiv:1111.1585v1, <https://arxiv.org/abs/1111.1585v1>: the definition of a simple group before Corollary 2.8, and Corollary 2.8 with its proof (induction by Proposition 2.7 and $|N| \cdot |G/N| = |G|$).
