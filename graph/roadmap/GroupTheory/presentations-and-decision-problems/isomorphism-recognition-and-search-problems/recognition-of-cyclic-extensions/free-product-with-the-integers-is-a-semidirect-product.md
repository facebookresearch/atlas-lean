# A free product with the integers is a semidirect product

The free product of any group $K$ with $\mathbb Z$ is the semidirect product, by $\mathbb Z$, of a free product of countably many copies of $K$, with the generator of $\mathbb Z$ shifting the copies.

**Lemma (Cavallo, Delgado, Kahrobaei and Ventura).** Let $K = \langle X \mid R \rangle$ be a group given by any [presentation](../../finite-generation-and-presentation/generators-and-relations/presented-group.md). For $i \in \mathbb Z$ let $\langle X^{(i)} \mid R^{(i)} \rangle$ be pairwise disjoint copies of this presentation, write $x^{(i)}$ for the copy of $x \in X$ in $X^{(i)}$, and let

$$
\mathop{\ast}_{i \in \mathbb Z} K = \Big\langle X^{(i)} \ (i \in \mathbb Z) \ \Big| \ R^{(i)} \ (i \in \mathbb Z) \Big\rangle
$$

be the [free product](../../../free-groups/free-products/free-product.md) of these copies. Let $\tau$ be the automorphism shifting the copies, with $\tau(x^{(i)}) = x^{(i+1)}$ for all $i \in \mathbb Z$ and $x \in X$. Then the [semidirect product](../../../extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md) of $\mathop{\ast}_{i \in \mathbb Z} K$ by $\mathbb Z$, with the generator of $\mathbb Z$ acting by $\tau$, is isomorphic to the free product $K \ast \mathbb Z$.

## Depends on

- [Free product of groups](../../../free-groups/free-products/free-product.md)
- [Semidirect product of groups](../../../extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md)
- [Group given by generators and relations](../../finite-generation-and-presentation/generators-and-relations/presented-group.md)

## Proof depends on

- [Homomorphisms out of a presented group (von Dyck's theorem)](../../finite-generation-and-presentation/generators-and-relations/universal-property-of-presented-groups.md): maps between presented groups.
- [Presentation of a free product of presented groups](../../finite-generation-and-presentation/generators-and-relations/free-products-and-amalgams/presentation-of-a-free-product.md): the presentation of $K \ast \mathbb Z$.
- [Presentation of a cyclic group](../../presentations-of-standard-groups/presentation-of-a-cyclic-group.md): $\langle t \mid \ \rangle$ presents $\mathbb Z$.
- [An HNN extension along an automorphism is a semidirect product](../../finite-generation-and-presentation/generators-and-relations/free-products-and-amalgams/hnn-extension-of-an-automorphism.md): the semidirect product by $\tau$ as an HNN extension.

## Expansion

This node is still to be broken down. A good expansion adds a page for the fact that the HNN extension of a group $\langle X \mid R \rangle$ along an automorphism $\alpha$ is presented by $\langle X, t \mid R,\ t x t^{-1} = \alpha(x)\ (x \in X) \rangle$ (Section 3, equation (5), p. 5), and links it here.

## Sources

- B. Cavallo, J. Delgado, D. Kahrobaei and E. Ventura, "Algorithmic recognition of infinite cyclic extensions", Journal of Pure and Applied Algebra 221 (2017), no. 9, 2157–2179, https://doi.org/10.1016/j.jpaa.2016.10.008 (not read; unverified); read in arXiv:1509.05879v2, whose numbering and pages are used here: Lemma 5.1, equations (13) and (14), and its proof (Section 5, pp. 9–10).
