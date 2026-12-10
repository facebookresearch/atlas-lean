# The number of maximal subgroups of a finite p-group

Let $p$ be a prime, let $G$ be a group whose order is a power of $p$, and let $\Phi(G)$ be its [Frattini subgroup](../frattini-quotients-of-p-groups/frattini-subgroup.md), the intersection of the maximal subgroups of $G$ (with $\Phi(G) = G$ when $G$ is trivial). Then the number of elements of order $p$ in the quotient group $G/\Phi(G)$ is $p^n - 1$ for some integer $n \ge 0$, and the number of maximal subgroups of $G$ is

$$\frac{p^n - 1}{p - 1}.$$

Here a maximal subgroup of $G$ is a subgroup $M \ne G$ such that the only subgroups of $G$ containing $M$ are $M$ and $G$. For the trivial group, $n = 0$ and there is no maximal subgroup.

## Depends on

- [Frattini subgroup](../frattini-quotients-of-p-groups/frattini-subgroup.md)
- [Quotient group by a normal subgroup](../../group-basics/quotient-group.md)
- [Order of an element of a group](../../orders-and-spectra/element-orders/order-of-an-element.md)
- [Subgroup](../../group-basics/subgroup.md)

## Proof depends on

- [The maximal subgroups of a finite p-group are normal of index p](the-maximal-subgroups-of-a-finite-p-group-are-normal-of-index-p.md), so that $G/\Phi(G)$ has exponent $p$
- [The Frattini quotient of a finite p-group is elementary abelian](../frattini-quotients-of-p-groups/frattini-quotient-elementary-abelian.md), for $G/\Phi(G) \cong (\mathbb{Z}/p\mathbb{Z})^n$
- [Correspondence theorem for groups](../../group-basics/homomorphisms-and-isomorphism-theorems/correspondence-theorem.md), since the maximal subgroups of $G$ all contain $\Phi(G)$ and correspond to those of $G/\Phi(G)$

## Sources

- Keith Conrad, *Subgroup series II*, expository notes, <https://kconrad.math.uconn.edu/blurbs/grouptheory/subgpseries2.pdf> (copy read 10 December 2026), Theorem 3.11, p. 7, with Definition 3.10, p. 7, for the Frattini subgroup.
