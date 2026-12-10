# Minimal normal subgroups of finite solvable groups are elementary abelian

Let $G$ be a nontrivial finite [solvable group](../solvable-group.md), and let $N$ be a [minimal normal subgroup](../../periodic-and-locally-finite-groups/centralizer-dimension-of-locally-finite-groups/is-minimal-normal.md) of $G$: a nontrivial normal subgroup that contains no normal subgroup of $G$ other than $1$ and $N$. Then there are a prime $p$ and an integer $k \ge 1$ such that $N$ is isomorphic to the [direct product](../../group-basics/products-and-standard-examples/direct-product-of-groups.md) $(\mathbb{Z}/p\mathbb{Z})^k$ of $k$ copies of the [cyclic group](../../group-basics/cyclic-groups/cyclic-group.md) of order $p$.

## Depends on

- [Solvable group](../solvable-group.md), for the hypothesis on $G$
- [Minimal normal subgroups](../../periodic-and-locally-finite-groups/centralizer-dimension-of-locally-finite-groups/is-minimal-normal.md), for $N$
- [Direct product of two groups](../../group-basics/products-and-standard-examples/direct-product-of-groups.md), iterated for the power $(\mathbb{Z}/p\mathbb{Z})^k$
- [Cyclic group](../../group-basics/cyclic-groups/cyclic-group.md), for $\mathbb{Z}/p\mathbb{Z}$
- [Elementary abelian subgroups](../../extensions-and-cohomology/ranks-in-elementary-abelian-extensions/is-elementary-abelian.md), for the property named in the title
- [Isomorphism of groups](../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md), for the comparison with the product
- [Prime number](../../../NumberTheory/primes-primality/prime-number.md), for $p$

## Proof depends on

- [A nontrivial normal subgroup of a solvable group contains a nontrivial abelian normal subgroup](nontrivial-normal-subgroup-of-solvable-group-contains-abelian-normal-subgroup.md), applied to $N$: minimality forces that abelian subgroup to equal $N$
- [Cauchy's theorem: a finite group whose order is divisible by a prime p has an element of order p](../../permutation-groups/symmetric-groups/cauchy-theorem-groups.md), so for a prime $p$ dividing $|N|$, the subgroup $N[p]=\{x\in N:x^p=1\}$ is nontrivial
- [Characteristic subgroup](../../automorphisms/inner-automorphisms-and-characteristic-subgroups/characteristic-subgroup.md), since every automorphism of $N$ preserves $N[p]$; conjugation by $G$ restricts to such automorphisms, so minimality gives $N[p]=N$
- [Invariant factor decomposition of finite abelian groups](../../abelian-groups/structure-of-finitely-generated-abelian-groups/equiv-direct-sum-invariant-factors-of-fi.md), for a finite abelian group in which every element satisfies $x^p = 1$

## Sources

- K. Conrad, *Subgroup series II*, author’s PDF generated 24 November 2024, <https://kconrad.math.uconn.edu/blurbs/grouptheory/subgpseries2.pdf>, Theorem 2.4(1), p. 2, with its proof on pp. 2–3.
