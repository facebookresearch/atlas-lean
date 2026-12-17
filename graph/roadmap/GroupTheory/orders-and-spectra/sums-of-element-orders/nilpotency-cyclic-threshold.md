# The thirteen-twenty-firsts nilpotency criterion

Let $G$ be a finite group. If

$$
\rho(G)>\frac{13}{21},
$$

then $G$ is nilpotent (its upper central series reaches $G$). The strict inequality cannot be weakened: $\psi(S_3)=13$ and $\psi(C_6)=21$, but $S_3$ is not nilpotent.

## Depends on

- [Comparison with the cyclic group](cyclic-comparison-ratio.md)
- [Nilpotent group](../../commutators-and-engel-conditions/nilpotent-group.md)
- [Sum of element orders of a finite group](sum-of-element-orders.md)
- [Normal subgroup](../../group-basics/normal-subgroup.md)
- [Sylow p-subgroup: a maximal p-subgroup](../../sylow-and-hall-subgroups/sylow-theorems/sylow-subgroup.md)
- [Cyclic group](../../group-basics/cyclic-groups/cyclic-group.md)
- [Quaternion group](../../extensions-and-cohomology/semidirect-products-and-split-extensions/groups-of-small-order/quaternion-group.md)
- [Direct product of two groups](../../group-basics/products-and-standard-examples/direct-product-of-groups.md)
- [Symmetric group: the group of permutations of a set](../../automorphisms/automorphism-groups/symmetric-group.md)

## Proof depends on

- [Cyclic prime-factorization formula](cyclic-factorization-formula.md)
- [Normal cyclic Sylow bound](normal-cyclic-sylow-bound.md)
- [Sharp cyclic-comparison criterion for solvability](solvability-cyclic-threshold.md)
- [Least-prime bound](least-prime-noncyclic-bound.md)
- [Hall subgroup existence in soluble groups](../../sylow-and-hall-subgroups/hall-subgroups/hall-subgroups-exist-in-soluble-groups.md)
- [Equality in the direct-product order-sum bound](direct-product-equality.md)
- [Prime-power formula for the cyclic order sum](cyclic-prime-power-formula.md)
- [Cyclic groups uniquely maximize the sum of element orders](cyclic-maximality.md)
- [A lower estimate for the cyclic order sum](cyclic-lower-estimate.md)
- [The order-to-order-sum bound for a nontrivial odd cyclic prime-power group](odd-cyclic-prime-power-ratio.md)
- [A normal cyclic Sylow subgroup above the nilpotency threshold](large-ratio-normal-cyclic-sylow.md)
- [Nilpotent groups above the thirteen-twenty-firsts ratio](nilpotent-large-ratio-classification.md)
- [Semidirect product of groups](../../extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md)
- [Centralizer of a subset of a group](../../conjugacy-classes/conjugation-and-the-class-equation/centralizer.md)

## Expansion

The proof uses the solvability criterion and Hall subgroup existence to obtain a p-complement. The sharp endpoint is a separate classification in the source, not a prerequisite here.

- Prove that if $G$ is a [semidirect product](../../extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md) $P\rtimes H$, where $P$ is a cyclic $p$-group, $|H|>1$ and $\gcd(p,|H|)=1$, then $\psi(G)=|P|\psi(H)+(\psi(P)-|P|)\psi(C_H(P))$, where $C_H(P)$ is the [centralizer](../../conjugacy-classes/conjugation-and-the-class-equation/centralizer.md) of $P$ in $H$ (used without proof in Tărnăuceanu, 2019, arXiv:1903.09744v1, Lemma 1.4(5), citing Herzog, Longobardi and Maj, *An exact upper bound for sums of element orders in non-cyclic finite groups*, 2018, Lemma 2.2(5)).
- Prove that a finite group with a cyclic normal Sylow $2$-subgroup has a normal $2$-complement, that is, a normal subgroup $K$ with $G=PK$ and $P\cap K=1$ for a Sylow $2$-subgroup $P$ of $G$ (used without proof in Tărnăuceanu, 2019, arXiv:1903.09744v1, proof of Theorem 1.1).
- Prove that, for $H\cong H_1\times C_m$ with $m$ odd and $C_H(P)$ a proper subgroup of $H$, $\psi'(H)=27/43$ and $\psi(C_H(P))/\psi(C_{|H|})\le 11/43$ when $H_1\cong Q_8$, $\psi'(H)=7/11$ and $\psi(C_H(P))/\psi(C_{|H|})\le 3/11$ when $H_1\cong C_2\times C_2$, and $\psi(C_H(P))/\psi(C_{|H|})\le 1/3$ when $H_1$ is cyclic of order $2^{n_1}$ (stated without proof in Tărnăuceanu, 2019, arXiv:1903.09744v1, proof of Theorem 1.1, Cases 1–3).

## Sources

- M. Tărnăuceanu, *A criterion for nilpotency of a finite group by the sum of element orders*, [arXiv:1903.09744](https://arxiv.org/abs/1903.09744), Theorem 1.1 (implication).
- M. Tărnăuceanu, *A criterion for nilpotency of a finite group by the sum of element orders*, *Communications in Algebra* 49 (2021), no. 4, 1571–1577, [doi:10.1080/00927872.2020.1840575](https://doi.org/10.1080/00927872.2020.1840575), Theorem 1.1; open copy [arXiv:1903.09744v1](https://arxiv.org/abs/1903.09744v1), Section 2, proof of Theorem 1.1.
- M. Herzog, P. Longobardi and M. Maj, *An exact upper bound for sums of element orders in non-cyclic finite groups*, Journal of Pure and Applied Algebra 222 (2018), no. 7, 1628–1642, [doi:10.1016/j.jpaa.2017.07.015](https://doi.org/10.1016/j.jpaa.2017.07.015), Lemma 2.2(5) (not read; unverified).
- arXiv:1903.09744v1 (2019), read; published as *Communications in Algebra* 49 (2021), no. 4, 1571–1577.
