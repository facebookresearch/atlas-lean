# Nilpotent groups above the thirteen-twenty-firsts ratio

Let $G$ be a [finite nilpotent group](../../commutators-and-engel-conditions/nilpotent-group.md). If the [comparison ratio](cyclic-comparison-ratio.md) satisfies

$$
\rho(G)>\frac{13}{21},
$$

then at least one of the following holds:

- $G$ is [cyclic](../../group-basics/cyclic-groups/cyclic-group.md).
- $G\cong$ [$Q_8$](../../extensions-and-cohomology/semidirect-products-and-split-extensions/groups-of-small-order/quaternion-group.md) $\times C_m$ for some odd integer $m\geq1$.
- $G\cong (C_2\times C_2)\times C_m$ for some odd integer $m\geq1$.

Here $C_m$ is the cyclic group of order $m$.

## Depends on

- [Comparison of an order sum with the cyclic group](cyclic-comparison-ratio.md)
- [Nilpotent group](../../commutators-and-engel-conditions/nilpotent-group.md)
- [Equality in the direct-product order-sum bound](direct-product-equality.md)
- [Cyclic group](../../group-basics/cyclic-groups/cyclic-group.md)
- [Quaternion group](../../extensions-and-cohomology/semidirect-products-and-split-extensions/groups-of-small-order/quaternion-group.md)
- [Direct product of two groups](../../group-basics/products-and-standard-examples/direct-product-of-groups.md)

## Proof depends on

- [Equality in the direct-product order-sum bound](direct-product-equality.md)
- [Cyclic groups uniquely maximize the sum of element orders](cyclic-maximality.md)
- [Sharp noncyclic bound in terms of the least prime divisor](least-prime-noncyclic-bound.md)
- [A lower estimate for the cyclic order sum](cyclic-lower-estimate.md)
- [Prime-power formula for the cyclic order sum](cyclic-prime-power-formula.md)
- [Generalized quaternion group](../../finite-p-groups/is-generalized-quaternion.md)
- [Subgroup](../../group-basics/subgroup.md)
- [Dihedral group](../../group-basics/products-and-standard-examples/dihedral-group.md)
- [Sylow p-subgroup: a maximal p-subgroup](../../sylow-and-hall-subgroups/sylow-theorems/sylow-subgroup.md)

## Expansion

- Define a $2$-group: a finite group whose order is a power of $2$ (used without proof in Tărnăuceanu, 2019, arXiv:1903.09744v1, proof of Lemma 2.2).
- Define the modular $2$-group $M(2^n)=\langle x,y\mid x^{2^{n-1}}=y^2=1,\ yxy=x^{2^{n-2}+1}\rangle$ for integers $n\geq4$ (Tărnăuceanu, 2019, arXiv:1903.09744v1, proof of Lemma 2.2).
- Define the semidihedral group $S_{2^n}=\langle x,y\mid x^{2^{n-1}}=y^2=1,\ yxy=x^{2^{n-2}-1}\rangle$ of order $2^n$ for integers $n\geq4$ (Tărnăuceanu, 2019, arXiv:1903.09744v1, proof of Lemma 2.2).
- Prove that every finite nilpotent group is isomorphic to the [direct product](../../group-basics/products-and-standard-examples/direct-product-of-groups.md) of its [Sylow subgroups](../../sylow-and-hall-subgroups/sylow-theorems/sylow-subgroup.md) (used without proof in Tărnăuceanu, 2019, arXiv:1903.09744v1, proof of Lemma 2.2).
- Prove that a noncyclic $2$-group of order $2^n$ with a cyclic maximal subgroup is isomorphic to $C_2\times C_{2^{n-1}}$ with $n\geq2$, $M(2^n)$ with $n\geq4$, the [dihedral group](../../group-basics/products-and-standard-examples/dihedral-group.md) $D_{2^n}$ of order $2^n$ with $n\geq3$, the [generalized quaternion group](../../finite-p-groups/is-generalized-quaternion.md) $Q_{2^n}$ with $n\geq3$ or $S_{2^n}$ with $n\geq4$ (used without proof in Tărnăuceanu, 2019, arXiv:1903.09744v1, proof of Lemma 2.2, citing Suzuki, *Group Theory* II, 1986, Theorem 4.1).
- Prove the values of $\psi'(G_1)$ displayed for $G_1\cong C_2\times C_{2^{n_1-1}}$, $M(2^{n_1})$, $D_{2^{n_1}}$, $Q_{2^{n_1}}$ and $S_{2^{n_1}}$, and that each exceeds $13/21$ only for $G_1\cong C_2\times C_2$ and $G_1\cong Q_8$ (stated without proof in Tărnăuceanu, 2019, arXiv:1903.09744v1, proof of Lemma 2.2).

## Sources

- M. Tărnăuceanu, *A criterion for nilpotency of a finite group by the sum of element orders*, *Communications in Algebra* 49 (2021), no. 4, 1571–1577, [doi:10.1080/00927872.2020.1840575](https://doi.org/10.1080/00927872.2020.1840575), Lemma 2.2.
- Open copy: [arXiv:1903.09744v1](https://arxiv.org/abs/1903.09744v1), Section 2, Lemma 2.2.
- arXiv:1903.09744v1 (2019), read; published as *Communications in Algebra* 49 (2021), no. 4, 1571–1577.
