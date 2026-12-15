# A normal cyclic Sylow subgroup above the nilpotency threshold

Let $G$ be a finite group that is not a $2$-group, and let $p$ be the largest prime divisor of $|G|$. If the [comparison ratio](cyclic-comparison-ratio.md) satisfies

$$
\rho(G)>\frac{13}{21},
$$

then $G$ has a [cyclic](../../group-basics/cyclic-groups/cyclic-group.md) [normal](../../group-basics/normal-subgroup.md) [Sylow $r$-subgroup](../../sylow-and-hall-subgroups/sylow-theorems/sylow-subgroup.md) for some prime $r$ with $r=2$ or $r=p$.

## Depends on

- [Comparison of an order sum with the cyclic group](cyclic-comparison-ratio.md)
- [Order-sum bound for a normal cyclic Sylow subgroup](normal-cyclic-sylow-bound.md)
- [Cyclic group](../../group-basics/cyclic-groups/cyclic-group.md)
- [Normal subgroup](../../group-basics/normal-subgroup.md)
- [Sylow p-subgroup: a maximal p-subgroup](../../sylow-and-hall-subgroups/sylow-theorems/sylow-subgroup.md)

## Proof depends on

- [Sharp noncyclic bound in terms of the least prime divisor](least-prime-noncyclic-bound.md)
- [A lower estimate for the cyclic order sum](cyclic-lower-estimate.md)

## Expansion

Define a $2$-group.

Define the normalizer $N_G(Q)$ of a subgroup $Q$ of $G$.

Define the element order $o(x)$ for $x\in G$.

Define the subgroup index $[G:A]$ for a subgroup $A$ of $G$.

Prove that $\frac{(q^3-q+1)(q+1)}{q^5+1}<\frac{1}{q-1}$ for every prime $q$.

Prove that if $G$ is a finite noncyclic group with largest prime divisor $p$ and $\rho(G)>13/21$, then some $x\in G$ satisfies $o(x)>\frac{26}{21(p+1)}|G|$.

Prove that if $G$ is a finite group of order $2^a3^b$ with $a,b\geq1$, $A$ is a cyclic subgroup of index $3$, $Q$ is a Sylow $2$-subgroup contained in $A$, $N_G(Q)=A$, and $o(y)\leq|G|/3$ for every $y\in G\setminus A$, then $\rho(G)\leq\frac{(2^{2a+1}+1)(3^{2b-1}+1)+2^{2a+3}3^{2b-1}}{(2^{2a+1}+1)(3^{2b+1}+1)}$.

Prove that $\frac{(2^{2a+1}+1)(3^{2b-1}+1)+2^{2a+3}3^{2b-1}}{(2^{2a+1}+1)(3^{2b+1}+1)}<\frac{13}{21}$ for all integers $a,b\geq1$.

## Sources

- M. Tărnăuceanu, *A criterion for nilpotency of a finite group by the sum of element orders*, *Communications in Algebra* 49 (2021), no. 4, 1571–1577, [doi:10.1080/00927872.2020.1840575](https://doi.org/10.1080/00927872.2020.1840575), Lemma 2.1.
- Open copy: [arXiv:1903.09744v1](https://arxiv.org/abs/1903.09744v1), Section 2, Lemma 2.1.
