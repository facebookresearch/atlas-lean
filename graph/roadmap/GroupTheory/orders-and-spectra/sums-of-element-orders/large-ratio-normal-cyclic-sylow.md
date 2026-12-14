# A normal cyclic Sylow subgroup above the nilpotency threshold

Let $G$ be a finite group that is not a $2$-group, and let $p$ be the largest prime divisor of $|G|$. If

$$
\rho(G)>\frac{13}{21},
$$

then $G$ has a [cyclic](../../group-basics/cyclic-groups/cyclic-group.md) [normal](../../group-basics/normal-subgroup.md) [Sylow $r$-subgroup](../../sylow-and-hall-subgroups/sylow-theorems/sylow-subgroup.md) for some prime $r$ with $r=2$ or $r=p$.

## Depends on

- [Comparison with the cyclic group](cyclic-comparison-ratio.md)
- [Normal cyclic Sylow subgroup inequality](normal-cyclic-sylow-bound.md)
- [Cyclic group](../../group-basics/cyclic-groups/cyclic-group.md)
- [Normal subgroup](../../group-basics/normal-subgroup.md)
- [Sylow p-subgroup: a maximal p-subgroup](../../sylow-and-hall-subgroups/sylow-theorems/sylow-subgroup.md)

## Proof depends on

- [Sharp bound using the least prime divisor](least-prime-noncyclic-bound.md)
- [A lower estimate for the cyclic order sum](cyclic-lower-estimate.md)
- Tărnăuceanu, Section 1, inequality (1).
- Tărnăuceanu, proof of Lemma 2.1: the large-element estimate, cyclic-subgroup indices, Sylow normalizers, and the final index-three case.

## Expansion

Resolve the cyclic lower estimate of Lemma 1.4(3) and the proof dependency of the least-prime noncyclic bound. Supply a proof of Section 1, inequality (1), $f(q)<1/(q-1)$ for a prime $q$, where $f(q)=(q^3-q+1)(q+1)/(q^5+1)$.

Complete the final index-three case in the proof of Lemma 2.1, where the normalizer of the Sylow $2$-subgroup is the cyclic subgroup and every element outside that cyclic subgroup has order at most $|G|/3$. Complete the closing computation for this case.

## Sources

- M. Tărnăuceanu, *A criterion for nilpotency of a finite group by the sum of element orders*, *Communications in Algebra* 49 (2021), no. 4, 1571–1577, [doi:10.1080/00927872.2020.1840575](https://doi.org/10.1080/00927872.2020.1840575), Lemma 2.1.
- Open copy: [arXiv:1903.09744v1](https://arxiv.org/abs/1903.09744v1), Section 2, Lemma 2.1.
