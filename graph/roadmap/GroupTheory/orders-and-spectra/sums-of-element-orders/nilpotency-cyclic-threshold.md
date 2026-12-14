# The thirteen-twenty-firsts nilpotency criterion

Let $G$ be a finite group. If

$$
\rho(G)>\frac{13}{21},
$$

then $G$ is nilpotent (its upper central series reaches $G$). The strict inequality cannot be weakened: $\psi(S_3)=13$ and $\psi(C_6)=21$, but $S_3$ is not nilpotent.

## Depends on

- [Comparison with the cyclic group](cyclic-comparison-ratio.md)
- [Nilpotent group](../../commutators-and-engel-conditions/nilpotent-group.md)
- [Sum of element orders](sum-of-element-orders.md)

## Proof depends on

- [Cyclic prime-factorization formula](cyclic-factorization-formula.md)
- [Normal cyclic Sylow bound](normal-cyclic-sylow-bound.md)
- [Sharp cyclic-comparison criterion for solvability](solvability-cyclic-threshold.md)
- [Least-prime bound](least-prime-noncyclic-bound.md)
- [Hall subgroup existence in soluble groups](../../sylow-and-hall-subgroups/hall-subgroups/hall-subgroups-exist-in-soluble-groups.md)
- [Equality in the direct-product order-sum bound](direct-product-equality.md)
- [Cyclic prime-power formula](cyclic-prime-power-formula.md)
- [Cyclic groups uniquely maximize the order sum](cyclic-maximality.md)
- [A lower estimate for the cyclic order sum](cyclic-lower-estimate.md)
- Tărnăuceanu, Lemma 1.4(5): the semidirect-product order-sum formula, quoted from Herzog–Longobardi–Maj, Lemma 2.2(5).
- [The order-to-order-sum bound for a nontrivial odd cyclic prime-power group](odd-cyclic-prime-power-ratio.md)
- [A normal cyclic Sylow subgroup above the nilpotency threshold](large-ratio-normal-cyclic-sylow.md)
- [Nilpotent groups above the thirteen-twenty-firsts ratio](nilpotent-large-ratio-classification.md)
- Tărnăuceanu, Section 1, inequality (1).
- Tărnăuceanu, proof of Theorem 1.1: induction through the normal Sylow quotient, the normal $2$-complement step, and the three centralizer/maximal-subgroup cases.

## Expansion

Complete the largest-prime/Sylow reduction and its final index-three case in Lemma 2.1. Resolve the cyclic lower estimate of Lemma 1.4(3), cited to Herzog–Longobardi–Maj, proof of Lemma 2.9(2). State and prove the semidirect-product order-sum formula of Lemma 1.4(5): if $G=P\rtimes H$, where $P$ is a cyclic $p$-group, $|H|>1$ and $\gcd(p,|H|)=1$, then $\psi(G)=|P|\psi(H)+(\psi(P)-|P|)\psi(C_H(P))$; the source quotes it from their Lemma 2.2(5). Supply the proof of Lemma 2.3, including its equality case and the nontriviality convention for its cyclic prime-power group.

Supply a proof of Section 1, inequality (1), $f(q)<1/(q-1)$ for a prime $q$, where $f(q)=(q^3-q+1)(q+1)/(q^5+1)$. Resolve the dependencies of the normal cyclic Sylow bound, least-prime bound, and solvability criterion. Complete Lemma 2.2 through the Sylow direct-product decomposition, the cyclic-maximal-subgroup reduction, Suzuki, *Group Theory*, II, Theorem 4.1, and the four nonabelian ratio calculations and comparisons printed without derivation.

Supply a result for the normal $2$-complement step in the $r=2$ case. The $r=p$ case uses the solvability criterion and Hall subgroup existence to obtain a $p$-complement. Complete the centralizer/maximal-subgroup bounds in the three complement cases in the proof of Theorem 1.1, including the closing estimates for the quaternion and $C_2\times C_2$ cases. The sharp endpoint is a separate classification in the source, not a prerequisite here.

## Sources

- M. Tărnăuceanu, *A criterion for nilpotency of a finite group by the sum of element orders*, [arXiv:1903.09744](https://arxiv.org/abs/1903.09744), Theorem 1.1 (implication).
- M. Tărnăuceanu, *A criterion for nilpotency of a finite group by the sum of element orders*, *Communications in Algebra* 49 (2021), no. 4, 1571–1577, [doi:10.1080/00927872.2020.1840575](https://doi.org/10.1080/00927872.2020.1840575), Theorem 1.1; open copy [arXiv:1903.09744v1](https://arxiv.org/abs/1903.09744v1), Section 2, proof of Theorem 1.1.
