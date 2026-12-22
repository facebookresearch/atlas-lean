# The sharp cyclic-comparison criterion for solvability

Let $G$ be a finite group. If

$$
\rho(G)>\frac{211}{1617},
$$

then $G$ is solvable (its derived series reaches $1$). The endpoint is sharp: $\psi(A_5)=211$ and $\psi(C_{60})=1617$, and $A_5$ is not solvable.

## Depends on


- [Comparison with the cyclic group](cyclic-comparison-ratio.md)
- [Solvable group](../../soluble-finite-groups/solvable-group.md)
- [Sum of element orders of a finite group](sum-of-element-orders.md)

## Proof depends on


- [Cyclic prime-factorization formula](cyclic-factorization-formula.md)
- [Normal cyclic Sylow bound](normal-cyclic-sylow-bound.md)
- [A cyclic subgroup index bound from the cyclic-comparison ratio](../element-orders/cyclic-comparison-forces-small-index.md)
- [Prime-power formula for the cyclic order sum](cyclic-prime-power-formula.md)
- [Submultiplicativity of element-order sums](direct-product-bound.md)
- [Equality in the direct-product order-sum bound](direct-product-equality.md)
- [Order-sum bound under a normal quotient](normal-quotient-bound.md)
- [Lucchini's index bound for the core of a proper cyclic subgroup](cyclic-core-index-bound.md)

## Expansion

Expand the induction on the number of prime divisors of $|G|$: treat the trivial group and the prime-power case, use Burnside’s two-prime theorem, and show that quotienting by a normal cyclic Sylow subgroup preserves the strict ratio inequality and allows solvability to lift. Without such a Sylow subgroup, justify the solvability reduction from a cyclic subgroup of index less than $2p$, where $p$ is the largest prime divisor of $|G|$. This requires the separate cyclic-sum estimate for $p\ge13$ and, among the remaining prime sets, the odd-order theorem and the exclusion using Suzuki groups when $3$ does not divide $|G|$.

The linked cyclic-index estimate gives the numerical bound but does not settle the cases. For $\{2,3,5\}$, treat indices $10,12,15,16,18$, including the maximal-subgroup and normal-complement arguments, the prime-power-index criterion, and the cyclic-core quotient arguments of orders $60$, $120$, and $180$, with their central-extension and order-sum estimates. For $\{2,3,7\}$, treat index $16$ by the prime-power-index criterion and index $14$ by the cyclic-core argument and the order-$168$ quotient estimate. For $\{2,3,5,7\}$, account for indices $14,15,16,18,20,21$, including the Sylow-normalizer constraints and forbidden Sylow counts. For $\{2,3,11\}$, $\{2,3,5,11\}$, and $\{2,3,7,11\}$, complete the application of the index-less-than-$2p$ reduction. For $\{2,3,5,7,11\}$, rule out index $22$ using the forbidden count of Sylow $7$-subgroups.

Keep the strict hypothesis $\rho(G)>211/1617$. The group $A_5$ attains equality and is not solvable. Remark 3.1 gives further equality examples $A_5\times C_m$ for positive integers $m$ coprime to $30$; these examples are not a classification.

## Sources


- M. Baniasad Azad and B. Khosravi, *A criterion for solvability of a finite group by the sum of element orders*, Journal of Algebra **516** (2018), 115–124.
- M. Tărnăuceanu, *Detecting structural properties of finite groups by the sum of element orders*, [arXiv:1904.03340](https://arxiv.org/abs/1904.03340), Theorem C.
- M. Baniasad Azad and B. Khosravi, *A criterion for solvability of a finite group by the sum of element orders*, Journal of Algebra **516** (2018), 115–124, arXiv:1808.00253v1, Section 3, proof of the conjecture and Remark 3.1.

