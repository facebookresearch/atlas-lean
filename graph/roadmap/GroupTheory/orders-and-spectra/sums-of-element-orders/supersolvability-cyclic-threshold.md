# The thirty-one-seventy-sevenths supersolvability criterion

Let $G$ be a finite group. If

$$
\rho(G)>\frac{31}{77},
$$

then $G$ is supersoluble: it has a finite series from $1$ to $G$, all terms normal in $G$, with cyclic factors. The bound is strict and sharp, since $\psi(A_4)=31$ and $\psi(C_{12})=77$, while $A_4$ is not supersoluble.

## Depends on

- [Comparison with the cyclic group](cyclic-comparison-ratio.md)
- [Supersoluble groups via cyclic normal series](../../soluble-finite-groups/abnormal-supersoluble-factorizations/is-supersoluble.md)
- [Group](../../group-basics/group.md)
- [Sum of element orders](sum-of-element-orders.md)

## Proof depends on

- [Normal cyclic Sylow bound](normal-cyclic-sylow-bound.md)
- [Normal quotient bound](normal-quotient-bound.md)
- [Cyclic prime-factorization formula](cyclic-factorization-formula.md)
- [Lucchini's cyclic-core bound](cyclic-core-index-bound.md)
- [Equality in the direct-product order-sum bound](direct-product-equality.md)
- [Cyclic prime-power formula](cyclic-prime-power-formula.md)
- [A small cyclic index forces a normal Sylow subgroup or a maximal subgroup](normal-cyclic-sylow-or-maximal-index.md)
- [Cyclic subgroup index from an order-sum comparison](cyclic-index-from-order-sum-comparison.md)
- [A cyclic order-sum lower bound with largest prime at least eleven](cyclic-order-sum-large-prime-bound.md)
- Section 2.1: supersolubility of finite $p$-groups; cyclic-normal-subgroup closure with a supersoluble quotient.
- Section 2.1, Cases 1 and 2: small-quotient supersolubility, the order-$12$ identification with $A_4$, characteristic subgroups of the cyclic core, and the order-$24$ and order-$36$ lists with their order sums.

## Expansion

Organize the induction on $|\pi(G)|$ in Section 2.1, where $\pi(G)$ is the set of prime divisors of $|G|$. Account for $|G|=1$ and supply the finite $p$-group supersolubility step used as the base case.

In Case (I), record the transfer of the strict comparison bound to the [quotient](../../group-basics/quotient-group.md) by a normal cyclic [Sylow subgroup](../../sylow-and-hall-subgroups/sylow-theorems/sylow-subgroup.md) using the normal cyclic Sylow bound and coprime direct-product equality. Supply the cyclic-normal-subgroup closure step with a supersoluble quotient used after induction.

In Case (II), record the exclusion of a largest prime $p\geq11$ using Lemmas 1.8 and 1.5, followed by the five printed small-prime cases using the cyclic index, cyclic core, normal quotient and cyclic prime-power bounds. The proofs cited by Lemmas 1.5, 1.7 and 1.8 remain open on their respective pages. Resolve Lemma 1.7's missing nonzero and sign hypotheses on $r,s$ before using its general formulation.

Supply the small-quotient and characteristic-subgroup steps used in Cases 1 and 2:

- The supersolubility of the quotients in the cyclic-index-$3$ branch, the order-$12$ identification of a non-supersoluble quotient with [$A_4$](../../permutation-groups/symmetric-groups/alternating-group.md), and the supersolubility of groups of orders $5$, $10$, $15$ and $20$.
- The [characteristic subgroups](../../automorphisms/inner-automorphisms-and-characteristic-subgroups/characteristic-subgroup.md) of the cyclic [core](../../group-basics/cosets-index-and-normality/normal-core.md) with indices $2$ and $3$ under the respective hypotheses of Case 1, their normality in $G$, and the non-supersolubility of the resulting quotients of orders $24$ and $36$.
- The non-supersoluble order-$24$ list $\mathrm{SL}(2,3)$, [$S_4$](../../automorphisms/automorphism-groups/symmetric-group.md), [$C_2\times A_4$](../../group-basics/products-and-standard-examples/direct-product-of-groups.md), with printed order sums $99$, $67$, $87$, respectively.
- The non-supersoluble order-$36$ list $(C_2\times C_2):C_9$, $(C_3\times C_3):C_4$, $C_3\times A_4$, with printed order sums $265$, $115$, $121$, respectively. The [semidirect-product](../../extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md) actions require specification.

The printed case split reduces to $\pi(G)\subseteq\{2,3,5,7\}$ with at least two primes but omits $\pi(G)=\{3,5,7\}$. Resolve this coverage gap; the five listed cases do not supply its argument.

## Sources

- M. Baniasad Azad and B. Khosravi, *On two conjectures about the sum of element orders*, [arXiv:1905.00815](https://arxiv.org/abs/1905.00815), Section 2.1, proof of the [T]-conjecture.
