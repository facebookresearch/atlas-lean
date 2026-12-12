# Feigenbaum–Fortnow: random self-reducibility of complete sets

Feigenbaum and Fortnow proved that a set in NP that is nonadaptively random-self-reducible lies in coNP/poly, so NP-complete sets are not nonadaptively random-self-reducible unless the polynomial hierarchy collapses to its third level.

**Theorem (Feigenbaum–Fortnow, 1993).** A set $A \subseteq \{0,1\}^*$ is nonadaptively random-self-reducible if there are polynomials $k(n)$ and $q(n)$, a polynomial-time randomized algorithm that on input $x$ of length $n$ produces queries $y_1, \ldots, y_{k(n)}$ of length $q(n)$ such that for each $i$ the distribution of $y_i$ depends only on $n$ (not on $x$), and a polynomial-time function that, from $x$, the random coins and the answers $A(y_1), \ldots, A(y_{k(n)})$, computes $A(x)$ correctly with probability at least $2/3$ for every $x$. If $A \in \mathrm{NP}$ is nonadaptively random-self-reducible, then $A \in \mathrm{coNP/poly}$. Consequently, if some $\mathrm{NP}$-complete set is nonadaptively random-self-reducible, then $\mathrm{coNP} \subseteq \mathrm{NP/poly}$ and, by Yap's theorem, $\mathrm{PH} = \Sigma_3^p$.

## Expansion

For each length $n$ and query position $i$, let $p_{n,i}$ be the probability that $y_i \in A$; this does not depend on $x$, and approximations of these numbers to polynomial precision form polynomial-size advice. To certify $x \notin A$, the verifier runs the reduction many times in parallel; the prover must supply $\mathrm{NP}$ witnesses (available since $A \in \mathrm{NP}$) for the queries claimed to be in $A$, and the verifier checks that for each position the fraction of certified queries is at least the advised $p_{n,i}$ minus a small slack. Since false membership claims cannot be certified, the prover cannot claim more members than exist, and the count check prevents it from hiding many members, so most simulations receive correct answers and compute $\bar A(x)$ correctly. This is an $\mathrm{AM}$ protocol with advice for $\bar A$, and $\mathrm{AM/poly} = \mathrm{NP/poly}$ gives $A \in \mathrm{coNP/poly}$.

Key unstated prerequisites needed before this node is ready for formalization:

- Nonadaptive random self-reductions with query distributions depending only on the input length.
- Arthur–Merlin protocols with advice and the equality $\mathrm{AM/poly} = \mathrm{NP/poly}$.
- Yap's theorem: $\mathrm{coNP} \subseteq \mathrm{NP/poly}$ implies $\mathrm{PH} = \Sigma_3^p$.

## Depends on

- [Yap's theorem: NP ⊆ coNP/poly collapses the polynomial hierarchy](../../hierarchy-theorems-and-barriers/hierarchy-collapses-and-sparse-sets/yap-np-in-conp-poly-collapses-ph.md)

## Proof depends on

- [Impagliazzo's five worlds](impagliazzo-five-worlds.md)
- [Yap's theorem: NP ⊆ coNP/poly collapses the polynomial hierarchy](../../hierarchy-theorems-and-barriers/hierarchy-collapses-and-sparse-sets/yap-np-in-conp-poly-collapses-ph.md)
- [Goldwasser-Sipser: private coins add no power to interactive proofs](../../randomized-and-quantum-complexity/goldwasser-sipser-theorem/goldwasser-sipser.md)

## Sources

- J. Feigenbaum and L. Fortnow, "Random-self-reducibility of complete sets", SIAM Journal on Computing 22(5) (1993), 994–1005, [doi:10.1137/0222061](https://doi.org/10.1137/0222061) (main theorem).
