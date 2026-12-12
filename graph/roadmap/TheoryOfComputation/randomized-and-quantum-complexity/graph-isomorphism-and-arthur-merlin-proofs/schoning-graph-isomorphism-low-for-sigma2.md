# Schöning's theorem: graph isomorphism is in the second low class

Schöning showed that graph isomorphism gives no extra power to the second level of the polynomial hierarchy, so graph isomorphism is not NP-complete unless the hierarchy collapses to that level.

**Theorem (Schöning, 1988).** Let $\mathrm{GI}$ be the set of pairs of isomorphic finite graphs. Then $\mathrm{GI} \in \mathrm{Low}_2$, that is, $\Sigma_2^{p,\mathrm{GI}} = \Sigma_2^p$. Consequently, if $\mathrm{GI}$ is $\mathrm{NP}$-complete under polynomial-time many-one reductions, then $\Sigma_2^p = \Pi_2^p$ and $\mathrm{PH} = \Sigma_2^p$.

## Expansion

Graph non-isomorphism has a constant-round Arthur–Merlin proof, so $\mathrm{GI} \in \mathrm{NP} \cap \mathrm{coAM}$. Schöning proves that every language in $\mathrm{NP} \cap \mathrm{coAM}$ is low for $\Sigma_2^p$: a $\Sigma_2^p$ machine with an oracle in $\mathrm{NP} \cap \mathrm{coAM}$ can replace each query by guessing certificates for both answers, using amplification of the Arthur–Merlin protocol and the Sipser–Gács–Lautemann style quantifier swap to absorb the random bits.

Key unstated prerequisites needed before this node is ready for formalization:

- The class $\mathrm{AM}$ and amplification of its error.
- Lowness: $\mathrm{Low}_k = \{A : \Sigma_k^{p,A} = \Sigma_k^p\}$.

## Depends on

- [Graph non-isomorphism is in AM](graph-noniso-in-am.md)

## Proof depends on

- [Graph non-isomorphism is in AM](graph-noniso-in-am.md)

## Sources

- U. Schöning, "Graph isomorphism is in the low hierarchy", Journal of Computer and System Sciences 37(3) (1988), 312–323, [doi:10.1016/0022-0000(88)90010-4](https://doi.org/10.1016/0022-0000%2888%2990010-4) (main theorem, stated in the abstract and Section 1).
