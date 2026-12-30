# First Betti number of a fibre product over a perfect group

When the quotient is perfect and the group's second rational homology maps to zero in the quotient's, the first Betti number of the fibre product is twice that of the group plus the second Betti number of the quotient.

For a group $G$ and $i \ge 0$, the $i$-th Betti number $b_i(G)$ is the dimension over $\mathbb Q$ of $H_i(G; \mathbb Q)$; for $i = 1$ this is the [first Betti number](../../../free-groups/automorphisms-of-free-groups/finite-index-subgroups-of-automorphism-groups-of/first-betti-rank.md), the rank of the abelianization. A group is perfect if it equals its [commutator subgroup](../../../commutators-and-engel-conditions/commutator-subgroup.md).

**Proposition (Bridson and Wilton).** For a [short exact sequence](../../../../Algebra/modules/exact-sequence-groups.md) $1 \to K \to \Gamma \xrightarrow{\eta} Q \to 1$ of groups with $Q$ perfect and with $\eta$ inducing the zero map $H_2(\Gamma; \mathbb Q) \to H_2(Q; \mathbb Q)$, the [fibre product](fibre-product-of-a-short-exact-sequence.md) $\Lambda \subseteq \Gamma \times \Gamma$ satisfies

$$
b_1(\Lambda) = 2 b_1(\Gamma) + b_2(Q).
$$

## Remarks

The source's claims beyond the statement above. In general, without the two hypotheses, $H_1(\Lambda; \mathbb Q)$ is the direct sum of $H_1(\Gamma; \mathbb Q)$ and the coinvariants of the action of $Q$ on $H_1(K; \mathbb Q)$ (Lemma 4.1, p. 12). Under the hypotheses above, where $b_1(\Gamma)$ can be computed but $b_2(Q)$ cannot, $b_1(\Lambda)$ cannot be computed either (p. 12).

## Depends on

- [Fibre product of a short exact sequence of groups](fibre-product-of-a-short-exact-sequence.md)
- [First Betti number of a group](../../../free-groups/automorphisms-of-free-groups/finite-index-subgroups-of-automorphism-groups-of/first-betti-rank.md)
- [Exact pair of maps and exact sequences of groups](../../../../Algebra/modules/exact-sequence-groups.md)
- [Commutator subgroup of a group](../../../commutators-and-engel-conditions/commutator-subgroup.md)

## Proof depends on

- [Five-term exact sequence in rational group homology](five-term-exact-sequence-in-rational-group-homology.md)
- [A group with a normal subgroup and a complement is a semidirect product](../../../extensions-and-cohomology/semidirect-products-and-split-extensions/a-group-with-a-normal-subgroup-and-a-complement-is-a-semidirect-product.md): the fibre product is $K \rtimes \Gamma$, which gives Lemma 4.1.

## Expansion

This node is still to be broken down. A good expansion adds pages for the first homology of a semidirect product, $H_1(K \rtimes \Gamma; \mathbb Q) \cong H_1(\Gamma; \mathbb Q) \oplus H_1(K; \mathbb Q)_\Gamma$, with $\Gamma$ acting through the conjugation action (proof of Lemma 4.1, p. 12), and for the vanishing $b_1(Q) = 0$ of a perfect group, through the first rational homology as the abelianization tensored with $\mathbb Q$ (p. 12); and links them here.

## Sources

- Martin R. Bridson and Henry Wilton, *On the difficulty of presenting finitely presentable groups*, Groups Geom. Dyn. 5 (2011), no. 2, 301–325, https://doi.org/10.4171/GGD/129 (not read; unverified); read in arXiv:1003.5117v2, whose numbering and pages are used here: Section 4, equation (2), Lemma 4.1 and Proposition 4.2 (pp. 11–12).
