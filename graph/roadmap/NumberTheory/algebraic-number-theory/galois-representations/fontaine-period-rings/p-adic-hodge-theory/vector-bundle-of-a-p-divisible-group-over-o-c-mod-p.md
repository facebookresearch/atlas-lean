# The vector bundle of a p-divisible group over O_C/p

Let $C$ be a complete algebraically closed nonarchimedean extension of $\mathbb Q_p$, with ring of integers $\mathcal O_C$ and tilt $C^\flat$. Let $X$ be the [Fargues–Fontaine curve](../../../../../AlgebraicGeometry/nonarchimedean-geometry/fargues-fontaine-curves/README.md) attached to $C^\flat$, with the point $\infty$ given by the untilt $C$ and the inclusion $i_\infty:\{\infty\}\to X$. For a [p-divisible group](../../../../../AlgebraicGeometry/abelian-varieties/deformations-and-p-divisible-groups/p-divisible-group.md) $G_0$ over $\mathcal O_C/p$ let $\mathcal E(G_0)$ be the vector bundle on $X$ attached to its [Dieudonné module](dieudonne-modules-over-semiperfect-rings-and-o-c-mod-p.md) over $B_{\mathrm{cris}}^+(\mathcal O_C/p)$.

The construction of $\mathcal E(G_0)$ is what the other pages use. Beyond it this page is provisional and records one goal, to be stated as a result after the comparison with the places below:

- the functor $G_0\mapsto\mathcal E(G_0)$ from $p$-divisible groups over $\mathcal O_C/p$ up to isogeny to vector bundles on $X$ is expected to be fully faithful, with the vector bundles all of whose slopes lie in $[0,1]$ as its essential image.

To be fixed by the comparison are the source category (the groups, and what up to isogeny means for the morphisms), the morphisms of vector bundles in the target, and the range and the sign convention of the slopes. All groups on this page are over $\mathcal O_C/p$.

## Depends on

- [p-divisible group](../../../../../AlgebraicGeometry/abelian-varieties/deformations-and-p-divisible-groups/p-divisible-group.md)
- [Dieudonné modules of p-divisible groups over semiperfect rings and over O_C/p](dieudonne-modules-over-semiperfect-rings-and-o-c-mod-p.md)
- [Vector bundles on the Fargues–Fontaine curve of C](vector-bundles-on-the-fargues-fontaine-curve-of-c.md), for the slopes

## Proof depends on

- [Dieudonné modules of p-divisible groups over semiperfect rings and over O_C/p](dieudonne-modules-over-semiperfect-rings-and-o-c-mod-p.md), item 1
- [Vector bundles on the Fargues–Fontaine curve of C](vector-bundles-on-the-fargues-fontaine-curve-of-c.md), item 1, for the essential image in the goal
- [Dieudonné–Manin classification of φ-modules over K_0](period-rings/dieudonne-manin-classification.md), for the slopes of isocrystals over $\bar{\mathbb F}_p$

## Expansion

- Give pages to the isotriviality of Dieudonné modules over $B_{\mathrm{cris}}^+$ ([FF12], Theorem 7.24) and the full faithfulness of their functor to vector bundles ([FF12], Theorem 7.15 with Proposition 7.17), to which Theorem 4.1.4 of Scholze–Weinstein reduces the full faithfulness and the description of the essential image. The goal above needs both.
- Goal, to be stated once compared with Theorem 5.1.4 of the first source and its proof: the isotriviality used there, with its base ($\mathcal O_C$ or $\mathcal O_C/p$), whether it holds integrally or up to isogeny, and in which sense (for example of the Dieudonné modules over $B_{\mathrm{cris}}^+$).
- Source check: the goal above at the places below, with its source category, its target morphisms and its slope range; after it the goal can be stated as a result.

## Sources

- P. Scholze and J. Weinstein, "Moduli of p-divisible groups", Cambridge J. Math. 1 (2013), 145–237, arXiv:1211.6357 (version 2): Theorem 5.1.4 with its proof citing [FF12], and Remark 5.1.5.
- L. Fargues and J.-M. Fontaine, "Courbes et fibrés vectoriels en théorie de Hodge p-adique" ([FF12] in Scholze–Weinstein; [FF19] in Bhatt–Scholze 2021), at the locators above, as cited there. Theorems 7.15, 7.24 and Proposition 7.17 of [FF12].
