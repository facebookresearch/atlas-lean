# Presentation of a semidirect product by the integers

A presentation of a group, together with words for the images of its generators under an automorphism, gives a presentation of the semidirect product of the group by the integers acting through that automorphism.

Let $H$ be a group given by a [presentation](../../finite-generation-and-presentation/generators-and-relations/presented-group.md) $\langle X \mid R \rangle$, let $\alpha$ be an [automorphism](../../../automorphisms/inner-automorphisms-and-characteristic-subgroups/automorphism-group.md) of $H$, and for each $x \in X$ fix a word $w_x$ in the letters $X^{\pm 1}$ whose image in $H$ is $\alpha(x)$. Write $H \rtimes_\alpha \mathbb Z$ for the [semidirect product](../../../extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md) $H \rtimes_\varphi \mathbb Z$, where $\mathbb Z$ is the additive group and $\varphi(n) = \alpha^n$ for $n \in \mathbb Z$, and let $t$ be a letter not in $X$.

**Lemma.** The group $H \rtimes_\alpha \mathbb Z$ is presented by the generators $X \cup \{t\}$ and the relators $R$ together with $t x t^{-1} w_x^{-1}$ for $x \in X$: there is an isomorphism

$$
\big\langle X, t \ \big|\ R,\ t x t^{-1} = w_x \ (x \in X) \big\rangle \longrightarrow H \rtimes_\alpha \mathbb Z
$$

sending each $x \in X$ to $(x, 0)$ and $t$ to $(1, 1)$.

## Remarks

The source's claims beyond the statement above. The presentation is finite exactly when $\langle X \mid R \rangle$ is, so a group has a finite presentation of this form exactly when it is [fp-by-$\mathbb Z$](p-by-z-groups.md) (the remark after equation (5), p. 5).

## Depends on

- [Group given by generators and relations](../../finite-generation-and-presentation/generators-and-relations/presented-group.md)
- [Automorphism group](../../../automorphisms/inner-automorphisms-and-characteristic-subgroups/automorphism-group.md)
- [Semidirect product of groups](../../../extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md)

## Proof depends on

Dependencies not recorded.

## Expansion

This node is still to be broken down. Its proof is not in the source read here, which says that the presentation follows easily from its description of the multiplication in the semidirect product, without giving the argument (Section 3, p. 5). A good expansion proves the statement and links the pages its proof uses.

## Sources

- B. Cavallo, J. Delgado, D. Kahrobaei and E. Ventura, "Algorithmic recognition of infinite cyclic extensions", Journal of Pure and Applied Algebra 221 (2017), no. 9, 2157–2179, https://doi.org/10.1016/j.jpaa.2016.10.008 (not read; unverified); read in arXiv:1509.05879v2, whose numbering and pages are used here: Section 3, the semidirect product of a group by $\mathbb Z$ (equation (1), p. 4), the description of its multiplication in equations (3) and (4) and the presentation (5) with the remark after it (p. 5).
