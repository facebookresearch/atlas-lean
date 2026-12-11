# Coherent 2-groups and Sinh's Postnikov 3-cocycle classification

A coherent (weak) $2$-group is a monoidal groupoid in which every object is weakly invertible; equivalence classes of coherent $2$-groups are classified by triples $(\pi_1, \pi_2, [\alpha])$ with $\pi_1$ a group, $\pi_2$ a $\pi_1$-module, and $[\alpha] \in H^3(\pi_1, \pi_2)$.

A **coherent $2$-group** (weak $2$-group, or categorical group) is a weak monoidal groupoid $(\mathcal{G}, \otimes, I, a, \ell, r)$ in which every object $x \in \mathcal{G}$ admits a weak inverse $\bar{x} \in \mathcal{G}$ equipped with evaluation and coevaluation isomorphisms satisfying the adjoint-equivalence triangle identities (equivalently, a one-object [bicategory](../../../CategoryTheory/higher-categories/development-route/bicategories-and-two-cells.md) in which every $1$-morphism is an equivalence and every $2$-morphism is invertible). Its homotopy invariants are the group $\pi_1(\mathcal{G}) = \pi_0(\mathcal{G})$ of isomorphism classes of objects under $\otimes$ and the abelian group $\pi_2(\mathcal{G}) = \operatorname{Aut}_{\mathcal{G}}(I)$ (abelian by the Eckmann–Hilton argument), equipped with the conjugation action of $\pi_1(\mathcal{G})$ on $\pi_2(\mathcal{G})$.

**Theorem (Sinh's classification of coherent $2$-groups).**

1. Every coherent $2$-group $\mathcal{G}$ is monoidally equivalent to a skeletal coherent $2$-group $\mathcal{G}(\pi_1, \pi_2, \alpha)$ with objects $\pi_1$, morphisms $\operatorname{Hom}(g, g) = \pi_2$ (and empty between distinct objects), strict tensor product on objects, and associator $a_{g_1, g_2, g_3} = \alpha(g_1, g_2, g_3) \in \pi_2$, where normalization is imposed separately: $\alpha(g_1, g_2, g_3) = 0$ if any argument is the identity. Mac Lane's pentagon axiom is equivalent to the $3$-cocycle condition $\alpha \in Z^3(\pi_1, \pi_2)$, i.e. $d\alpha = 0$ in $C^4(\pi_1, \pi_2)$:

$$
(g_1 \triangleright \alpha(g_2, g_3, g_4)) - \alpha(g_1 g_2, g_3, g_4) + \alpha(g_1, g_2 g_3, g_4) - \alpha(g_1, g_2, g_3 g_4) + \alpha(g_1, g_2, g_3) = 0.
$$

2. Two coherent $2$-groups are equivalent as coherent $2$-groups if and only if their invariants $(\pi_1, \pi_2, [\alpha])$ are isomorphic via a pair of group isomorphisms $\phi_1 : \pi_1 \xrightarrow{\sim} \pi_1'$, $\phi_2 : \pi_2 \xrightarrow{\sim} \pi_2'$ intertwining the actions and mapping $[\alpha] \in H^3(\pi_1, \pi_2)$ to $[\alpha'] \in H^3(\pi_1', \pi_2')$.
3. Every coherent $2$-group is monoidally equivalent to a [strict $2$-group](crossed-modules-and-strict-2-groups.md) (hence modeled by a crossed module), though nontrivial Postnikov class $[\alpha] \ne 0$ obstructs strictification to a skeletal strict $2$-group.

## Depends on

- [Bicategory](../../../CategoryTheory/higher-categories/development-route/bicategories-and-two-cells.md)
- [Crossed modules and equivalence with strict 2-groups](crossed-modules-and-strict-2-groups.md)

## Proof depends on

- [Bicategory](../../../CategoryTheory/higher-categories/development-route/bicategories-and-two-cells.md)
- [Crossed modules and equivalence with strict 2-groups](crossed-modules-and-strict-2-groups.md)

## Sources

- [J. C. Baez, A. D. Lauda, *Higher-dimensional algebra V: 2-groups*, Theory Appl. Categ. 12 (2004), 423–491, Section 8 and Theorem 43](https://doi.org/10.70930/tac/7lpny27k)
