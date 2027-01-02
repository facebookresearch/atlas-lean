# Crossed modules and equivalence with strict 2-groups

A crossed module $(H \xrightarrow{t} G, \triangleright)$ consists of a group homomorphism $t : H \to G$ and a left action of $G$ on $H$ satisfying equivariance and the Peiffer identity; the category of crossed modules is equivalent to the category of strict $2$-groups.

A **crossed module** $\mathcal{G} = (G, H, t, \triangleright)$ consists of two groups $G$ and $H$, a group homomorphism $t : H \to G$, and a group homomorphism $\triangleright : G \to \operatorname{Aut}(H)$ written $(g, h) \mapsto g \triangleright h$, satisfying for all $g \in G$ and $h, h' \in H$:

$$
t(g \triangleright h) = g \, t(h) \, g^{-1} \qquad \text{(equivariance)},
$$

$$
t(h) \triangleright h' = h \, h' \, h^{-1} \qquad \text{(Peiffer identity)}.
$$

Consequently, $\operatorname{im}(t) \trianglelefteq G$ is a normal subgroup, $\ker(t) \subseteq Z(H)$ is central in $H$, and $\triangleright$ descends to an action of $\pi_1(\mathcal{G}) = \operatorname{coker}(t) = G / \operatorname{im}(t)$ on the abelian group $\pi_2(\mathcal{G}) = \ker(t)$.

A **strict $2$-group** is a strict monoidal groupoid in which every object has a strict tensor inverse (equivalently, a group object in the category of small categories, or a one-object [strict bicategory](../../../CategoryTheory/higher-categories/development-route/bicategorical-prerequisites/strict-bicategories.md) whose $1$- and $2$-morphisms are strictly invertible).

**Theorem (Brown–Spencer equivalence).** There is an equivalence of categories between the category of crossed modules (with equivariant pairs $(f_H, f_G)$ of group homomorphisms satisfying $t' \circ f_H = f_G \circ t$) and the category of strict $2$-groups (with strict monoidal functors):

1. Given a crossed module $(G, H, t, \triangleright)$, the associated strict $2$-group has object group $G$, morphism group $H \rtimes G$ with source $s(h, g) = g$, target $t(h, g) = t(h) g$, vertical composition $(h', t(h) g) \circ (h, g) = (h' h, g)$, and horizontal (monoidal) product $(h_1, g_1) \otimes (h_2, g_2) = (h_1 (g_1 \triangleright h_2), g_1 g_2)$.
2. Conversely, every strict $2$-group yields a crossed module with $G$ its group of objects, $H$ the group of morphisms with source $1_G$, $t$ the target map, and $\triangleright$ horizontal conjugation by identity morphisms.

## Depends on

- [Strict bicategory](../../../CategoryTheory/higher-categories/development-route/bicategorical-prerequisites/strict-bicategories.md)

## Proof depends on

- [Strict bicategory](../../../CategoryTheory/higher-categories/development-route/bicategorical-prerequisites/strict-bicategories.md)

## Sources

- [J. H. C. Whitehead, *Combinatorial homotopy. II*, Bull. Amer. Math. Soc. 55 (1949), 453–496, Section 2](https://doi.org/10.1090/S0002-9904-1949-09213-3)
- [R. Brown, C. B. Spencer, *G-groupoids, crossed modules and the fundamental groupoid of a topological group*, Proc. Kon. Ned. Akad. Wet. 79 (1976), 296–302, Theorem 1](https://doi.org/10.1016/1385-7258(76)90068-8)
- [J. C. Baez, A. D. Lauda, *Higher-dimensional algebra V: 2-groups*, Theory Appl. Categ. 12 (2004), 423–491, Section 7, Proposition 32](https://doi.org/10.70930/tac/7lpny27k)
