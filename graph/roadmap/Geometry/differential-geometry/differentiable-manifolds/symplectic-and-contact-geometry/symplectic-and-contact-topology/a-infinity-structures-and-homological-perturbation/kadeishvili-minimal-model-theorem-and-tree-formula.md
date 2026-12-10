# Kadeishvili's minimal-model theorem and the tree formula

Over a field, every $A_\infty$-algebra or $A_\infty$-category is $A_\infty$-quasi-isomorphic to a minimal $A_\infty$-structure on its cohomology with vanishing differential, computed explicitly by planar tree sums and unique up to $A_\infty$-isomorphism.

Let $\mathbb K$ be a field and let $(A, \{\mu^d\}_{d \ge 1})$ be an $A_\infty$-algebra (or $A_\infty$-category $\mathcal A$) over $\mathbb K$. Let $H^*(A) = H^*(A, \mu^1)$ denote its cohomology graded vector space.

1. **Existence of a minimal model:** There exists an $A_\infty$-algebra structure $\{m^d\}_{d \ge 1}$ on $H^*(A)$ that is **minimal** ($m^1 = 0$) and has $m^2$ equal to the induced cohomology product of $\mu^2$, together with an $A_\infty$-quasi-isomorphism $f = \{f^d\}_{d \ge 1} : (H^*(A), \{m^d\}) \to (A, \{\mu^d\})$ whose linear part $f^1 : H^*(A) \to A$ induces the identity on cohomology.

2. **Explicit tree formula:** Choosing a vector-space decomposition $A = \ker(\mu^1) \oplus C$ and $\ker(\mu^1) = \operatorname{im}(\mu^1) \oplus H$ (which always exists over a field $\mathbb K$) produces a strong deformation retract $(i, p, h)$ with $p \circ i = \mathrm{id}_{H^*(A)}$, $\mathrm{id}_A - i \circ p = \mu^1 h + h \mu^1$, and side conditions $h^2 = 0$, $h \circ i = 0$, $p \circ h = 0$. The homological perturbation lemma yields $m^d$ for $d \ge 2$ as the signed sum over planar rooted trees with $d$ leaves; when $A$ is a dg-algebra, $m^d$ sums over the $C_{d-1}$ planar binary rooted trees with $d$ leaves, inserting $\mu^2$ at each internal vertex and $h$ on each internal edge.

3. **Uniqueness and formality:** The minimal model $(H^*(A), \{m^d\})$ is unique up to (non-strict) $A_\infty$-isomorphism whose linear part is the identity. The $A_\infty$-algebra $A$ is **formal** if and only if its minimal model is $A_\infty$-isomorphic to $(H^*(A), m^1 = 0, m^2, m^{\ge 3} = 0)$.

## Depends on

- [Homological perturbation lemma for $A_\infty$-algebras](homological-perturbation-lemma-for-a-infinity-algebras.md)
- [$A_\infty$-categories and the cohomological category](a-infinity-category-and-cohomological-category.md)

## Proof depends on

- [Homological perturbation lemma for $A_\infty$-algebras](homological-perturbation-lemma-for-a-infinity-algebras.md)
- [$A_\infty$-functors and quasi-equivalences](a-infinity-functors-and-quasi-equivalences.md)

## Sources

- T. V. Kadeishvili, *On the homology theory of fibre spaces*, Russian Math. Surveys 35 (1980), no. 3, 231–238, Theorem 1, [doi:10.1070/rm1980v035n03abeh001842](https://doi.org/10.1070/rm1980v035n03abeh001842).
- B. Keller, *Introduction to $A$-infinity algebras and modules*, Homology Homotopy Appl. 3 (2001), 1–35, §3.3 (Theorem of Kadeishvili), [doi:10.4310/hha.2001.v3.n1.a1](https://doi.org/10.4310/hha.2001.v3.n1.a1).
- M. Kontsevich and Y. Soibelman, *Homological mirror symmetry and torus fibrations*, World Scientific, 2001, 203–263, §6.4 (Tree formula), [doi:10.1142/9789812799821_0007](https://doi.org/10.1142/9789812799821_0007).
