# Ostrik's classification of module categories over Vec_G^omega

Equivalence classes of indecomposable finite semisimple module categories over $\mathrm{Vec}_G^\omega$ are classified by $G$-conjugacy classes of pairs $(H, \psi)$, where $H \le G$ is a subgroup on which $[\omega|_H] = 1 \in H^3(H, \mathbb{C}^\times)$ and $\psi$ is a $2$-cochain trivializing $\omega|_H$ modulo $2$-coboundaries.

Let $G$ be a finite group ($|G| \ge 1$), let $\omega \in Z^3(G, \mathbb{C}^\times)$ be a normalized $3$-cocycle, and let $\mathrm{Vec}_G^\omega$ be the corresponding [pointed fusion category](pointed-fusion-category-vec-g-omega.md).

**Theorem (Ostrik's classification of $\mathrm{Vec}_G^\omega$-module categories).**

1. Equivalence classes of indecomposable finite semisimple left [$\mathrm{Vec}_G^\omega$-module categories](module-category-over-a-fusion-category.md) are in bijection with $G$-conjugacy classes of pairs $(H, \psi)$, where $H \le G$ is a subgroup and $\psi : H \times H \to \mathbb{C}^\times$ is a normalized $2$-cochain (defined up to multiplication by a $2$-coboundary $d\beta(h_1, h_2) = \beta(h_2)\beta(h_1 h_2)^{-1}\beta(h_1)$) satisfying the module pentagon trivialization condition for all $h_1, h_2, h_3 \in H$:

$$
\omega(h_1, h_2, h_3) \, \psi(h_1, h_2 h_3) \, \psi(h_2, h_3) = \psi(h_1 h_2, h_3) \, \psi(h_1, h_2),
$$

that is, $d(\psi^{-1}) = \omega|_H$ (so $[\omega|_H] = 1$ in $H^3(H, \mathbb{C}^\times)$ is necessary and sufficient for $H$ to admit such a $\psi$, and the set of equivalence classes of $\psi$ for a fixed admissible $H$ is a torsor over $H^2(H, \mathbb{C}^\times)$).
2. Under [Ostrik's reconstruction theorem](module-internal-hom-and-ostrik-reconstruction.md), the module category $\mathcal{M}(H, \psi)$ corresponds to right modules over the twisted group algebra $\mathbb{C}_\psi[H]$ viewed as a separable algebra in $\mathrm{Vec}_G^\omega$, and its simple objects are indexed by the left coset space $G/H$ (so $\mathrm{rank}(\mathcal{M}(H, \psi)) = [G : H]$).
3. In particular, when $\omega = 1$, indecomposable $\mathrm{Vec}_G$-module categories correspond to $G$-conjugacy classes of pairs $(H, [\psi])$ with $H \le G$ and $[\psi] \in H^2(H, \mathbb{C}^\times)$; a rank-$1$ module category (fiber functor $\mathrm{Vec}_G^\omega \to \mathrm{Vec}_{\mathbb{C}}$) exists if and only if $[\omega] = 1$ in $H^3(G, \mathbb{C}^\times)$.

## Depends on

- [Semisimple module category over a fusion category](module-category-over-a-fusion-category.md)
- [Internal Hom in module categories and Ostrik's algebra reconstruction](module-internal-hom-and-ostrik-reconstruction.md)
- [Pointed fusion category Vec_G^omega from a 3-cocycle](pointed-fusion-category-vec-g-omega.md)

## Proof depends on

- [Semisimple module category over a fusion category](module-category-over-a-fusion-category.md)
- [Internal Hom in module categories and Ostrik's algebra reconstruction](module-internal-hom-and-ostrik-reconstruction.md)
- [Pointed fusion category Vec_G^omega from a 3-cocycle](pointed-fusion-category-vec-g-omega.md)

## Sources

- [V. Ostrik, *Module categories, weak Hopf algebras and modular invariants*, Transform. Groups 8 (2003), 177–206, Example 2.1 and Section 3.1](https://doi.org/10.1007/s00031-003-0515-6)
- [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and Monographs 205, AMS (2015), Example 7.4.10 and Section 9.7](https://doi.org/10.1090/surv/205)
