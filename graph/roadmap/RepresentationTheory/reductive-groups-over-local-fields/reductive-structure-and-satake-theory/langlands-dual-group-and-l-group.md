# Langlands dual group and L-group of a reductive group

The Langlands dual group $\widehat{G}$ of a connected reductive group $G$ over a non-archimedean local field $F$ of characteristic $0$ is the complex connected reductive group with dual root datum $\Psi(G)^\vee$, and the $L$-group is the semidirect product ${}^L G = \widehat{G}(\mathbb{C}) \rtimes W_F$ formed using the pinned Galois action.

Let $G$ be a connected reductive algebraic group over a non-archimedean local field $F$ of characteristic $0$ with separable closure $F^{\mathrm{sep}}$ and absolute Galois group $\Gamma_F = \mathrm{Gal}(F^{\mathrm{sep}}/F)$. Choose a Borel pair $(B, T)$ of $G_{F^{\mathrm{sep}}}$ with based reduced root datum $\Psi_0(G) = (X^*, \Delta, X_*, \Delta^\vee)$, where $\Delta \subset \Phi(G_{F^{\mathrm{sep}}}, T)$ is the set of simple roots for $B$. Because any two Borel pairs over $F^{\mathrm{sep}}$ are conjugate by an element of $G(F^{\mathrm{sep}})$ unique modulo $T(F^{\mathrm{sep}})$, the Galois group $\Gamma_F$ acts canonically by automorphisms of the based root datum $\Psi_0(G)$, hence also on the dual based root datum $\Psi_0(G)^\vee = (X_*, \Delta^\vee, X^*, \Delta)$.

**Definition (Dual group and Langlands $L$-group).**

1. The **Langlands dual group** $\widehat{G}$ of $G$ is the split connected reductive group over $\mathbb{C}$ whose based root datum is $\Psi_0(G)^\vee$, equipped with a **pinning** (épinglage) $(\widehat{B}, \widehat{T}, \{X_{\alpha^\vee}\})$ indexed by $\alpha^\vee \in \Delta^\vee$, where each $X_{\alpha^\vee} \in \mathrm{Lie}(\widehat{G})_{\alpha^\vee}$ is a nonzero simple root vector.
2. Since the group of pinned automorphisms of $(\widehat{G}, \widehat{B}, \widehat{T}, \{X_{\alpha^\vee}\})$ is canonically isomorphic to $\mathrm{Aut}(\Psi_0(G)^\vee)$, the Galois action of $\Gamma_F$ lifts uniquely to a continuous homomorphism $\rho_G \colon \Gamma_F \to \mathrm{Aut}(\widehat{G}(\mathbb{C}))$ preserving the pinning and factoring through a finite quotient $\mathrm{Gal}(E/F)$ for a finite Galois splitting field $E/F$ of $G$.
3. Pulling back $\rho_G$ along the canonical homomorphism $W_F \to \Gamma_F$ of the Weil group $W_F$, the **Langlands $L$-group** of $G$ (in Weil form) is the semidirect product

    $${}^L G = \widehat{G}(\mathbb{C}) \rtimes W_F.$$

    When $G$ is $F$-split, the action of $W_F$ on $\widehat{G}(\mathbb{C})$ is trivial and ${}^L G = \widehat{G}(\mathbb{C}) \times W_F$.

Standard split dual pairs: $\widehat{\mathrm{GL}_n} = \mathrm{GL}_n(\mathbb{C})$, $\widehat{\mathrm{SL}_n} = \mathrm{PGL}_n(\mathbb{C})$, $\widehat{\mathrm{PGL}_n} = \mathrm{SL}_n(\mathbb{C})$, $\widehat{\mathrm{Sp}_{2n}} = \mathrm{SO}_{2n+1}(\mathbb{C})$, and $\widehat{\mathrm{SO}_{2n+1}} = \mathrm{Sp}_{2n}(\mathbb{C})$. Note that inner forms of $G$ have isomorphic based root data with the same $\Gamma_F$-action, hence share the same $L$-group ${}^L G$.

The page restricts to non-archimedean $F$ of characteristic $0$.

## Depends on

- [Chevalley–Demazure classification of split connected reductive groups by root data](root-datum-of-a-split-reductive-group.md), for root data, dual root data, and Chevalley–Demazure classification
- [Linear algebraic groups over local fields and their groups of rational points](../linear-algebraic-groups-over-local-fields.md), for connected reductive groups over local fields
- [Weil group of a p-adic field](../../../NumberTheory/algebraic-number-theory/galois-representations/l-adic-representations/weil-deligne-representations/weil-group-of-a-p-adic-field.md), for the Weil group $W_F$ and its map to $\Gamma_F$

## Proof depends on

- [Chevalley–Demazure classification of split connected reductive groups by root data](root-datum-of-a-split-reductive-group.md), for the existence of $\widehat{G}$ from $\Psi_0(G)^\vee$ and uniqueness of pinned automorphisms
- [Linear algebraic groups over local fields and their groups of rational points](../linear-algebraic-groups-over-local-fields.md), for Galois splitting over a finite separable extension $E/F$

## Sources

- A. Borel, "Automorphic L-functions", in *Automorphic Forms, Representations and L-Functions*, Proc. Sympos. Pure Math. 33, Part 2, AMS, 1979, pp. 27–61, §1–§2 ([AMS](https://www.ams.org/books/pspum/033.2/)).
- R. P. Langlands, "Problems in the theory of automorphic forms", Lecture Notes in Math. 170, Springer, 1970, §2 ([DOI](https://doi.org/10.1007/BFb0079065)).
- T. A. Springer, "Reductive groups", Proc. Sympos. Pure Math. 33, Part 1, AMS, 1979, pp. 3–27, §2 ([AMS](https://www.ams.org/books/pspum/033.1/)).
