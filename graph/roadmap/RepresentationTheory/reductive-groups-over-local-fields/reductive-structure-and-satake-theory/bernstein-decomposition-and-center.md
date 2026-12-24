# Bernstein decomposition and Bernstein center of a p-adic reductive group

The abelian category $\mathcal{M}(G)$ of smooth complex representations of a $p$-adic reductive group decomposes as a direct product of indecomposable blocks $\mathcal{M}(G)_{\mathfrak{s}}$ indexed by inertial equivalence classes of supercuspidal pairs, with center $\mathfrak{Z}(G)$ equal to regular functions on the cuspidal support variety.

Let $F$ be a non-archimedean local field and $G = \mathbf{G}(F)$ the group of $F$-points of a connected reductive group $\mathbf{G}$ over $F$. Denote by $\mathcal{M}(G)$ the abelian category of smooth complex representations of $G$. A **cuspidal pair** is a pair $(M, \sigma)$ where $M \subset G$ is a Levi subgroup of a parabolic subgroup of $G$ and $\sigma$ is an irreducible supercuspidal representation of $M$. Two cuspidal pairs $(M_1, \sigma_1)$ and $(M_2, \sigma_2)$ are **inertially equivalent** if there exist $g \in G$ and an unramified character $\chi \in \Psi(M_2)$ (trivial on all compact subgroups of $M_2$) such that $g M_1 g^{-1} = M_2$ and ${}^g \sigma_1 \cong \sigma_2 \otimes \chi$. Let $\mathfrak{B}(G)$ be the set of inertial equivalence classes $\mathfrak{s} = [M, \sigma]_G$.

For each $\mathfrak{s} \in \mathfrak{B}(G)$, let $\mathcal{M}(G)_{\mathfrak{s}}$ be the full subcategory of $\mathcal{M}(G)$ consisting of smooth representations every irreducible subquotient of which has cuspidal support belonging to $\mathfrak{s}$.

**Theorem (Bernstein decomposition and center).**

1. **Block decomposition.** The category $\mathcal{M}(G)$ decomposes as a direct product of abelian subcategories

    $$\mathcal{M}(G) = \prod_{\mathfrak{s} \in \mathfrak{B}(G)} \mathcal{M}(G)_{\mathfrak{s}}.$$

    Equivalently, every smooth representation $V \in \mathcal{M}(G)$ splits canonically as $V = \bigoplus_{\mathfrak{s} \in \mathfrak{B}(G)} V_{\mathfrak{s}}$ with $V_{\mathfrak{s}} \in \mathcal{M}(G)_{\mathfrak{s}}$, and $\mathrm{Hom}_G(V_{\mathfrak{s}}, W_{\mathfrak{t}}) = 0$ for $\mathfrak{s} \ne \mathfrak{t}$.
2. **Bernstein center.** Let $\mathfrak{Z}(G) = \mathrm{End}(\mathrm{Id}_{\mathcal{M}(G)})$ be the center of the category $\mathcal{M}(G)$. Then $\mathfrak{Z}(G)$ decomposes as $\prod_{\mathfrak{s}} \mathfrak{Z}(G)_{\mathfrak{s}}$ over $\mathfrak{s} \in \mathfrak{B}(G)$, and each component $\mathfrak{Z}(G)_{\mathfrak{s}}$ is canonically isomorphic to the ring $\mathbb{C}[\Omega_{\mathfrak{s}}]$ of regular functions on the complex affine algebraic variety $\Omega_{\mathfrak{s}} = \Theta_{\mathfrak{s}} / W_{\mathfrak{s}}$ of $G$-conjugacy classes of cuspidal supports in the inertial class $\mathfrak{s}$ (where $\Theta_{\mathfrak{s}}$ is a complex algebraic torus and $W_{\mathfrak{s}}$ is a finite stabilizer group).
3. **Unramified block and Satake isomorphism.** For $G$ split with hyperspecial $K$ and the unramified inertial class $\mathfrak{s}_0 = [T, 1]_G$, the variety $\Omega_{\mathfrak{s}_0}$ is $\widehat{T}(\mathbb{C})/W$, so $\mathfrak{Z}(G)_{\mathfrak{s}_0}$ is isomorphic to $\mathbb{C}[\widehat{T}(\mathbb{C})]^W$ and $\mathcal{H}(G, K)$.

## Expansion

1. Identify the points of the [cuspidal support variety](cuspidal-support-variety.md) constructed from the [unramified character torus](unramified-character-torus.md) with the $G$-conjugacy classes of cuspidal pairs in $\mathfrak{s}$.
2. Prove that the [compactly induced Levi input](compactly-induced-levi-input.md) $\mathcal P_\sigma$, also described by its [tensor model](levi-input-tensor-model.md), is finitely generated as an $M$-representation. The linked induction lemma transfers finite generation to the Bernstein progenerator $\Pi_{\mathfrak{s}}$ under second adjointness. Prove that the induced object belongs to $\mathcal{M}(G)_{\mathfrak{s}}$ and is a projective generator there.
3. Prove Bernstein’s second adjointness in the full setting of the theorem: normalized parabolic induction along $P$ is left adjoint to the normalized Jacquet functor for the opposite parabolic with the same Levi factor.
4. Prove orthogonality of distinct inertial blocks and the canonical splitting of every smooth representation, yielding the product decomposition into indecomposable blocks.
5. Use essentially invariant distributions on $G$ to identify the center $\mathfrak{Z}(G)_{\mathfrak{s}}$ of each block with $\mathbb C[\Omega_{\mathfrak{s}}]$.

## Depends on

- [Unramified character torus of a Levi subgroup](unramified-character-torus.md), for $\Psi(M)$
- [Cuspidal support variety of an inertial class](cuspidal-support-variety.md), for $\Theta_{\mathfrak{s}}$, $W_{\mathfrak{s}}$ and $\Omega_{\mathfrak{s}}$
- [Smooth and admissible representations of p-adic groups](../representations-of-p-adic-reductive-groups/smooth-representations-of-p-adic-groups.md), for the abelian category $\mathcal{M}(G)$ of smooth representations
- [Cuspidal representations and Jacquet's embedding theorem](../representations-of-p-adic-reductive-groups/cuspidal-representations-and-jacquet-embedding.md), for supercuspidal representations
- [Uniqueness of cuspidal support](../representations-of-p-adic-reductive-groups/uniqueness-of-cuspidal-support.md), for uniqueness of cuspidal support
- [Parabolic induction and Jacquet functors](../representations-of-p-adic-reductive-groups/parabolic-induction-and-jacquet-functors.md), for parabolic induction and Jacquet functors

## Proof depends on

- [Compactly induced Levi input for a Bernstein block](compactly-induced-levi-input.md)
- [Tensor model of the compactly induced Levi representation](levi-input-tensor-model.md)
- [Uniqueness of cuspidal support](../representations-of-p-adic-reductive-groups/uniqueness-of-cuspidal-support.md), for the cuspidal support partition of irreducible objects
- [Cuspidal representations and Jacquet's embedding theorem](../representations-of-p-adic-reductive-groups/cuspidal-representations-and-jacquet-embedding.md), for projective/injective properties of compactly supported matrix coefficients of supercuspidals
- [Parabolic induction and Jacquet functors](../representations-of-p-adic-reductive-groups/parabolic-induction-and-jacquet-functors.md), for adjointness between parabolic induction and Jacquet functors
- [Hecke-algebra corners of smooth representations and independence of their characters](../representations-of-p-adic-reductive-groups/hecke-algebra-corners-and-character-independence.md), for realizing $\mathfrak{Z}(G)$ as essentially invariant distributions acting on Hecke corners
- [Parabolic induction preserves finite generation under second adjointness](finite-generation-of-parabolic-induction.md)

## Sources

- J. N. Bernstein (rédigé par P. Deligne), "Le 'centre' de Bernstein", in *Représentations des groupes réductifs sur un corps local*, Travaux en Cours, Hermann, Paris, 1984, pp. 1–32, Proposition 2.10 and Théorème 2.13.
- J.-F. Dat, "Finitude pour les représentations lisses de groupes p-adiques", J. Inst. Math. Jussieu 8 (2009), 261–333, §1–§2.
- C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der mathematischen Wissenschaften 335, Springer, 2006, Chapter 1, §1.3 ([DOI](https://doi.org/10.1007/3-540-31511-X)).
