# Unramified Satake parameters and local Langlands L-factors for split reductive groups

For a split connected reductive group $G$ over a non-archimedean local field $F$ with hyperspecial maximal compact $K$, the Satake isomorphism identifies characters of $\mathcal{H}(G, K)$ with semisimple conjugacy classes $A_\pi$ in $\widehat{G}(\mathbb{C})$, defining unramified local Langlands $L$-factors.

Let $F$ be a non-archimedean local field with ring of integers $\mathcal{O}_F$ and uniformizer $\varpi$, and let $\mathbf{G}$ be a split connected reductive group over $F$ with reductive $\mathcal{O}_F$-model $\mathcal{G}$, split maximal torus $T$, Borel subgroup $B = TU$, Weyl group $W = N_G(T)/T$, and hyperspecial maximal compact open subgroup $K = \mathcal{G}(\mathcal{O}_F)$. Assume that $T \subset B$ is the generic fibre of a pair $\mathcal{T} \subset \mathcal{B}$ over $\mathcal{O}_F$, where $\mathcal{B}$ is a Borel subgroup scheme of $\mathcal{G}$ and $\mathcal{T}$ is a split maximal torus of $\mathcal{B}$. Normalize Haar measures so that $\mathrm{vol}(K) = 1$, $\mathrm{vol}(T(F) \cap K) = 1$, and $\mathrm{vol}(U(F) \cap K) = 1$.

Identify $T(F)/(T(F) \cap K) \cong X_*(T)$ via $\mu \mapsto \mu(\varpi) (T(F) \cap K)$, so that the spherical Hecke algebra of the torus is $\mathcal{H}(T(F), T(F) \cap K) \cong \mathbb{C}[X_*(T)]$. Because $X_*(T) = X^*(\widehat{T})$ is the character lattice of the dual maximal torus $\widehat{T}(\mathbb{C}) \subset \widehat{G}(\mathbb{C})$, we have canonical $\mathbb{C}$-algebra isomorphisms $\mathbb{C}[X_*(T)]^W \cong \mathbb{C}[\widehat{T}(\mathbb{C})]^W$ and $\mathbb{C}[\widehat{G}(\mathbb{C})]^{\widehat{G}}$.

Taking the Satake algebra isomorphism $\mathcal{S}$ from $\mathcal{H}(G(F), K)$ onto $\mathbb{C}[X_*(T)]^W$ from the Cartan–Satake theorem, we obtain the explicit spectral classification of unramified representations via the dual group $\widehat{G}(\mathbb{C})$.

**Theorem (Unramified Satake parameters and local Langlands $L$-factors).**

1. **Eigenvalues on unramified principal series.** For an unramified character $\chi \colon T(F)/(T(F) \cap K) \to \mathbb{C}^\times$, corresponding to a point $s_\chi \in \widehat{T}(\mathbb{C})$ via $\chi(\mu(\varpi)) = \mu(s_\chi)$ for $\mu \in X_*(T)$, the normalized parabolically induced representation $i_{G, T}(\chi)$ has a one-dimensional $K$-fixed subspace spanned by the spherical vector $\varphi^\circ(tuk) = \delta_B(t)^{1/2}\chi(t)$, on which every $f \in \mathcal{H}(G(F), K)$ acts by the scalar

    $$\pi(f)\varphi^\circ = (\mathcal{S} f)(s_\chi)\,\varphi^\circ.$$

2. **Unramified Satake parameters.** Every irreducible smooth representation $\pi$ of $G(F)$ with $V^K \ne \{0\}$ satisfies $\dim V^K = 1$, is the unique unramified subquotient of $i_{G,T}(\chi)$ for a unique $W$-orbit of unramified characters $\chi$, and corresponds bijectively to the semisimple conjugacy class $A_\pi \in \widehat{T}(\mathbb{C})/W$ in $\widehat{G}(\mathbb{C})_{\mathrm{ss}}$ (its **Satake parameter**).
3. **Unramified local Langlands $L$-factor.** For any finite-dimensional algebraic representation $r \colon \widehat{G}(\mathbb{C}) \to \mathrm{GL}_m(\mathbb{C})$ and every $s \in \mathbb{C}$ away from the poles where $q^s$ is an eigenvalue of $r(A_\pi)$, the unramified local Langlands $L$-factor is

    $$L(s, \pi, r) = \det\bigl(I_m - q^{-s}\,r(A_\pi)\bigr)^{-1}.$$

Boundary conditions: the dual-torus parametrization requires $G$ split with hyperspecial $K$; the Satake parameter $A_\pi$ is defined only for unramified representations ($V^K \ne \{0\}$).

## Depends on

- [Spherical Hecke algebra and convolution structure](spherical-hecke-algebra-and-convolution.md), for the spherical Hecke algebra $\mathcal{H}(G(F), K)$ and its action on $V^K$
- [Iwasawa decomposition and Haar integration for p-adic reductive groups](p-adic-iwasawa-decomposition.md), for $G(F) = T(F)U(F)K$ and the Haar integration formula $dg = dt\,du\,dk$
- [Langlands dual group and L-group of a reductive group](langlands-dual-group-and-l-group.md), for the dual group $\widehat{G}(\mathbb{C})$ and dual torus $\widehat{T}(\mathbb{C})$
- [Cartan decomposition and Satake isomorphism for special maximal compact subgroups](../representations-of-p-adic-reductive-groups/cartan-decomposition-and-satake-isomorphism.md), for the Cartan decomposition $K \backslash G(F) / K \cong X_*(T)^+$
- [Parabolic induction and Jacquet functors](../representations-of-p-adic-reductive-groups/parabolic-induction-and-jacquet-functors.md), for normalized parabolic induction $i_{G, T}(\chi)$ and the modulus character $\delta_B$

## Proof depends on

- [Iwasawa decomposition and Haar integration for p-adic reductive groups](p-adic-iwasawa-decomposition.md), for computing $(\pi(f)\varphi^\circ)(1) = \int_T \chi(t)(\mathcal{S}f)(t)\,dt$ and showing $\mathcal{S}$ is an algebra homomorphism
- [Cartan decomposition and Satake isomorphism for special maximal compact subgroups](../representations-of-p-adic-reductive-groups/cartan-decomposition-and-satake-isomorphism.md), for the Satake isomorphism $\mathcal{S}$ onto $\mathbb{C}[X_*(T)]^W$
- [Borel–Casselman theorem on Iwahori-fixed vectors](../representations-of-p-adic-reductive-groups/borel-casselman-theorem.md), for embedding every irreducible unramified representation into an unramified principal series
- [Hecke-algebra corners of smooth representations and independence of their characters](../representations-of-p-adic-reductive-groups/hecke-algebra-corners-and-character-independence.md), for the bijection between irreducible unramified representations and characters of $\mathcal{H}(G(F), K)$

## Sources

- I. Satake, "Theory of spherical functions on reductive algebraic groups over p-adic fields", Publ. Math. IHÉS 18 (1963), 5–69, §6.2, Theorem 3, p. 29, and Theorem 2, p. 27, for the bijection ([Numdam](https://www.numdam.org/item/PMIHES_1963__18__5_0/)).
- B. H. Gross, "On the Satake isomorphism", in *Galois Representations in Arithmetic Algebraic Geometry*, LMS Lecture Note Ser. 254, Cambridge University Press, 1998, pp. 223–237 ([DOI](https://doi.org/10.1017/CBO9780511662010.006)); in the [author's version](https://abel.math.harvard.edu/~gross/preprints/sat.pdf), Proposition 3.6, Proposition 6.4 and (6.5).
- P. Cartier, "Representations of p-adic groups: a survey", Proc. Sympos. Pure Math. 33, Part 1, AMS, 1979, §4.2, Theorem 4.1 ([AMS](https://www.ams.org/books/pspum/033.1/)).
