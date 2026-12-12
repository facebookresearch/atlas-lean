# Vanishing of spherical vectors for ramified and supercuspidal representations of GL₂(ℚ_p)

Any irreducible ramified smooth representation of $\mathrm{GL}_2(\mathbb{Q}_p)$ (in particular every supercuspidal or Steinberg representation) has $V^K = \{0\}$, so the spherical Hecke algebra $\mathcal{H}(G, K)$ annihilates it identically and cannot separate or parametrize ramified representations.

Let $p$ be a prime, $G = \mathrm{GL}_2(\mathbb{Q}_p)$, $K = \mathrm{GL}_2(\mathbb{Z}_p)$, and let $(\pi, V)$ be an irreducible smooth complex representation of $G$. Recall that $\pi$ is **ramified** if it is not isomorphic to an unramified constituent of any unramified principal series $i_{G, B}(\chi_1 \otimes \chi_2)$ (where $\chi_1, \chi_2$ are trivial on $\mathbb{Z}_p^\times$).

**Theorem (Hypothesis-removal check for the spherical Hecke algebra).**

1. **Supercuspidal vanishing.** If $(\pi, V)$ is irreducible and supercuspidal, then $V^K = \{0\}$. More strongly, $V^I = \{0\}$ for every Iwahori subgroup $I \subset K$.
2. **Steinberg and ramified principal series vanishing.** If $(\pi, V)$ is either a twist $\mathrm{St}_2 \otimes (\chi \circ \det)$ of the Steinberg representation (for any smooth character $\chi$ of $\mathbb{Q}_p^\times$, even unramified), or an irreducible principal series $i_{G,B}(\chi_1 \otimes \chi_2)$ with at least one of $\chi_1, \chi_2$ ramified, or a one-dimensional character $\chi \circ \det$ with $\chi$ ramified, then $V^K = \{0\}$.
3. **Annihilation by $\mathcal{H}(G, K)$.** Whenever $V^K = \{0\}$, the idempotent $e_K = \mathbf{1}_K$ satisfies $\pi(e_K) = 0$ on $V$, and therefore

    $$\pi(f) = \pi(e_K * f * e_K) = \pi(e_K)\,\pi(f)\,\pi(e_K) = 0 \qquad \text{for all } f \in \mathcal{H}(G, K).$$

    In particular, both $T_p$ and $S_p$ act identically as zero on $V$, and no Satake parameter $A_p \in \widehat{T}(\mathbb{C})/W$ can be extracted from $\mathcal{H}(G, K)$.

Why the unramified hypothesis cannot be removed: the Satake bijection classifies only irreducible representations with $V^K \ne \{0\}$. By the Borel–Casselman theorem, $V^K \ne \{0\}$ implies that the Jacquet module $r_{T,G}(V)$ contains an unramified character of $T(\mathbb{Q}_p)$, which immediately rules out all supercuspidals (whose Jacquet module is $0$), all ramified principal series (whose Jacquet module characters are ramified), and the Steinberg representation: since $\mathrm{St}_2$ is the kernel of $i_{G,B}(|\cdot|_p^{1/2} \otimes |\cdot|_p^{-1/2}) \to \mathbf{1}$ and the unique $K$-fixed line maps onto $\mathbf{1}$ via $f \mapsto \int_K f(k)\,dk \ne 0$, one has $\mathrm{St}_2^K = \{0\}$ (equivalently, $\mathrm{St}_2$ is the quotient of $i_{G,B}(|\cdot|_p^{-1/2} \otimes |\cdot|_p^{1/2})$ by its spherical line $\mathbf{1}$). Classifying ramified representations therefore requires deeper congruence level subgroups $K_1(p^c)$ (conductor/newvector theory) and nontrivial inertia or monodromy operator $N \ne 0$ in the Weil–Deligne parameter.

## Depends on

- [Unramified local Euler factor and Satake parameter for GL₂(ℚ_p)](gl2-qp-unramified-euler-factor-and-satake-parameter.md), for the spherical Hecke action and Satake parameter on $V^K$
- [Borel–Casselman theorem on Iwahori-fixed vectors](../representations-of-p-adic-reductive-groups/borel-casselman-theorem.md), for the criterion that $V^K \ne 0$ forces an embedding into an unramified principal series
- [Cuspidal representations and Jacquet's embedding theorem](../representations-of-p-adic-reductive-groups/cuspidal-representations-and-jacquet-embedding.md), for vanishing of the Jacquet module of supercuspidal representations
- [Smooth and admissible representations of p-adic groups](../representations-of-p-adic-reductive-groups/smooth-representations-of-p-adic-groups.md), for smooth representations and $K$-invariants
- [Classification of irreducible smooth representations of GL₂ over a non-archimedean local field](gl2-local-classification-and-steinberg.md), for the Steinberg representation $\mathrm{St}_2$

## Proof depends on

- [Borel–Casselman theorem on Iwahori-fixed vectors](../representations-of-p-adic-reductive-groups/borel-casselman-theorem.md), for $V^K \ne 0 \implies$ embedding into an unramified principal series, ruling out supercuspidals and ramified principal series
- [Cuspidal representations and Jacquet's embedding theorem](../representations-of-p-adic-reductive-groups/cuspidal-representations-and-jacquet-embedding.md), for $r_{T,G}(\pi) = 0$ when $\pi$ is supercuspidal
- [Spherical Hecke algebra and convolution structure](spherical-hecke-algebra-and-convolution.md), for $\pi(f) = \pi(e_K)\pi(f)\pi(e_K)$ vanishing when $V^K = \{0\}$
- [Iwasawa decomposition and Haar integration for p-adic reductive groups](p-adic-iwasawa-decomposition.md), for $\dim i_{G,B}(\chi_1 \otimes \chi_2)^K \le 1$ and the quotient computation for the Steinberg representation

## Sources

- D. Bump, *Automorphic Forms and Representations*, Cambridge University Press, 1997, §4.5–§4.6 (Principal series and spherical representations of $\mathrm{GL}_2$) ([DOI](https://doi.org/10.1017/CBO9780511609572)).
- W. Casselman, "On some results of Atkin and Lehner", Math. Ann. 201 (1973), 301–314, §1, Theorem 1 ([DOI](https://doi.org/10.1007/BF01428197)).
- C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der mathematischen Wissenschaften 335, Springer, 2006, Chapter 3, §9.1–§9.11 ([DOI](https://doi.org/10.1007/3-540-31511-X)).
