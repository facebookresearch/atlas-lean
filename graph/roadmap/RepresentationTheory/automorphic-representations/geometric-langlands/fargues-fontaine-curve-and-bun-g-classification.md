# Fargues–Fontaine curve and classification of G-bundles by B(G)

Over the Fargues–Fontaine curve $X_{\mathrm{FF}}$ attached to a local field $E$ and an algebraically closed perfectoid field $C^\flat$, Fargues's theorem classifies $G$-bundles bijectively by Kottwitz's set $B(G)$, stratifying the v-stack $\mathrm{Bun}_G^{\mathrm{FF}}$ with open trivial stratum $[\ast / G(E)]$.

Let $E$ be a non-archimedean local field with finite residue field $\mathbb{F}_q$ of characteristic $p$, let $\breve{E}$ be the completion of the maximal unramified extension of $E$ with Frobenius automorphism $\sigma$, and let $C^\flat$ be an algebraically closed non-archimedean complete (perfectoid) field of characteristic $p$. Attached to $(E, C^\flat)$ is the **Fargues–Fontaine curve** $X_{\mathrm{FF}} = X_{\mathrm{FF}}(E, C^\flat)$, a one-dimensional regular Noetherian scheme (and adic space) over $E$ that behaves like a smooth projective curve of genus $0$ over an algebraically closed field (with $\mathrm{Pic}(X_{\mathrm{FF}}) \cong \mathbb{Z}$ and Harder–Narasimhan classification of vector bundles by rational slopes $\lambda \in \mathbb{Q}$).

Let $G$ be a connected reductive group over $E$. Denote by $B(G) = G(\breve{E}) / (g \sim h g \sigma(h)^{-1})$ **Kottwitz's set** of $\sigma$-conjugacy classes in $G(\breve{E})$, and for each $b \in B(G)$ let $J_b$ be the twisted inner form of a Levi subgroup of $G$ whose $E$-points are $J_b(E) = \{g \in G(\breve{E}) : g b \sigma(g)^{-1} = b\}$.

**Theorem (Fargues's classification of $G$-bundles on $X_{\mathrm{FF}}$ and Harder–Narasimhan stratification of $\mathrm{Bun}_G^{\mathrm{FF}}$).**

1. **Classification on geometric points (Fargues, 2020).** Assigning to $b \in G(\breve{E})$ the $G$-bundle $\mathcal{E}_b$ on $X_{\mathrm{FF}}$ obtained by descending the trivial bundle along $\sigma$-action $b\sigma$ induces a canonical bijection

    $$B(G) \xrightarrow{\;\sim\;} H^1_{\text{ét}}(X_{\mathrm{FF}}, G) = \bigl\{\text{isomorphism classes of } G\text{-bundles on } X_{\mathrm{FF}}\bigr\}.$$

    The **semistable** $G$-bundles correspond precisely to the subset $B(G)_{\mathrm{basic}} \subset B(G)$ of basic elements, and $\mathrm{Aut}(\mathcal{E}_b) = J_b(E)$ for basic $b$.
2. **Moduli v-stack $\mathrm{Bun}_G^{\mathrm{FF}}$ and stratification.** The moduli functor $\mathrm{Bun}_G^{\mathrm{FF}}$ of $G$-bundles on relative Fargues–Fontaine curves over perfectoid spaces in characteristic $p$ is a small v-stack whose points are canonically $\lvert \mathrm{Bun}_G^{\mathrm{FF}} \rvert \cong B(G)$ (with the opposite of Kottwitz's partial order). Its open Harder–Narasimhan strata are the classifying stacks $\mathrm{Bun}_G^b \simeq [\ast / J_b(E)]$ for $b \in B(G)_{\mathrm{basic}}$; in particular, the trivial-bundle stratum $\mathrm{Bun}_G^1 \simeq [\ast / G(E)]$ identifies the category of $\ell$-adic sheaves on $\mathrm{Bun}_G^1$ with smooth representations of $G(E)$.

## Expansion

Break into: (1) construction of the Fargues–Fontaine curve $X_{\mathrm{FF}}$ via $\mathrm{Proj} \bigoplus_{d \ge 0} B^{\varphi = \pi^d}$ and Fargues–Fontaine's classification of vector bundles on $X_{\mathrm{FF}}$ by slopes $\mathcal{O}(\lambda)$ (Astérisque 406); (2) definition of Kottwitz's set $B(G)$, the Newton map $\nu_b$, and the Kottwitz map $\kappa_G$; (3) Fargues's proof of bijectivity $B(G) \xrightarrow{\sim} H^1_{\text{ét}}(X_{\mathrm{FF}}, G)$ via Tannakian formalism and reduction to basic elements; and (4) Scholze–Weinstein's construction of the relative Fargues–Fontaine curve, the v-stack $\mathrm{Bun}_G^{\mathrm{FF}}$, and its locally closed stratification by $b \in B(G)$.

## Depends on

- [Bun G](../../../AlgebraicGeometry/nonarchimedean-geometry/fargues-fontaine-curves/moduli-of-g-bundles-on-the-fargues-fontaine-curv/bun-g.md), for the global Fargues–Fontaine bundle prestack model
- [Is VStack](../../../AlgebraicGeometry/nonarchimedean-geometry/fargues-fontaine-curves/moduli-of-g-bundles-on-the-fargues-fontaine-curv/is-vstack.md), for the v-stack property on perfectoid test spaces
- [Smooth and admissible representations of p-adic groups](../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/smooth-representations-of-p-adic-groups.md), for smooth representations of $G(E)$ realized as sheaves on $\mathrm{Bun}_G^1 \simeq [\ast / G(E)]$
- [Moduli stack Bun_G of principal G-bundles and Weil's adelic uniformization](moduli-stack-bun-g-and-adelic-uniformization.md), for the classical curve moduli stack $\mathrm{Bun}_G$ analogy

## Proof depends on

- [Bun G](../../../AlgebraicGeometry/nonarchimedean-geometry/fargues-fontaine-curves/moduli-of-g-bundles-on-the-fargues-fontaine-curv/bun-g.md), for bundle fibers on relative Fargues–Fontaine curves
- [Is VStack](../../../AlgebraicGeometry/nonarchimedean-geometry/fargues-fontaine-curves/moduli-of-g-bundles-on-the-fargues-fontaine-curv/is-vstack.md), for v-descent of $G$-torsors
- [Linear algebraic groups over local fields and their groups of rational points](../../reductive-groups-over-local-fields/linear-algebraic-groups-over-local-fields.md), for reductive groups over $E$ and their inner forms $J_b$

## Sources

- L. Fargues, "G-torseurs en théorie de Hodge p-adique", Compositio Math. 156 (2020), 2076–2110, Théorème 1.1 ([DOI](https://doi.org/10.1112/S0010437X20007332)).
- J. Anschütz, "Reductive group schemes over the Fargues–Fontaine curve", Math. Ann. 374 (2019), 1219–1260, Theorem 1.1 (equal-characteristic and general reductive $G$) ([DOI](https://doi.org/10.1007/s00208-018-1790-9)).
- L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*, Astérisque 406, Société Mathématique de France, 2018, Chapter 8, Théorème 8.2.10 ([SMF](https://smf.emath.fr/publications/courbes-et-fibres-vectoriels-en-theorie-de-hodge-p-adique)).
- L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, accepted to appear in Astérisque, Chapters III and V (moduli v-stack $\mathrm{Bun}_G^{\mathrm{FF}}$, Harder–Narasimhan stratification, and $\ell$-adic sheaves on $\mathrm{Bun}_G^1$) ([Author PDF](https://www.math.uni-bonn.de/people/scholze/Geometrization.pdf)).
