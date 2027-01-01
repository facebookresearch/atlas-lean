# Fargues–Fontaine curve and classification of G-bundles by B(G)

Over the Fargues–Fontaine curve $X_{\mathrm{FF}}$ attached to a local field $E$ and an algebraically closed perfectoid field $C^\flat$, Fargues's theorem classifies $G$-bundles bijectively by Kottwitz's set $B(G)$, stratifying the v-stack $\mathrm{Bun}_G^{\mathrm{FF}}$ with open trivial stratum $[\ast / G(E)]$.

Let $E$ be a non-archimedean local field with finite residue field $\mathbb{F}_q$ of characteristic $p$, let $\breve{E}$ be the completion of the maximal unramified extension of $E$ with Frobenius automorphism $\sigma$, and let $C^\flat$ be an algebraically closed non-archimedean complete (perfectoid) field of characteristic $p$. Attached to $(E, C^\flat)$ is the **Fargues–Fontaine curve** $X_{\mathrm{FF}} = X_{\mathrm{FF}}(E, C^\flat)$, a one-dimensional regular Noetherian scheme (and adic space) over $E$ that behaves like a smooth projective curve of genus $0$ over an algebraically closed field (with $\mathrm{Pic}(X_{\mathrm{FF}}) \cong \mathbb{Z}$ and Harder–Narasimhan classification of vector bundles by rational slopes $\lambda \in \mathbb{Q}$).

Let $G$ be a connected reductive group over $E$. Denote by $B(G) = G(\breve{E}) / (g \sim h g \sigma(h)^{-1})$ **Kottwitz's set** of $\sigma$-conjugacy classes in $G(\breve{E})$, and for each $b \in B(G)$ let $J_b$ be the $\sigma$-centralizer of a representative of $b$, whose $E$-points are $J_b(E) = \{g \in G(\breve{E}) : g b \sigma(g)^{-1} = b\}$.

**Theorem (Fargues's classification of $G$-bundles on $X_{\mathrm{FF}}$ and Harder–Narasimhan stratification of $\mathrm{Bun}_G^{\mathrm{FF}}$).**

1. **Classification on geometric points (Fargues, 2020).** Assigning to $b \in G(\breve{E})$ the $G$-bundle $\mathcal{E}_b$ on $X_{\mathrm{FF}}$ obtained by descending the trivial bundle along $\sigma$-action $b\sigma$ induces a canonical bijection

    $$B(G) \xrightarrow{\;\sim\;} H^1_{\text{ét}}(X_{\mathrm{FF}}, G) = \bigl\{\text{isomorphism classes of } G\text{-bundles on } X_{\mathrm{FF}}\bigr\}.$$

    The **semistable** $G$-bundles correspond precisely to the subset $B(G)_{\mathrm{basic}} \subset B(G)$ of basic elements, and $\mathrm{Aut}(\mathcal{E}_b) = J_b(E)$ for basic $b$.
2. **Moduli v-stack $\mathrm{Bun}_G^{\mathrm{FF}}$ and stratification.** The moduli functor $\mathrm{Bun}_G^{\mathrm{FF}}$ of $G$-bundles on relative Fargues–Fontaine curves over perfectoid spaces in characteristic $p$ is a small v-stack whose points are canonically $\lvert \mathrm{Bun}_G^{\mathrm{FF}} \rvert \cong B(G)$ (with the opposite of Kottwitz's partial order). Its open Harder–Narasimhan strata are the classifying stacks $\mathrm{Bun}_G^b \simeq [\ast / J_b(E)]$ for $b \in B(G)_{\mathrm{basic}}$; in particular, the trivial-bundle stratum $\mathrm{Bun}_G^1 \simeq [\ast / G(E)]$ identifies the category of $\ell$-adic sheaves on $\mathrm{Bun}_G^1$ with smooth representations of $G(E)$.

## Expansion

1. The Frobenius-graded Proj construction and the rational-slope bundles are specified. Complete the slope classification: prove stability of the slope bundles, decomposition of every vector bundle into them, and the single-slope assertion for semistable bundles. Account for the cohomology, ampleness, Harder–Narasimhan filtration, and descent inputs. In particular, isolate Lemma II.2.15: for an integer $n\geq 1$, an extension of $\mathcal O_{X_C}(1/n)$ by $\mathcal O_{X_C}(-1)$ acquires a nonzero global section after isometrically extending $C$ to a complete algebraically closed nonarchimedean field over $\mathbb F_q$. Its proof uses the [two-term Banach–Colmez functor](ff-banach-colmez-two-term-complex.md) and requires the geometry of the positive space, the presentation of the negative space as an affine-line diamond modulo translations by $E$, the behavior of nonclassical points under base change, and the rigidity of $E$-linear endomorphisms of the affine-line diamond.
2. Define Kottwitz's set $B(G)$ as the set of Frobenius-conjugacy classes and construct both the Newton invariant $\nu_b$ and the Kottwitz map $\kappa_G$.
3. Give the Tannakian construction of $b\mapsto\mathcal E_b$ and prove that it induces the bijection $B(G)\simeq H^1_{\mathrm{ét}}(X_{\mathrm{FF}},G)$, including the reduction to basic classes, the identification of the semistable bundles, and the basic-case automorphism groups.
4. Use the relative adic curve and its base-change maps to relate the moduli of torsors on these curves to the existing bundle prestack and v-stack models. Establish the description of the underlying topological space, the locally closed stratification indexed by $b\in B(G)$, the classifying-stack description on the basic locus, and the sheaf interpretation on the trivial stratum.

## Depends on


- [Bun G](../../../AlgebraicGeometry/nonarchimedean-geometry/fargues-fontaine-curves/global-ffcurve-models/bun-g.md), for the global Fargues–Fontaine bundle prestack model
- [Is VStack](../../../AlgebraicGeometry/nonarchimedean-geometry/fargues-fontaine-curves/global-ffcurve-models/is-vstack.md), for the v-stack property on perfectoid test spaces
- [Smooth and admissible representations of p-adic groups](../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/smooth-representations-of-p-adic-groups.md), for smooth representations of $G(E)$ realized as sheaves on $\mathrm{Bun}_G^1 \simeq [\ast / G(E)]$
- [Moduli stack Bun_G of principal G-bundles and Weil's adelic uniformization](moduli-stack-bun-g-and-adelic-uniformization.md), for the classical curve moduli stack $\mathrm{Bun}_G$ analogy
- [The relative adic Fargues–Fontaine curve](ff-relative-adic-curve.md)
- [The algebraic Fargues–Fontaine curve as a Frobenius Proj](ff-algebraic-curve-proj.md)
- [Rational-slope bundles on the Fargues–Fontaine curve](ff-rational-slope-bundles.md)

## Proof depends on


- [Bun G](../../../AlgebraicGeometry/nonarchimedean-geometry/fargues-fontaine-curves/global-ffcurve-models/bun-g.md), for bundle fibers on relative Fargues–Fontaine curves
- [Is VStack](../../../AlgebraicGeometry/nonarchimedean-geometry/fargues-fontaine-curves/global-ffcurve-models/is-vstack.md), for v-descent of $G$-torsors
- [Linear algebraic groups over local fields and their groups of rational points](../../reductive-groups-over-local-fields/linear-algebraic-groups-over-local-fields.md), for reductive groups over $E$ and the groups $J_b$, which are inner forms of $G$ for basic $b$
- [Banach–Colmez functor of a two-term complex](ff-banach-colmez-two-term-complex.md)

## Sources


- L. Fargues, "G-torseurs en théorie de Hodge p-adique", Compositio Math. 156 (2020), 2076–2110, Théorème 1.1 ([DOI](https://doi.org/10.1112/S0010437X20007332)).
- J. Anschütz, "Reductive group schemes over the Fargues–Fontaine curve", Math. Ann. 374 (2019), 1219–1260, Theorem 1.1 (equal-characteristic and general reductive $G$) ([DOI](https://doi.org/10.1007/s00208-018-1790-9)).
- L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*, Astérisque 406, Société Mathématique de France, 2018, Chapter 8, Théorème 8.2.10 ([SMF](https://smf.emath.fr/publications/courbes-et-fibres-vectoriels-en-theorie-de-hodge-p-adique)).
- L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, accepted to appear in Astérisque, Chapters III and V (moduli v-stack $\mathrm{Bun}_G^{\mathrm{FF}}$, Harder–Narasimhan stratification, and $\ell$-adic sheaves on $\mathrm{Bun}_G^1$) ([Author PDF](https://www.math.uni-bonn.de/people/scholze/Geometrization.pdf)).
- L. Fargues and P. Scholze, Geometrization of the local Langlands correspondence, Astérisque (accepted author manuscript), https://www.math.uni-bonn.de/people/scholze/Geometrization.pdf (SHA-256 prefix 8dabdebb91e8d81e), Chapter II, p. 47, and §II.2, pp. 59 and 69–73.

