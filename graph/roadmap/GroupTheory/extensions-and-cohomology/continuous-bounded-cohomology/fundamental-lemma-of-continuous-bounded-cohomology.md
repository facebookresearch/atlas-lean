# Fundamental lemma of homological algebra for continuous bounded cohomology

Any bounded $G$-morphism extends uniquely up to $G$-homotopy from a strong resolution to a relatively injective complex of continuous Banach $G$-modules, so every relatively injective strong resolution computes $H^\bullet_{\mathrm{cb}}(G; V)$.

**Theorem (Monod, 2001; Burger–Monod, 2002).** Let $G$ be a locally compact second countable Hausdorff group and let $E, F$ be Banach $G$-modules (with $E^\bullet$ and $F^\bullet$ consisting of Banach $G$-modules, or continuous Banach $G$-modules when comparing against $C_{\mathrm{b}}(G^{\bullet+1}, V)$).

1. Let $0 \to E \to E^\bullet$ be a strong resolution of $E$, let $0 \to F \to F^\bullet$ be an augmented complex such that every $F^n$ ($n \ge 0$) is relatively injective, and let $\alpha \colon E \to F$ be a bounded $G$-morphism. Then $\alpha$ extends to a bounded $G$-chain morphism $\alpha^\bullet \colon E^\bullet \to F^\bullet$, and any two such extensions are boundedly $G$-homotopic.
2. Consequently, for any relatively injective strong resolution $0 \to V \to V^\bullet$ of a Banach $G$-module $V$, there is a canonical topological isomorphism in every degree $n \ge 0$,

    $$
    H^n_{\mathrm{cb}}(G; V) \cong H^n\bigl((V^\bullet)^G\bigr).
    $$

3. Moreover, if $V$ is a continuous Banach $G$-module and $0 \to V \to V^\bullet$ is any strong resolution by continuous Banach $G$-modules, there is a norm non-increasing $G$-chain map $V^\bullet \to C_{\mathrm{b}}(G^{\bullet+1}, V)$ extending $\mathrm{id}_V$, so the canonical seminorm on $H^n_{\mathrm{cb}}(G; V)$ is minimal among seminorms induced by relatively injective strong resolutions of continuous modules.

## Depends on

- [Continuous bounded cohomology of a locally compact group](continuous-bounded-cohomology-of-locally-compact-groups.md)
- [Relatively injective Banach G-module and strong resolution](relatively-injective-banach-g-module-and-strong-resolution.md)

## Proof depends on

- [Continuous bounded cohomology of a locally compact group](continuous-bounded-cohomology-of-locally-compact-groups.md)
- [Relatively injective Banach G-module and strong resolution](relatively-injective-banach-g-module-and-strong-resolution.md)

## Expansion

Split out: (1) inductive extension and homotopy uniqueness via relative injectivity along the admissible embeddings produced by the contracting homotopy $k^\bullet$ (Frigerio Theorem 4.14 and Corollary 4.15; Monod LNM 1758); (2) verification that the standard continuous complex $C_{\mathrm{b}}(G^{\bullet+1}, V)$ is a relatively injective strong resolution of $V$ (using continuous bump functions / Haar integration on locally compact $G$, Monod LNM 1758); and (3) inductive construction of the norm-one $G$-chain map $\alpha^n(v)(g_0, \dots, g_n) = \alpha^{n-1}(w_0)(g_1, \dots, g_n)$ where $w_0 = g_0 \cdot k^n(g_0^{-1} \cdot v)$ using continuity of the $G$-action on each $V^n$ to ensure continuity in $(g_0, \dots, g_n)$ (discrete version in Frigerio Theorem 4.16 and Corollary 4.17).

## Sources

- Nicolas Monod, *Continuous Bounded Cohomology of Locally Compact Groups*, Lecture Notes in Mathematics, vol. 1758, Springer (2001), [DOI 10.1007/b80626](https://doi.org/10.1007/b80626).
- Roberto Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys and Monographs, vol. 227, American Mathematical Society (2017), [DOI 10.1090/surv/227](https://doi.org/10.1090/surv/227); [arXiv:1610.08339v2](https://arxiv.org/abs/1610.08339v2), Chapter 4, Theorems 4.14 and 4.16, Corollaries 4.15 and 4.17, and Section 4.7.
- Marc Burger and Nicolas Monod, *Continuous bounded cohomology and applications to rigidity theory*, Geom. Funct. Anal. 12 (2002), 219–280, [DOI 10.1007/s00039-002-8245-9](https://doi.org/10.1007/s00039-002-8245-9).
