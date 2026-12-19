# Fundamental lemma of homological algebra for continuous bounded cohomology

Any $G$-morphism $\mathcal{C}E \to F$ extends uniquely up to $G$-homotopy from a strong resolution of $E$ to a relatively injective resolution of $F$, so every relatively injective strong resolution of a coefficient $G$-module $V$ computes $H^\bullet_{\mathrm{cb}}(G; V)$ up to canonical topological isomorphism.

**Theorem (Burger–Monod, 2002).** Let $G$ be a locally compact second countable Hausdorff group (with real Banach $G$-modules).

1. (**Proposition 1.5.2**) Let $E^\bullet$ be a strong resolution of a Banach $G$-module $E$ and let $F^\bullet$ be a relatively injective resolution of a Banach $G$-module $F$. Then any $G$-morphism $\alpha \colon \mathcal{C}E \to F$ (where $\mathcal{C}E$ is the maximal continuous submodule of $E$) extends to a $G$-morphism of resolutions $\mathcal{C}E^\bullet \to F^\bullet$, unique up to $G$-homotopy, inducing functorially continuous linear maps in cohomology.
2. (**Corollary 1.5.3**) In particular, if $V$ is a coefficient $G$-module and $V^\bullet$ is any relatively injective strong resolution of $V$, then any $G$-morphism $\mathcal{C}V^\bullet \to L^\infty_{\mathrm{w}^*}(G^{\bullet+1}, V)$ extending $\mathcal{C}V \subseteq V$ induces a canonical isomorphism of topological vector spaces in every degree $n \ge 0$:

    $$
    H^n_{\mathrm{cb}}(G; V) \cong H^n\bigl((V^\bullet)^G\bigr).
    $$

    (As noted in Burger–Monod Remark 1.5.4, isometry for the quotient seminorm does not follow from this general comparison alone.)

## Depends on

- [Continuous bounded cohomology of a locally compact group](continuous-bounded-cohomology-of-locally-compact-groups.md)
- [Relatively injective Banach G-module and strong resolution](relatively-injective-banach-g-module-and-strong-resolution.md)

## Proof depends on

- [Continuous bounded cohomology of a locally compact group](continuous-bounded-cohomology-of-locally-compact-groups.md)
- [Relatively injective Banach G-module and strong resolution](relatively-injective-banach-g-module-and-strong-resolution.md)

## Expansion

Split out: (1) inductive extension and homotopy uniqueness via Lemma 1.4.5 applied to the admissible subcomplex $\mathcal{C}E^\bullet$ and the identity $(E^\bullet)^G = (\mathcal{C}E^\bullet)^G$ (Burger–Monod 2002, Proposition 1.5.2; discrete case in Frigerio Theorem 4.14 and Corollary 4.15); (2) relative injectivity of $L^\infty_{\mathrm{w}^*}(G^{n+1}, V)$ for a coefficient $G$-module $V$ via Corollary 1.4.7; and (3) strongness of the standard resolution $L^\infty_{\mathrm{w}^*}(G^{\bullet+1}, V)$ via Gelfand–Dunford integration against a probability measure (Burger–Monod 2002, Lemma 1.5.6 and Corollary 1.5.3).

## Sources

- Marc Burger and Nicolas Monod, *Continuous bounded cohomology and applications to rigidity theory*, Geom. Funct. Anal. 12 (2002), 219–280, [DOI 10.1007/s00039-002-8245-9](https://doi.org/10.1007/s00039-002-8245-9); [author PDF](https://www.epfl.ch/labs/egg/wp-content/uploads/2020/06/gafa.pdf), Section 1.4 (Lemma 1.4.5, Corollary 1.4.7) and Section 1.5 (Proposition 1.5.2, Corollary 1.5.3, Remark 1.5.4, Lemma 1.5.6), pp. 236–240.
- Roberto Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys and Monographs, vol. 227, American Mathematical Society (2017), [DOI 10.1090/surv/227](https://doi.org/10.1090/surv/227); [arXiv:1610.08339v2](https://arxiv.org/abs/1610.08339v2), Chapter 4, Theorem 4.14 and Corollary 4.15 (discrete case).
