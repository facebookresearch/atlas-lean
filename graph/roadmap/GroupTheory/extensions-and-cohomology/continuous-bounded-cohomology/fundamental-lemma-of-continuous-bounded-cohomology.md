# Fundamental lemma of homological algebra for continuous bounded cohomology

Any bounded $G$-morphism extends, on continuous vectors and uniquely up to $G$-homotopy, from a strong resolution to a relatively injective complex, so every relatively injective strong resolution computes $H^\bullet_{\mathrm{cb}}(G; V)$.

**Theorem (Monod, 2001; Burger–Monod, 2002).** Let $G$ be a locally compact second countable Hausdorff group. For a Banach $G$-module $W$ write $\mathcal C W$ for its [continuous vectors](continuous-vectors.md), the vectors whose orbit map is norm-continuous; they form a closed $G$-submodule, which is a continuous Banach $G$-module, and every $G$-morphism maps continuous vectors to continuous vectors. A $G$-morphism is a bounded $G$-equivariant linear map.

1. Let $0 \to E \xrightarrow{\varepsilon} E^\bullet$ be a strong resolution of a Banach $G$-module $E$, let $0 \to F \xrightarrow{\varepsilon_F} F^\bullet$ be an augmented complex of Banach $G$-modules such that every $F^n$ ($n \ge 0$) is relatively injective, and let $\alpha \colon \mathcal C E \to F$ be a $G$-morphism, for instance the restriction of a $G$-morphism $E \to F$. Then there are $G$-morphisms $\alpha^n \colon \mathcal C E^n \to F^n$, $n \ge 0$, with $\alpha^0 \circ \varepsilon = \varepsilon_F \circ \alpha$ on $\mathcal C E$ and $\alpha^{n+1} \circ \delta^n = \delta_F^n \circ \alpha^n$ on $\mathcal C E^n$. Any two such families $\alpha^\bullet$, $\alpha'^\bullet$ are $G$-homotopic: there are $G$-morphisms $h^n \colon \mathcal C E^n \to F^{n-1}$, $n \ge 1$, with $\alpha^0 - \alpha'^0 = h^1 \circ \delta^0$ and $\alpha^n - \alpha'^n = \delta_F^{n-1} \circ h^n + h^{n+1} \circ \delta^n$ for $n \ge 1$. If every $E^n$ is a continuous Banach $G$-module, then $\mathcal C E^n = E^n$. The families $\alpha^\bullet$ induce continuous linear maps $H^n\bigl((E^\bullet)^G\bigr) \to H^n\bigl((F^\bullet)^G\bigr)$ in cohomology, because $G$-invariant vectors are continuous vectors. These maps depend only on $\alpha$, not on the chosen extension, and they are functorial: for relatively injective strong resolutions, the maps induced by a composite are the composites of the induced maps.
2. Consequently, for any relatively injective strong resolution $0 \to V \to V^\bullet$ of a Banach $G$-module $V$, there is a canonical topological isomorphism in every degree $n \ge 0$,

    $$
    H^n_{\mathrm{cb}}(G; V) \cong H^n\bigl((V^\bullet)^G\bigr),
    $$

    where both sides carry the quotient seminorms.

3. Moreover, if $V$ is a continuous Banach $G$-module and $0 \to V \to V^\bullet$ is any strong resolution by continuous Banach $G$-modules, there is a norm non-increasing $G$-chain map $V^\bullet \to C_{\mathrm{b}}(G^{\bullet+1}, V)$ extending $\mathrm{id}_V$. So the canonical seminorm on $H^n_{\mathrm{cb}}(G; V)$ is at most the seminorm that the isomorphism of item 2 carries over from any relatively injective strong resolution of $V$ by continuous modules.

## Remarks

- Items 1 and 2 are Proposition 1.5.2 and Corollary 1.5.3 of Burger and Monod (2002), stated there for a resolution $F^\bullet$ and, in the corollary, for a coefficient $G$-module $V$. They compute $H^\bullet_{\mathrm{cb}}(G; V)$ from the weak-$*$ measurable cochains $L^\infty_{\mathrm{w}^*}(G^{\bullet+1}, V)$. The isomorphism is induced by any $G$-morphism of complexes $\mathcal C V^\bullet \to L^\infty_{\mathrm{w}^*}(G^{\bullet+1}, V)$ that extends the inclusion $\mathcal C V \subseteq V$.
- The comparison alone does not show that the isomorphism of item 2 is isometric for the quotient seminorms (their Remark 1.5.4).

## Depends on

- [Continuous bounded cohomology of a locally compact group](continuous-bounded-cohomology-of-locally-compact-groups.md)
- [Relatively injective Banach G-module and strong resolution](relatively-injective-banach-g-module-and-strong-resolution.md)
- [Continuous Vectors](continuous-vectors.md)

## Proof depends on

- [Continuous bounded cohomology of a locally compact group](continuous-bounded-cohomology-of-locally-compact-groups.md)
- [Relatively injective Banach G-module and strong resolution](relatively-injective-banach-g-module-and-strong-resolution.md)
- [Is Admissible iff exists left Inverse](is-admissible-iff-exists-left-inverse.md), for the admissible embeddings of the quotients
- [The standard complex is a relatively injective strong resolution](standard-resolution-is-a-relatively-injective-strong-resolution.md)
- [Homotopic maps of complexes induce equal maps in homology](../../../CategoryTheory/homological-algebra/complexes-and-homology/homotopies-and-cones-of-chain-maps/homotopic-complex-maps-induce-equal-homology-maps.md), for item 2

## Expansion

First compare the statement with the cited works. Like Proposition 1.5.2 of Burger and Monod, item 1 is stated on the continuous vectors, which is all that the relative injectivity of the linked definition gives directly and all that item 2 needs; other works may state it for the whole resolution $E^\bullet$. A good expansion gives item 1, with the extension and the homotopy as separate steps, and the chain map of item 3 pages of their own.

In Burger and Monod, item 1 follows from their Lemma 1.4.5, on extending a $G$-morphism along an admissible one, and item 2 also uses $(E^\bullet)^G = (\mathcal C E^\bullet)^G$. For a coefficient $G$-module $V$, the modules $L^\infty_{\mathrm{w}^*}(G^{n+1}, V)$ are relatively injective by their Corollary 1.4.7, and they form a strong resolution by their Lemma 1.5.6, whose contracting homotopy integrates one variable against a probability measure (a Gelfand–Dunford integral). The discrete case of item 1 is Theorem 4.14 and Corollary 4.15 of Frigerio.

## Sources

- Nicolas Monod, *Continuous Bounded Cohomology of Locally Compact Groups*, Lecture Notes in Mathematics, vol. 1758, Springer (2001), [DOI 10.1007/b80626](https://doi.org/10.1007/b80626).
- Roberto Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys and Monographs, vol. 227, American Mathematical Society (2017), [DOI 10.1090/surv/227](https://doi.org/10.1090/surv/227); [arXiv:1610.08339v2](https://arxiv.org/abs/1610.08339v2), Chapter 4, Theorems 4.14 and 4.16, Corollaries 4.15 and 4.17, and Section 4.7.
- Marc Burger and Nicolas Monod, *Continuous bounded cohomology and applications to rigidity theory*, Geom. Funct. Anal. 12 (2002), 219–280, [DOI 10.1007/s00039-002-8245-9](https://doi.org/10.1007/s00039-002-8245-9); [author PDF](https://www.epfl.ch/labs/egg/wp-content/uploads/2020/06/gafa.pdf), Section 1.4 (Lemma 1.4.5, Corollary 1.4.7) and Section 1.5 (Proposition 1.5.2, Corollary 1.5.3, Remark 1.5.4, Lemma 1.5.6), pp. 236–240.
- The form of item 1 for an augmented complex $F^\bullet$ that need not be exact, and the proofs given with this page, are derived here.
