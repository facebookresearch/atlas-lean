# Burger-Monod computation of continuous bounded cohomology via amenable spaces

For any lcsc group $G$, Zimmer-amenable Lebesgue $G$-space $(S, \nu)$, and coefficient $G$-module $V$, $H^n_{\mathrm{cb}}(G; V)$ is isometrically isomorphic to the cohomology of the $G$-invariant alternating weak-star bounded cochains $L^\infty_{\mathrm{w}^*,\mathrm{alt}}(S^{\bullet+1}; V)^G$.

**Theorem (Burger–Monod, 2002; Monod, 2001).** Let $G$ be a locally compact second countable group, let $(S, \nu)$ be a Zimmer-amenable Lebesgue $G$-space, and let $V$ be a coefficient $G$-module. Then for every integer $n \ge 0$, the cohomology of the complex of $G$-invariant weak-$*$ measurable bounded cochains $L^\infty_{\mathrm{w}^*}(S^{\bullet+1}; V)^G$, and equally of its alternating subcomplex $L^\infty_{\mathrm{w}^*,\mathrm{alt}}(S^{\bullet+1}; V)^G$, is canonically isometrically isomorphic to $H^n_{\mathrm{cb}}(G; V)$:

$$
H^n_{\mathrm{cb}}(G; V) \cong H^n\bigl(L^\infty_{\mathrm{w}^*,\mathrm{alt}}(S^{\bullet+1}; V)^G\bigr).
$$

## Depends on


- [Continuous bounded cohomology of a locally compact group](continuous-bounded-cohomology-of-locally-compact-groups.md)
- [Zimmer-amenable G-space](zimmer-amenable-g-space.md)
- [Banach G-module and coefficient module](banach-g-module-and-coefficient-module.md)

## Proof depends on


- [Fundamental lemma of homological algebra for continuous bounded cohomology](fundamental-lemma-of-continuous-bounded-cohomology.md)
- [Relative injectivity of weak-star bounded functions on amenable G-spaces](relative-injectivity-of-weak-star-bounded-functions.md)
- [Contractive alternation of bounded tuple cochains](bounded-tuple-cochain-alternation.md)
- [Reindexing a finite product measure](../../../MeasureTheory/integration/finite-products-of-measures/reindexing-a-finite-product-measure.md), for the coordinate permutations of $(S^{n+1},\nu^{\otimes(n+1)})$ in the signed average.
- [Preserving the null-set condition](../../../Dynamics/ergodic-theory/nonsingular-transformations/preserving-the-null-set-condition.md), for the quasi-measure-preserving hypothesis.
- [Pullback of almost-everywhere equality](../../../Dynamics/ergodic-theory/nonsingular-transformations/pullback-of-almost-everywhere-equality.md), for independence of the signed average from the cochain representative.

## Expansion

1. Establish that the augmented weak-star bounded cochain complex on $S$ is a strong resolution of $V$. Apply the fundamental comparison lemma and degreewise relative injectivity to obtain the canonical topological isomorphism between its invariant cohomology and $H^n_{\mathrm{cb}}(G;V)$.
2. Use the amenable conditional expectation to construct a $G$-equivariant cochain map from $C_{\mathrm b}(G^{\bullet+1},V)$ to $L^\infty_{\mathrm{w}^*}(S^{\bullet+1};V)$ extending the identity of $V$ and having operator norm at most one in every degree. Combine it with norm minimality of the standard resolution to prove equality of the cohomology seminorms.
3. Pass the bounded-function alternation retraction to weak-star measurable cochains. Verify that signed averaging descends to almost-everywhere equivalence classes, is $G$-equivariant, and is contractive for the essential supremum norm. Show that the retraction and inclusion induce inverse maps on invariant cohomology, for instance by a degreewise bounded $G$-equivariant cochain homotopy between their composite on the full complex and its identity. Contractivity in both directions then gives equality of the quotient seminorms.

## Sources

- Marc Burger and Nicolas Monod, *Continuous bounded cohomology and applications to rigidity theory*, Geom. Funct. Anal. 12 (2002), 219–280, [DOI 10.1007/s00039-002-8245-9](https://doi.org/10.1007/s00039-002-8245-9).
- Nicolas Monod, *Continuous Bounded Cohomology of Locally Compact Groups*, Lecture Notes in Mathematics, vol. 1758, Springer (2001), [DOI 10.1007/b80626](https://doi.org/10.1007/b80626).
- Roberto Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys and Monographs, vol. 227, American Mathematical Society (2017), [DOI 10.1090/surv/227](https://doi.org/10.1090/surv/227); [arXiv:1610.08339v2](https://arxiv.org/abs/1610.08339v2), Chapter 4, Proposition 4.26 and Theorems 4.23 and 4.27.
