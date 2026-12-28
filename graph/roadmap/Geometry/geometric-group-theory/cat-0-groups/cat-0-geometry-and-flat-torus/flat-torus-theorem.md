# Flat Torus theorem for CAT(0) spaces

If a free abelian group $A \cong \mathbb{Z}^n$ acts properly by semisimple isometries on a $\mathrm{CAT}(0)$ space $(X, d)$, then its minimal set $\operatorname{Min}(A)$ is nonempty and splits isometrically as $Y \times \mathbb{E}^n$, where $A$ acts trivially on $Y$ and as a cocompact lattice of translations on the Euclidean flat $\mathbb{E}^n$.

**Theorem (Flat Torus Theorem — Bridson–Haefliger, Theorem II.7.1).** Let $A \cong \mathbb{Z}^n$ ($n \ge 1$) be a free abelian group acting properly by semisimple isometries on a $\mathrm{CAT}(0)$ metric space $(X, d)$. Then:

1. The joint minimal displacement set $\operatorname{Min}(A) = \bigcap_{a \in A} \operatorname{Min}(a)$ is a nonempty closed convex subspace of $X$ that splits isometrically as a metric product

    $$
    \operatorname{Min}(A) \cong Y \times \mathbb{E}^n,
    $$

    where $Y$ is a $\mathrm{CAT}(0)$ space and $\mathbb{E}^n$ is $n$-dimensional Euclidean space.

2. Every $a \in A$ preserves $\operatorname{Min}(A)$ and acts in the product decomposition as $(\mathrm{id}_Y, \tau_a)$, where $\tau_a$ is a Euclidean translation of $\mathbb{E}^n$.

3. The quotient $\mathbb{E}^n / A$ is a flat $n$-torus (in particular, the translation lattice $A \hookrightarrow \mathbb{R}^n$ is discrete and cocompact, so $A$ is undistorted in $X$).

4. (**Normalizer and virtual direct factor — Theorem II.7.1(4)–(5).**) Every isometry of $X$ normalizing $A$ preserves $\operatorname{Min}(A)$ and its product splitting $Y \times \mathbb{E}^n$ (Theorem II.7.1(4)). Moreover, if a group $\Gamma$ of isometries of $X$ normalizes $A$, then $\Gamma$ has a finite-index subgroup that centralizes $A$; and if $\Gamma$ is finitely generated and contains $A$, then $\Gamma$ has a finite-index subgroup containing $A$ as a direct factor (Theorem II.7.1(5)).

## Expansion

Decompose the proof (Bridson–Haefliger, Chapter II.7) into:

1. **Product decomposition of $\operatorname{Min}(g)$ for a single hyperbolic isometry**: using the Flat Strip Theorem to split $\operatorname{Min}(g) \cong Y_g \times \mathbb{R}$.
2. **Induction on the rank $n$ of $A \cong \mathbb{Z}^n$**: commuting semisimple isometries preserve $\operatorname{Min}(a_1) \cong Y_1 \times \mathbb{R}$ and act as product isometries $(g', \tau)$, allowing induction on the $Y_1$-factor.
3. **Properness gives a lattice**: properness of the $A$-action on $X$ forces the translation homomorphism $A \to \mathbb{R}^n$ to have discrete cocompact image of full rank $n$.
4. **Normalizer finiteness and virtual direct splitting**: a normalizing group $\Gamma$ acts on the discrete lattice $A \cong \mathbb{Z}^n$ by Euclidean isometries (hence through a finite orthogonal group $\operatorname{Isom}(\mathbb{E}^n) \cap \mathrm{GL}_n(\mathbb{Z})$), yielding a finite-index centralizer and, for finitely generated $\Gamma \supseteq A$, a finite-index subgroup containing $A$ as a direct factor (Bridson–Haefliger, proof of Theorem II.7.1(5)).

## Depends on

- [CAT(0) space](../../../metric-geometry/nonpositive-curvature/cat-0-spaces/is-catzero.md)
- [When a geodesic triangle is flat](../../../metric-geometry/nonpositive-curvature/cat-0-spaces/when-a-comparison-triangle-is-flat.md)
- [Displacement function and axes of an isometry](../../../metric-geometry/nonpositive-curvature/cat-0-spaces/displacement-and-axes-of-an-isometry.md)
- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md)

## Proof depends on

- [When a geodesic triangle is flat](../../../metric-geometry/nonpositive-curvature/cat-0-spaces/when-a-comparison-triangle-is-flat.md)
- [Metric convexity, uniqueness of geodesics, and CN inequality in CAT(0) spaces](cat-0-comparison-and-metric-convexity.md)
- [Displacement function and axes of an isometry](../../../metric-geometry/nonpositive-curvature/cat-0-spaces/displacement-and-axes-of-an-isometry.md)
- [Isometries of extended pseudometric spaces are continuous](../../../../Topology/metric-spaces/isometries-of-extended-pseudometric-spaces/continuity-of-isometries.md)
- [The set where two continuous maps into a Hausdorff space agree is closed](../../../../Topology/general-topology/hausdorff-separation/hausdorff-agreement-set-closed.md)
- [An arbitrary intersection of closed sets is closed](../../../../Topology/topological-spaces/open-and-closed-sets/closed-intersection-of-an-indexed-family.md)

## Sources

- Martin R. Bridson and André Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der mathematischen Wissenschaften 319, Springer, 1999, [DOI 10.1007/978-3-662-12494-9](https://doi.org/10.1007/978-3-662-12494-9), Chapter II.7, Theorem II.7.1.
- Detlef Gromoll and Joseph A. Wolf, *Some relations between the metric structure and the algebraic structure of the fundamental group in manifolds of nonpositive curvature*, Bulletin of the American Mathematical Society 77 (1971), 545–552, [DOI 10.1090/S0002-9904-1971-12747-7](https://doi.org/10.1090/S0002-9904-1971-12747-7).
- H. Blaine Lawson Jr. and Shing-Tung Yau, *Compact manifolds of nonpositive curvature*, Journal of Differential Geometry 7 (1972), 211–228, [DOI 10.4310/jdg/1214430828](https://doi.org/10.4310/jdg/1214430828).
