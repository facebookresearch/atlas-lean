# Atiyah's L²-index theorem and cocompact lattices of semisimple groups

This node is still to be broken down. It covers the two external theorems through which Atiyah and Schmid construct the
discrete series with Dirac operators.

- **$L^2$-index theorem** (Atiyah). Let a discrete group $\Gamma$ act smoothly, freely and properly discontinuously on a
  manifold $\tilde X$ with compact quotient $X = \Gamma \backslash \tilde X$, so that $\tilde X \to X$ is a regular covering with group
  $\Gamma$, and let $\tilde D$ be a $\Gamma$-invariant elliptic differential operator on
  $\tilde X$, the lift of an elliptic operator $D$ on $X$. Let $\mathcal{H}^\pm$ be the spaces of $L^2$-solutions of
  $\tilde D u = 0$ and $\tilde D^* v = 0$, whose orthogonal projections have smooth $\Gamma$-invariant kernels $K^\pm$, and
  $\dim_\Gamma \mathcal{H}^\pm = \int_{\Gamma \backslash \tilde X} \operatorname{tr} K^\pm(x, x) \, dx$. Then
  $\dim_\Gamma \mathcal{H}^+ - \dim_\Gamma \mathcal{H}^- = \operatorname{index} D$, the Fredholm index of $D$ on the compact manifold $X$, which
  the Atiyah–Singer index theorem computes as a characteristic number.
- **Cocompact lattices** (Borel). Every connected real semisimple Lie group $G$ with finite centre has a discrete
  torsion-free subgroup $\Gamma$ with $\Gamma \backslash G$ compact. Such a $\Gamma$ meets every conjugate of a maximal compact
  subgroup $K$ only in the identity, since the intersection is discrete in a compact group, hence finite, hence trivial;
  so $\Gamma$ acts freely and properly discontinuously on $G/K$, and $\Gamma \backslash G/K$ is a compact manifold.

## Expansion

The remaining statement pages are for Atiyah's $L^2$-index theorem for regular coverings with compact base and
Borel's existence of cocompact torsion-free lattices in connected real semisimple Lie groups with finite centre.

## Depends on

- [Fredholm property and index stability of elliptic pseudodifferential operators](../../../Analysis/operator-theory/elliptic-pseudodifferential-operators/fredholm-property-and-index-of-elliptic-psidos.md), for the Fredholm index of $D$ on $X$
- [Atiyah–Singer index theorem for elliptic pseudodifferential operators](../../../Analysis/operator-theory/elliptic-pseudodifferential-operators/atiyah-singer-index-theorem-for-elliptic-psidos.md), for the characteristic-number formula for $\operatorname{index} D$
- [Lie groups: the exponential map, closed subgroups and maximal compact subgroups](../../lie-and-topological-representations/lie-groups-exponential-map-and-maximal-compact-subgroups.md), for maximal compact
  subgroups and $G/K$

## Proof depends on

Its proof is that of the sources below, as the Expansion describes.

## Sources

- M. F. Atiyah and W. Schmid, "A geometric construction of the discrete series for semisimple Lie groups", Invent. Math.
  42 (1977), 1–62, <https://gdz.sub.uni-goettingen.de/id/PPN356556735_0042>: §1, (e)–(g) (the results assumed), and §3,
  pp. 8–9 (the statement of the $L^2$-index theorem (3.2), and Borel's theorem that every real semisimple Lie group has a
  discrete torsion-free cocompact subgroup acting freely on $G/K$).
- M. F. Atiyah, "Elliptic operators, discrete groups and von Neumann algebras", Astérisque 32–33 (1976), 43–72, the
  $L^2$-index theorem, as cited by Atiyah and Schmid ([1]).
- A. Borel, "Compact Clifford–Klein forms of symmetric spaces", Topology 2 (1963), 111–122, as cited by Atiyah and Schmid
  ([5]).
