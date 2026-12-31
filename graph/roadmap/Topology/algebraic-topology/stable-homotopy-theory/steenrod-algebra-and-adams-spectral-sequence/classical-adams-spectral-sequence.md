# Classical mod-p Adams spectral sequence

For a finite spectrum $X$ and bounded-below finite-type spectrum $Y$, a mod-$p$ Adams resolution yields a natural spectral sequence $E_2^{s,t} = \operatorname{Ext}_{\mathcal{A}_p}^{s,t}(H^*(Y; \mathbb{F}_p), H^*(X; \mathbb{F}_p)) \Rightarrow [X, Y^\wedge_p]_{t-s}$, specializing for the sphere to $\operatorname{Ext}_{\mathcal{A}_p}^{s,t}(\mathbb{F}_p, \mathbb{F}_p) \Rightarrow (\pi_{t-s}^s)_p^\wedge$.

Let $p$ be a prime, let $X$ be a finite spectrum, and let $Y$ be a bounded-below spectrum whose integral homotopy groups are finitely generated in each degree (or $H^*(Y; \mathbb{F}_p)$ is finite-dimensional in each degree). Applying $[X, -]_*$ to a mod-$p$ Adams resolution $Y_\bullet$ of $Y$ produces an exact couple whose associated spectral sequence satisfies:

1. **Second page:** for all integers $s \ge 0$ and $t \in \mathbb{Z}$,

$$
E_2^{s,t}(X, Y) \cong \operatorname{Ext}_{\mathcal{A}_p}^{s,t}\bigl(H^*(Y; \mathbb{F}_p), H^*(X; \mathbb{F}_p)\bigr) \cong \operatorname{Ext}_{\mathcal{A}_*}^{s,t}\bigl(H_*(X; \mathbb{F}_p), H_*(Y; \mathbb{F}_p)\bigr),
$$

independent of the choice of Adams resolution, where $s$ is the Adams filtration (homological degree), $t$ is the internal degree, and $t - s$ is the topological stem.
2. **Differentials:** for each $r \ge 2$, the differential has bidegree $(r, r - 1)$,

$$
d_r \colon E_r^{s,t}(X, Y) \longrightarrow E_r^{s+r, t+r-1}(X, Y),
$$

so $d_r$ raises Adams filtration by $r$ and lowers the stem $t - s$ by $1$.
3. **Multiplicative structure for $X = Y = \mathbb{S}$:** for the sphere spectrum $\mathbb{S}$, the spectral sequence

$$
E_2^{s,t} = \operatorname{Ext}_{\mathcal{A}_p}^{s,t}(\mathbb{F}_p, \mathbb{F}_p) \Longrightarrow (\pi_{t-s}^s)_p^\wedge
$$

carries a graded-commutative associative pairing agreeing on $E_2$ with the Yoneda product on $\operatorname{Ext}_{\mathcal{A}_p}(\mathbb{F}_p, \mathbb{F}_p)$ (equivalently the cobar product on $C^*(\mathcal{A}_*)$), such that every differential $d_r$ obeys the Leibniz rule $d_r(ab) = d_r(a) b + (-1)^{t-s} a \, d_r(b)$ for $a \in E_r^{s,t}$.

## Expansion

Extend the [exact couple](adams-tower-exact-couple.md), the [first-page Hom complex](adams-first-page-complex.md) and the [cobar comparison](degreewise-duality-of-the-steenrod-bar-and-cobar-calculations.md) from maps out of the sphere to maps out of a [finite spectrum](../finite-spectra.md) $X$, naturally in $X$. Lift maps of spectra to [Adams resolutions](adams-resolution.md) and compare the induced maps from $E_2$ onward for different lifts. Transport the [sphere pairing](adams-resolution-pairing.md) from the canonical resolution to any resolution of the sphere.

## Depends on

- [Mod-p Adams resolution of a spectrum](adams-resolution.md)
- [Milnor dual Steenrod algebra](milnor-dual-steenrod-algebra.md)
- [Finite spectra](../finite-spectra.md)
- [Exact couples](../../../../CategoryTheory/homological-algebra/spectral-sequences/exact-couples.md)
- [Spectral sequence pages and indexing](../../../../CategoryTheory/homological-algebra/spectral-sequences/pages-and-indexing.md)

## Proof depends on

- [Mod-p Adams resolution of a spectrum](adams-resolution.md)
- [Serre–Cartan admissible basis of the Steenrod algebra](serre-cartan-admissible-basis.md)
- [Milnor dual Steenrod algebra](milnor-dual-steenrod-algebra.md)
- [Triangulated structure on the stable homotopy category](../spectra-and-framed-bordism/triangulated-structure-stable-homotopy-category.md)
- [Exact couples](../../../../CategoryTheory/homological-algebra/spectral-sequences/exact-couples.md)
- [Exact couple of the mod-p Adams tower](adams-tower-exact-couple.md)
- [The first Adams page as a Hom complex over the Steenrod algebra](adams-first-page-complex.md)
- [Degreewise duality of the Steenrod bar and cobar calculations](degreewise-duality-of-the-steenrod-bar-and-cobar-calculations.md)
- [Pairing of Adams resolutions of the sphere](adams-resolution-pairing.md)

## Sources

- J. F. Adams, [“On the structure and applications of the Steenrod algebra”](https://doi.org/10.1007/BF02564578), *Commentarii Mathematici Helvetici* **32** (1958), 180–214, Theorems 2.1 and 2.2.
- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea Publishing, 2004, Chapter 2, Sections 2.1 and 2.3.
