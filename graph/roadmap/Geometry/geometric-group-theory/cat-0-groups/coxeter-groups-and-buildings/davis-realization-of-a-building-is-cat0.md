# The Davis realization of a building is CAT(0)

For a building $\Delta$ of type $(W, S)$ with $S$ finite, the Davis realization $|\Delta|_D$, in which every apartment of $\Delta$ becomes a copy of the Davis complex $\Sigma(W, S)$, is a complete $\mathrm{CAT}(0)$ metric space.

Let $(W, S)$ be a Coxeter system with $S$ finite, and let $\Delta$ be a building of type $(W, S)$ ([Tits buildings and apartments](tits-building-and-apartments.md)), with set of chambers $\mathcal{C}$ and $W$-valued distance $\delta : \mathcal{C} \times \mathcal{C} \to W$. Let $K$ be the fundamental chamber of [Davis complex of a Coxeter system](davis-complex-of-a-coxeter-system.md), with mirrors $K_s$ ($s \in S$), and for $x \in K$ put $S(x) = \{s \in S : x \in K_s\}$. The **Davis realization** of $\Delta$ is

$$
|\Delta|_D = (\mathcal{C} \times K) / {\sim}, \qquad (c, x) \sim (c', x') \iff x = x' \text{ and } \delta(c, c') \in W_{S(x)}.
$$

The chamber $K$ is the union of finitely many Euclidean polytopes, its intersections with the Coxeter cells of $\Sigma(W, S)$ in the Moussong metric. Gluing the copies $\{c\} \times K$ along $\sim$ makes $|\Delta|_D$ a piecewise Euclidean complex made of copies of these polytopes, and $|\Delta|_D$ carries the induced length metric. For every apartment of $\Delta$, the image of its chambers is a subcomplex isomorphic to $\Sigma(W, S)$ as a piecewise Euclidean complex.

**Theorem (Davis, Theorem 18.3.1).** With this metric, the Davis realization $|\Delta|_D$ is a complete $\mathrm{CAT}(0)$ metric space.

## Expansion

A good expansion links pages for:

- Any two chambers of a building lie in a common apartment, so any two points of $|\Delta|_D$ lie in the realization $|A|_D$ of a common apartment $A$. Here $A$ is identified with its set of chambers, and $|A|_D$ is the image of $A \times K$.
- For an apartment $A$ and a chamber $c$ of $A$, the retraction $\rho_{c, A} : \mathcal{C} \to A$ centred at $c$ is a morphism of chamber systems, and it restricts to a $\delta$-preserving bijection from every apartment containing $c$ onto $A$ (Davis, Lemmas 18.1.12 and 18.1.14).
- The induced map $\bar\rho_{c, A} : |\Delta|_D \to |A|_D$ does not increase distances, so on $|A|_D$ the metric of $|\Delta|_D$ is the metric of $|A|_D$ (Davis, Lemma 18.3.3).
- Any two points of $|\Delta|_D$ are joined by a unique geodesic segment (Davis, Lemma 18.3.4).
- If $x$ lies in the image of $\{c\} \times K$, then $d(x, \bar\rho_{c, A}(y)) = d(x, y)$ for every $y \in |\Delta|_D$ (Davis, Lemma 18.3.5).
- A geodesic space $X$ is $\mathrm{CAT}(0)$ if and only if $d(z, p_t)^2 \le (1 - t)\, d(z, x)^2 + t\, d(z, y)^2 - t (1 - t)\, d(x, y)^2$ for all $x, y, z \in X$, every geodesic segment from $y$ to $x$ and every $t \in [0, 1]$, where $p_t$ is the point of the segment at distance $t\, d(x, y)$ from $y$ (Davis, Lemma I.2.15).
- A connected piecewise Euclidean complex with finitely many isometry types of cells is a complete geodesic space (Davis, Proposition I.3.4).

With Moussong's theorem, which makes the realization of every apartment a $\mathrm{CAT}(0)$ space, these results give the statement.

## Depends on

- [Tits buildings and apartments](tits-building-and-apartments.md)
- [Davis complex of a Coxeter system](davis-complex-of-a-coxeter-system.md)
- [CAT(0) space](../../../metric-geometry/nonpositive-curvature/cat-0-spaces/is-catzero.md)
- [Complete uniform space](../../../../Topology/uniform-spaces/complete-space.md)

## Proof depends on

- [Moussong's theorem: the Davis complex is CAT(0)](davis-complex-is-cat0.md), for the realization of an apartment
- [Metric convexity, uniqueness of geodesics, and CN inequality in CAT(0) spaces](../cat-0-geometry-and-flat-torus/cat-0-comparison-and-metric-convexity.md), for unique geodesics and the comparison inequality in the realization of an apartment

## Sources

- Michael W. Davis, *The Geometry and Topology of Coxeter Groups*, London Mathematical Society Monographs 32, Princeton University Press, 2008, [publisher catalog](https://press.princeton.edu/books/hardcover/9780691131382/the-geometry-and-topology-of-coxeter-groups), [DOI 10.1515/9781400845941](https://doi.org/10.1515/9781400845941), Chapter 18 (Section 18.1, Lemmas 18.1.12 and 18.1.14; Section 18.2 for the realization and its metric; Section 18.3, Theorem 18.3.1 and Lemmas 18.3.3–18.3.5) and Appendix I (Lemma I.2.15 and Proposition I.3.4).
