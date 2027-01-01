# Gromov boundary and visual metrics

The Gromov boundary $\partial X$ of a proper $\delta$-hyperbolic geodesic metric space $(X, d)$ is the set of asymptotic equivalence classes of sequences converging at infinity, equipped with the extended Gromov product and the notion of a visual metric on $\partial X$.

Let $(X, d)$ be a proper $\delta$-hyperbolic geodesic metric space (in Gromov's four-point sense) with basepoint $o \in X$. Recall that a sequence $(x_n)$ in $X$ converges at infinity if $(x_m \cdot x_n)_o \to \infty$ as $m, n \to \infty$, and two such sequences $(x_n), (y_n)$ are equivalent if $(x_n \cdot y_n)_o \to \infty$.

**Definition (Gromov boundary and visual metric).**

1. The **Gromov boundary** $\partial X$ is the quotient of the set of sequences converging at infinity in $X$ by this equivalence relation. For a word-hyperbolic group $G$ with finite generating set $S$, its Gromov boundary is $\partial G = \partial \operatorname{Cay}(G, S)$.

2. The **extended Gromov product** of $\xi, \eta \in \partial X$ with respect to $o$ is

    $$
    (\xi \cdot \eta)_o = \sup \liminf_{m, n \to \infty} (x_m \cdot y_n)_o,
    $$

    the supremum taken over all representing sequences $(x_m) \in \xi$ and $(y_n) \in \eta$ (with $(\xi \cdot \xi)_o = \infty$), and similarly $(x \cdot \xi)_o$ for $x \in X$. A neighborhood basis of $\xi \in \partial X$ in $\overline{X} = X \cup \partial X$ is given by the sets $U(\xi, r) = \{z \in \overline{X} : (z \cdot \xi)_o > r\}$ ($r > 0$).

3. Given a parameter $\varepsilon > 0$, a metric $d_\varepsilon$ on $\partial X$ is a **visual metric** with parameter $\varepsilon$ (and basepoint $o$) if there exist constants $c_1, c_2 > 0$ such that for all $\xi, \eta \in \partial X$,

    $$
    c_1 e^{-\varepsilon (\xi \cdot \eta)_o} \le d_\varepsilon(\xi, \eta) \le c_2 e^{-\varepsilon (\xi \cdot \eta)_o},
    $$

    with the convention $e^{-\infty} = 0$.

## Depends on

- [Gromov $\delta$-hyperbolic space](../../../metric-geometry/coarse-geometry/gromov-hyperbolic-spaces/is-delta-hyperbolic.md)
- [Complete, locally compact geodesic spaces are proper](../../../metric-geometry/geodesics-in-metric-spaces/properness-of-geodesic-spaces/proper-space.md)
- [Gromov product at the identity for a word metric](../../cannon-thurston-maps/gromov-product-at-one.md)
- [Sequences converging to the Gromov boundary](../../cannon-thurston-maps/converges-at-infinity.md)
- [Equivalent sequences at infinity](../../cannon-thurston-maps/equiv-at-infinity.md)

## Proof depends on

None.

## Sources

- Martin R. Bridson and André Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der mathematischen Wissenschaften 319, Springer, 1999, [DOI 10.1007/978-3-662-12494-9](https://doi.org/10.1007/978-3-662-12494-9), Chapter III.H, Definitions III.H.3.1, III.H.3.12, and III.H.3.20.
- M. Gromov, *Hyperbolic groups*, in *Essays in Group Theory* (S. M. Gersten, ed.), MSRI Publications 8, Springer, 1987, 75–263, [DOI 10.1007/978-1-4613-9586-7_3](https://doi.org/10.1007/978-1-4613-9586-7_3), Section 1.8.
