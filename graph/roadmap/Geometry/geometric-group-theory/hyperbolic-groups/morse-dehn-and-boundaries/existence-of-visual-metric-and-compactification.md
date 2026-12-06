# Gromov compactification and existence of visual metrics

For a proper $\delta$-hyperbolic geodesic metric space $(X, d)$ (with four-point constant $\delta \ge 0$), the sequential boundary $\partial X$ agrees canonically with equivalence classes of geodesic rays, the union $\overline{X} = X \cup \partial X$ is compact and metrizable, and $\partial X$ admits a visual metric for every sufficiently small parameter $\varepsilon > 0$.

**Theorem (Gromov; Bridson–Haefliger, Ch. III.H, §3).** Let $(X, d)$ be a proper geodesic metric space satisfying Gromov's four-point inequality with constant $\delta \ge 0$, and fix a basepoint $o \in X$.

1. (**Geodesic-ray identification.**) The map sending a geodesic ray $\gamma : [0, \infty) \to X$ issuing from $o$ to the equivalence class of the sequence $(\gamma(n))_{n \in \mathbb{N}}$ induces a bijection between $\partial X$ and the set of equivalence classes of geodesic rays issuing from $o$ modulo bounded Hausdorff distance (Bridson–Haefliger, Lemma III.H.3.13).

2. (**Compactness and metrizability.**) Equipped with the Gromov boundary topology, $\overline{X} = X \cup \partial X$ is a compact metrizable space containing $X$ as an open dense subspace (when $X$ is unbounded) and $\partial X$ as a closed compact metrizable subspace (Bridson–Haefliger, Proposition III.H.3.7).

3. (**Existence of a visual metric on $\partial X$.**) Whenever $\varepsilon > 0$ satisfies $e^{2\varepsilon \delta} \le \sqrt{2}$ (i.e., $0 < \varepsilon \le \tfrac{\ln 2}{4\delta}$ when $\delta > 0$, or any $\varepsilon > 0$ when $\delta = 0$), the chain construction on $\partial X$,

    $$
    d_\varepsilon(\xi, \eta) = \inf \left\{ \sum_{i=1}^{k} e^{-\varepsilon (\xi_{i-1} \cdot \xi_i)_o} : \xi = \xi_0, \xi_1, \dots, \xi_k = \eta \in \partial X \right\},
    $$

    defines a visual metric on $\partial X$ with parameter $\varepsilon$ inducing the boundary topology on $\partial X$ (Bridson–Haefliger, Proposition III.H.3.21).

**Proof outline.** Properness and Arzelà–Ascoli extract a convergent geodesic ray from segments $[o, x_n]$ for any sequence $(x_n)$ converging at infinity, giving (1) and sequential compactness of $\overline{X}$. For (3), the extended four-point inequality gives

$$
(\xi \cdot \zeta)_o \ge \min\bigl((\xi \cdot \eta)_o, (\eta \cdot \zeta)_o\bigr) - 2\delta,
$$

which implies the $\rho$-ultrametric inequality

$$
\rho(\xi, \zeta) \le e^{2\varepsilon \delta} \max\bigl(\rho(\xi, \eta), \rho(\eta, \zeta)\bigr)
$$

for $\rho(\xi, \eta) = e^{-\varepsilon (\xi \cdot \eta)_o}$; when $e^{2\varepsilon \delta} \le \sqrt{2}$, Bridson–Haefliger Proposition III.H.3.21 shows that the chain infimum $d_\varepsilon$ satisfies $(3 - 2 e^{2\varepsilon \delta})\rho \le d_\varepsilon \le \rho$.

## Depends on

- [Gromov boundary and visual metrics](gromov-boundary-and-visual-metric.md)
- [Equivalence of Rips slim triangles and Gromov four-point hyperbolicity](rips-slim-triangles-equivalence.md)
- [Complete, locally compact geodesic spaces are proper](../../../metric-geometry/geodesics-in-metric-spaces/properness-of-geodesic-spaces/proper-space.md)

## Proof depends on

- [Gromov boundary and visual metrics](gromov-boundary-and-visual-metric.md)
- [Equivalence of Rips slim triangles and Gromov four-point hyperbolicity](rips-slim-triangles-equivalence.md)
- [Complete, locally compact geodesic spaces are proper](../../../metric-geometry/geodesics-in-metric-spaces/properness-of-geodesic-spaces/proper-space.md)

## Sources

- Martin R. Bridson and André Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der mathematischen Wissenschaften 319, Springer, 1999, [DOI 10.1007/978-3-662-12494-9](https://doi.org/10.1007/978-3-662-12494-9), Chapter III.H, Proposition III.H.3.7, Lemma III.H.3.13, and Proposition III.H.3.21.
- M. Gromov, *Hyperbolic groups*, in *Essays in Group Theory* (S. M. Gersten, ed.), MSRI Publications 8, Springer, 1987, 75–263, [DOI 10.1007/978-1-4613-9586-7_3](https://doi.org/10.1007/978-1-4613-9586-7_3), Section 1.8.
