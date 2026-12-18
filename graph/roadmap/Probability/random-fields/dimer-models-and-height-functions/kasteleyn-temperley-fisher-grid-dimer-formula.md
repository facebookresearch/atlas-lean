# Kasteleyn–Temperley–Fisher formula for domino tilings of rectangular grids

For positive integers $m, n$ with $mn$ even, the number of domino tilings of the $m \times n$ grid is given by an explicit trigonometric product whose per-site exponential growth rate converges to $G/\pi$, where $G$ is Catalan's constant.

Let $m, n \ge 1$ be positive integers such that $mn$ is even, and let $P_m \square P_n$ denote the $m \times n$ rectangular square grid graph.

1. **Exact finite-grid product:** The number $Z_{m,n} = |\mathcal{M}(P_m \square P_n)|$ of domino tilings (unweighted dimer configurations) of the $m \times n$ grid equals

$$
Z_{m,n} = \prod_{j=1}^m \prod_{k=1}^n \left(4\cos^2\frac{\pi j}{m + 1} + 4\cos^2\frac{\pi k}{n + 1}\right)^{1/4}.
$$

When $m = 2p$ and $n = 2q$ are both even, the reflection symmetry $\cos(\pi(m + 1 - j)/(m + 1)) = -\cos(\pi j/(m + 1))$ groups factors in quadruples, yielding the integer-power product

$$
Z_{2p, 2q} = \prod_{j=1}^{p} \prod_{k=1}^{q} \left(4\cos^2\frac{\pi j}{2p + 1} + 4\cos^2\frac{\pi k}{2q + 1}\right).
$$

2. **Thermodynamic dimer entropy:** As $m, n \to \infty$ with $mn$ even, the free energy per vertex converges to

$$
\lim_{m, n \to \infty} \frac{1}{mn} \log Z_{m,n} = \frac{G}{\pi}, \qquad G := \sum_{r=0}^{\infty} \frac{(-1)^r}{(2r + 1)^2} \approx 0.915965594\ldots
$$

where $G$ is Catalan's constant.

## Depends on

- [Kasteleyn's Pfaffian and determinant theorem for planar dimer models](kasteleyn-pfaffian-and-determinant-theorem.md)

## Proof depends on

- [Kasteleyn's Pfaffian and determinant theorem for planar dimer models](kasteleyn-pfaffian-and-determinant-theorem.md)

## Sources

- P. W. Kasteleyn, *The statistics of dimers on a lattice: I. The number of dimer arrangements on a quadratic lattice*, Physica 27 (1961), 1209–1225, [ScienceDirect](https://doi.org/10.1016/0031-8914(61)90063-5), Sections 3–4.
- H. N. V. Temperley and M. E. Fisher, *Dimer problem in statistical mechanics—an exact result*, Philos. Mag. (8) 6 (1961), 1061–1063, [Taylor & Francis](https://doi.org/10.1080/14786436108243366).
