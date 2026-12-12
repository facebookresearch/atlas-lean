# Petters' Morse-theoretic image-counting theorem

For lenses containing point masses, under the properness, lower bound and compact critical-set hypotheses below, Morse theory on the punctured lens plane, or on a product of punctured planes for several lens planes, turns the topology of the domain of the time-delay function into exact counting formulas and sharp lower bounds for the number of images. Under these hypotheses, with $g$ point masses on a single lens plane, every source off the caustics has at least $g + 1$ images.

Setting: Work in the multiplane thin-lens approximation with $k \ge 1$ lens planes and dimensionless angular coordinates. On the $i$-th lens plane there are $g_i \ge 0$ point masses at distinct positions, together with smooth continuously distributed matter, and $L_i = \mathbb{R}^2 \setminus \{g_i \text{ points}\}$ is the punctured lens plane. For a source position $\beta$, light paths through the lens planes correspond to critical points of the time-delay function $T_\beta: L \to \mathbb{R}$ on $L = L_1 \times \dots \times L_k$; for $k = 1$,

$$T_\beta(\theta) = \frac{1}{2}|\theta - \beta|^2 - \sum_{j=1}^{g} m_j \ln|\theta - \xi_j| - \psi_c(\theta),$$

with masses $m_j > 0$ at positions $\xi_j$ and smooth potential $\psi_c$ of the continuous matter. Assume that $\beta$ is not on a caustic, so that $T_\beta$ is a Morse function, that $T_\beta$ is bounded below and proper on $L$, that is $T_\beta \to +\infty$ at every puncture and at infinity, and that the critical points of $T_\beta$ lie in a compact subset of $L$ (for $k = 1$ the lower bound, properness and compactness of the critical set, but not necessarily the Morse property, follow when $\nabla\psi_c(\theta) = a\,\theta + O(1)$ as $|\theta| \to \infty$ for a constant $a < 1$, for example for subcritical continuous matter consisting of a uniform sheet of convergence $0 \le \kappa_c < 1$ plus a smooth, bounded, integrable convergence). Let $N$ be the number of images and $M_-$ the number of critical points of odd Morse index.

**Theorem (Petters 1992, 1995).** Under these hypotheses $N$ is finite and

$$N = 2 M_- + \prod_{i=1}^{k} \left(1 - g_i\right), \qquad N \ge \prod_{i=1}^{k} \left(1 + g_i\right).$$

For a single lens plane with $g$ point masses this reads $N = 2 n_{\mathrm{sad}} + 1 - g$ and $N \ge g + 1$, where $n_{\mathrm{sad}}$ is the number of saddle-point images; for $g = 0$ it reduces to the odd-number theorem.

## Depends on

- [Burke's odd-number theorem](burke-odd-number-theorem.md)
- [Point-mass lens](point-mass-lens.md)
- [Thin-lens magnification](thin-lens-magnification.md)

## Proof depends on

- [Burke's odd-number theorem](burke-odd-number-theorem.md)

## Expansion

1. Define the single-plane and multiplane time-delay functions and prove that their critical points are exactly the solutions of the (multiplane) lens equation.
2. Prove properness and boundedness below of $T_\beta$ under the stated growth conditions, so that all sublevel sets are compact.
3. State and prove Morse theory for proper Morse functions bounded below on non-compact manifolds with a finite critical set: the weak Morse inequalities $c_j \ge b_j$ and the Euler characteristic identity $\sum_j (-1)^j c_j = \chi(L)$, where $c_j$ counts critical points of index $j$ and $b_j$ are the Betti numbers.
4. Compute the homology of $L_i$: $b_0 = 1$, $b_1 = g_i$, so $\chi(L_i) = 1 - g_i$ and $\sum_j b_j(L_i) = 1 + g_i$; use the Künneth formula for the product $L$.
5. Derive $N = \sum_j c_j = \chi(L) + 2 M_-$ and $N \ge \sum_j b_j(L) = \prod_i (1 + g_i)$.
6. Specialize to a single lens plane and identify odd-index critical points with saddle-point images.

## Sources

- A. O. Petters, *Morse theory and gravitational microlensing*, Journal of Mathematical Physics **33**, 1915–1931 (1992). Counting formulas and lower bounds for the number of images for single-plane microlenses with continuous matter and external shear, and the multiplane counting formula $N = 2M_- + \prod_i (1 - g_i)$ with lower bound $\prod_i (1 + g_i)$.
- A. O. Petters, *Multiplane gravitational lensing. I. Morse theory and image counting*, Journal of Mathematical Physics **36**, 4263–4275 (1995). Morse-theoretic image counting for general multiplane lenses.
- A. O. Petters, H. Levine, J. Wambsganss, *Singularity Theory and Gravitational Lensing*, Progress in Mathematical Physics **21**, Birkhäuser (2001). ISBN 978-0-8176-3668-5. doi:10.1007/978-1-4612-0145-8. Part III: the mathematical theory of lensing, including Morse-theoretic image counting.
