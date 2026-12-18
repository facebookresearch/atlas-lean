# Exact solution of the one-dimensional periodic cell problem

For a smooth $1$-periodic potential $V$ on $\mathbb{T}^1$, the cell equation $\mathcal{L}\chi = V'$ integrates in closed form to $1 + \chi'(y) = C e^{V(y)}$ with $C = (\int_0^1 e^{V(y)}\,dy)^{-1}$.

Let $V \in C^\infty(\mathbb{T}^1, \mathbb{R})$ and let $\mathcal{L} f = f'' - V' f' = e^V (e^{-V} f')'$ be the generator of the fast periodic Gibbs diffusion on $\mathbb{T}^1$ with invariant probability measure $\mu(dy) = Z^{-1} e^{-V(y)}\,dy$, where $Z = \int_0^1 e^{-V(y)}\,dy > 0$. Set $Z_+ := \int_0^1 e^{V(y)}\,dy > 0$.

**Lemma (Explicit 1D cell corrector).** A function $\chi \in C^\infty(\mathbb{T}^1, \mathbb{R})$ solves the periodic cell problem

$$
\mathcal{L} \chi = V' \qquad \text{on } \mathbb{T}^1
$$

(equivalently $-\mathcal{L}\chi = -V'$, matching the drift $f_0 = -V'$) if and only if its derivative satisfies

$$
1 + \chi'(y) = \frac{e^{V(y)}}{Z_+} = \frac{e^{V(y)}}{\int_0^1 e^{V(u)}\, du} \qquad \text{for all } y \in \mathbb{T}^1.
$$

In particular, $\chi$ is unique up to an additive constant, is given explicitly by

$$
\chi(y) = \chi(0) - y + \frac{1}{Z_+} \int_0^y e^{V(u)}\, du,
$$

and satisfies the exact Gibbs-averaged squared-gradient identity

$$
\int_0^1 \bigl(1 + \chi'(y)\bigr)^2\, \mu(dy) = \frac{1}{Z_+^2 Z} \int_0^1 e^{2 V(y)} e^{-V(y)}\, dy = \frac{1}{Z_+ Z} = \frac{1}{\left(\int_0^1 e^{V(y)}\, dy\right)\left(\int_0^1 e^{-V(y)}\, dy\right)}.
$$

Indeed, rewriting $\mathcal{L}\chi = V'$ as $\frac{d}{dy}(e^{-V}\chi') = V' e^{-V} = -\frac{d}{dy}(e^{-V})$ gives $e^{-V(y)}\chi'(y) = -e^{-V(y)} + C$ for a constant $C \in \mathbb{R}$, so $1 + \chi'(y) = C e^{V(y)}$; enforcing $1$-periodicity $\int_0^1 \chi'(y)\,dy = 0$ forces $1 = C \int_0^1 e^{V(y)}\,dy = C Z_+$, determining $C = 1/Z_+ > 0$ uniquely.

## Depends on

- [One-dimensional Brownian motion in a smooth periodic potential](periodic-gibbs-diffusion-on-the-circle.md)
- [Solvability of the periodic Poisson cell problem on the torus](../fast-slow-averaging-and-homogenization/poisson-cell-problem-on-the-torus.md)

## Proof depends on

- [One-dimensional Brownian motion in a smooth periodic potential](periodic-gibbs-diffusion-on-the-circle.md)
- [Solvability of the periodic Poisson cell problem on the torus](../fast-slow-averaging-and-homogenization/poisson-cell-problem-on-the-torus.md)

## Sources

- G. A. Pavliotis and A. M. Stuart, *Multiscale Methods: Averaging and Homogenization*, Texts in Applied Mathematics 53, Springer (2008), Chapter 13, Section 13.6.1, [Springer](https://doi.org/10.1007/978-0-387-73829-1).
- S. Lifson and J. L. Jackson, *On the Self-Diffusion of Ions in a Polyelectrolyte Solution*, J. Chem. Phys. 36 (1962), 2410–2414, [AIP](https://doi.org/10.1063/1.1732899).
