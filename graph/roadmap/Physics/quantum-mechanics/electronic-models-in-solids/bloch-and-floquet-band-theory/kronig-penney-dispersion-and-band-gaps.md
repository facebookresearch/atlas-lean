# Kronig–Penney dispersion relation and energy band gaps

For positive energy $E = \hbar^2\kappa^2/(2m)$ ($\kappa > 0$), a Bloch wave with wavevector $k \in [-\pi/a, \pi/a]$ exists in the Kronig–Penney Dirac-comb model if and only if $\cos(ka) = \cos(\kappa a) + P\,\frac{\sin(\kappa a)}{\kappa a}$, opening forbidden gaps for every $P \ne 0$.

**Theorem.** Consider the Kronig–Penney Dirac-comb model with $\hbar, m, a > 0$ and dimensionless coupling $P = m\alpha a / \hbar^2 \in \mathbb{R}$.

**1. Positive energies ($E > 0$).** Write $E = \hbar^2\kappa^2/(2m)$ with $\kappa > 0$. The one-period Floquet transfer matrix from $0^-$ to $a^-$ is

$$
M(E) = \begin{pmatrix} \cos(\kappa a) & \kappa^{-1}\sin(\kappa a) \\ -\kappa\sin(\kappa a) & \cos(\kappa a) \end{pmatrix} \begin{pmatrix} 1 & 0 \\ 2P/a & 1 \end{pmatrix}.
$$

Its Floquet discriminant is $\Delta(E) = 2f(\kappa a)$, where $f(\theta) = \cos\theta + P\frac{\sin\theta}{\theta}$. Hence a bounded Bloch wave with crystal momentum $k \in [-\pi/a, \pi/a]$ exists if and only if

$$
\cos(ka) = \cos(\kappa a) + P\frac{\sin(\kappa a)}{\kappa a}.
$$

**2. Zero and negative energies.** At $E = 0$, $\Delta(0) = 2(1 + P)$, which lies in $[-2, 2]$ iff $-2 \le P \le 0$. For $E = -\hbar^2 q^2/(2m) < 0$ ($q > 0$), the discriminant is

$$
\Delta(E) = 2\left(\cosh(qa) + P\frac{\sinh(qa)}{qa}\right).
$$

No negative-energy band exists when $P \ge 0$, whereas for $P < 0$ a single negative-energy band exists below $E = 0$ (extending into $E > 0$ when $-2 < P < 0$).

**3. Opening of band gaps.** For every $P \ne 0$ and every positive integer $n \ge 1$, the function $f(\theta) = \cos\theta + P\frac{\sin\theta}{\theta}$ satisfies $f(n\pi) = (-1)^n$ and $f'(n\pi) = (-1)^n P / (n\pi) \ne 0$. Therefore $|f(\theta)| > 1$ on a nonempty open interval immediately to the right of $n\pi$ when $P > 0$ (and immediately to the left of $n\pi$ when $P < 0$), proving that infinitely many forbidden energy gaps open at the zone boundaries $ka = \pm n\pi$.

## Context

Exact benchmark of band-gap formation in a continuum periodic potential. As $P \to 0$ the gaps close to the folded free-electron parabola $E = \hbar^2 k^2/(2m)$; as $P \to +\infty$ the bands shrink to the discrete infinite-well levels $\kappa a = n\pi$.

## Depends on

- [Kronig–Penney Dirac-comb periodic potential model](kronig-penney-dirac-comb-model.md)
- [One-dimensional Bloch–Floquet theorem and band criterion](bloch-floquet-theorem-one-dimensional.md)

## Proof depends on

- [Kronig–Penney Dirac-comb periodic potential model](kronig-penney-dirac-comb-model.md)
- [One-dimensional Bloch–Floquet theorem and band criterion](bloch-floquet-theorem-one-dimensional.md)

## Expansion

Multiply the $2\times 2$ free-interval propagation matrix and delta-kick matrix to read off $\det M(E) = 1$ and the trace

$$
\operatorname{tr} M(E) = 2\cos(\kappa a) + \frac{2P}{\kappa a}\sin(\kappa a).
$$

Apply the Bloch–Floquet band criterion $|\Delta(E)| \le 2$. Differentiating $f(\theta)$ at $\theta = n\pi$ gives $f'(n\pi) = (-1)^n P/(n\pi)$, which shares the sign of $(-1)^n$ for $P > 0$, forcing $|f(\theta)| > 1$ on an open interval $(n\pi, n\pi + \delta_n)$.

## Sources

- R. de L. Kronig and W. G. Penney, "Quantum mechanics of electrons in crystal lattices", *Proceedings of the Royal Society of London A* 130, 499–513 (1931), Eqs. (14)–(18), [doi.org](https://doi.org/10.1098/rspa.1931.0019).
- C. Kittel, *Introduction to Solid State Physics*, 8th ed. (Wiley, 2005), Chapter 7, Eq. (21b), pp. 167–168.
- S. Albeverio, F. Gesztesy, R. Høegh-Krohn and H. Holden, *Solvable Models in Quantum Mechanics*, 2nd ed. (AMS Chelsea, 2005), Theorem III.2.3.1, [AMS page](https://bookstore.ams.org/chel-350).
