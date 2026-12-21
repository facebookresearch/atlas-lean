# Force-free fields and the curl multiplier

Use the magnetic force law of Newtonian ideal MHD with constant permeability $\mu_0>0$. Let $B:U\to\mathbb R^3$ be a solenoidal $C^2$ field on an open set $U\subseteq\mathbb R^3$, and $J=(\nabla\times B)/\mu_0$. The field is **force-free** when $J\times B=0$ everywhere, including at magnetic nulls.

**Theorem.** If $B$ is force-free, there is a $C^1$ scalar $\lambda$ on $U_* = \{x\in U:B(x)\ne0\}$ satisfying

$$
\nabla\times B=\lambda B,\qquad B\cdot\nabla\lambda=0.
$$

In particular, $\lambda$ has a single value along any field line in $U_*$, i.e. a curve $x$ on an interval satisfying $x'=B(x)$. The statement does not assign a multiplier at a null.

## Depends on

- [Current and magnetic force in ideal MHD](ideal-mhd-dynamics.md)

## Proof depends on

- [Curl from coordinate derivatives](../../fields-electromagnetism/electromagnetic-fields-and-waves/separable-vacuum-maxwell-fields/space-curl.md)
- [Divergence from coordinate derivatives](../../fields-electromagnetism/electromagnetic-fields-and-waves/separable-vacuum-maxwell-fields/space-divergence.md)
- [A localising smooth cutoff](../../../Analysis/calculus-in-normed-spaces/smooth-maps/bumps-supported-in-a-prescribed-neighbourhood/a-smooth-compactly-supported-cutoff.md)
- [Commutation of mixed partials](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md)

## Sources

- G. I. Ogilvie, [*Astrophysical fluid dynamics*](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/astrophysical-fluid-dynamics/8B7C81A038428F3A4D5B7F27177FB7C0), J. Plasma Phys. 82 (2016), 205820301, §3.2.4, p. 18, (3.47)–(3.49). We restrict the parallel-vector argument to points where $B$ supplies a direction.
- G. Voisin, [*Twisted magnetar magnetospheres: a class of semi-analytical force-free non-rotating solutions*](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/twisted-magnetar-magnetospheres-a-class-of-semianalytical-forcefree-nonrotating-solutions/6AE4B76439AC99DFBCB76280BFE29FFD), J. Plasma Phys. 92 (2026), E33, §2, p. 2, (2.1)–(2.2), before imposing symmetry. The multiplier there is called $\alpha$.
