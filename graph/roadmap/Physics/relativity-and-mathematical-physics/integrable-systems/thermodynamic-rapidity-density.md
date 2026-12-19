# Thermodynamic distribution of ground-state rapidities

Fix $c,D>0$. For each integer $N\ge1$ take $L=N/D$ and the real Bethe roots $k_j^{(N)}$ for the ring with contact coefficient $2c$ and labels $j-(N+1)/2$, $1\le j\le N$. Let $(q,\rho_q)$ solve the Lieb equation with mass $D$. The limiting rapidity density per unit length is $\rho_q$ on $[-q,q]$ and zero elsewhere: for every bounded continuous $f:\mathbb R\to\mathbb R$,

$$
\lim_{N\to\infty}\frac{1}{L}\sum_{j=1}^N f(k_j^{(N)})=\int_{-q}^q f(k)\rho_q(k)\,dk.
$$

## Depends on

- [Logarithmic Bethe equations and admissible labels](yang-yang-action/logarithmic-bethe-equations.md)
- [Lieb integral operator on a finite interval](lieb-integral-equation/lieb-operator.md)
- [Unique rapidities for admissible Lieb–Liniger labels](unique-repulsive-bethe-roots.md)
- [Unique Fermi rapidity at a prescribed density](lieb-integral-equation/normalization-at-fixed-density.md)

## Proof depends on

- [Bethe labels of the repulsive ground state](ground-state-bethe-labels.md)
- [Two-sided bounds for Bethe root spacings](yang-yang-action/spacing-of-bethe-roots.md)

## Expansion

Control consecutive root spacings and the endpoints at fixed density, pass from the finite counting function to the integral equation on a limiting interval and identify every subsequential limit by the mass constraint.

## Sources

- Z. Ristivojevic, [*The Lieb–Liniger model*](https://arxiv.org/pdf/2604.24784v1), J. Phys. A 59 (2026), 373001, arXiv:2604.24784v1, §§2.1 and 2.3, (2.10)–(2.16), in particular the sum-to-integral rule (2.12).
- F. Franchini, [*An introduction to integrable techniques in one-dimensional quantum systems*](https://arxiv.org/pdf/1609.02100v1), lecture notes, arXiv:1609.02100v1 (2016), §2.6, (2.38)–(2.46) at fixed particle density.
- J.-S. Caux, [*The Bethe Ansatz*](https://integrability.org/g_l_Le.html), notes dated 29 August 2026, (l.rg) and (l.le) for the occupied interval.
