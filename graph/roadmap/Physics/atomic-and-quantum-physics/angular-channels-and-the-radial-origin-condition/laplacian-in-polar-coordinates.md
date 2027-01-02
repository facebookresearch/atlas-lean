# Radial and angular terms of the Laplacian

Let $f$ be a smooth compactly supported complex-valued function on $\mathbb R^3$ and let $\Delta f=\sum_{i=1}^3\partial_{x_i}^2 f$. On $Q=(0,\infty)\times(0,\pi)\times(0,2\pi)$ define $F:Q\to\mathbb R^3$ by

$$
F(r,\theta,\varphi)=(r\sin\theta\cos\varphi,\ r\sin\theta\sin\varphi,\ r\cos\theta).
$$

Writing $g=f\circ F$, the negative Laplacian satisfies on $Q$

$$
(-\Delta f)\circ F=-\frac{1}{r^2}\partial_r\bigl(r^2\partial_r g\bigr)+\frac{1}{r^2}\mathcal A g,
\qquad
\mathcal A g=-\frac{1}{\sin\theta}\partial_\theta\bigl(\sin\theta\,\partial_\theta g\bigr)-\frac{1}{\sin^2\theta}\partial_\varphi^2 g.
$$

Here $\mathcal A$ is the negative angular Laplacian on the unit sphere in these coordinates, acting at fixed $r$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, 2nd ed., American Mathematical Society, Graduate Studies in Mathematics 157 (2014), ISBN 978-1-4704-1704-8, §10.2, coordinate map (10.16), kinetic term of (10.18), and angular expression (10.19), p. 260.
