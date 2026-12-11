# Electrostatic energy of a uniformly charged ball

The energy needed to assemble charge $Q$ uniformly in a ball of radius $R$ is $\tfrac35 Q^2/(4\pi\epsilon_0 R)$, whether computed as $\tfrac12\int\rho\phi$ or as the field energy $\tfrac{\epsilon_0}{2}\int |E|^2$.

Let $R > 0$, $Q \in \mathbb R$, $\rho = 3Q/(4\pi R^3)$ on $\overline B(0, R) \subset \mathbb R^3$ and $0$ outside, with Coulomb potential $\phi$ and field $E = -\nabla\phi$. Then

$$U = \frac12 \int_{\mathbb R^3} \rho\, \phi \, dV = \frac{\epsilon_0}{2} \int_{\mathbb R^3} |E|^2\, dV = \frac35\, \frac{Q^2}{4\pi\epsilon_0 R} .$$

Of the field energy, $Q^2/(40\pi\epsilon_0 R)$ lies inside the ball and $Q^2/(8\pi\epsilon_0 R)$ outside. Equivalently, bringing up successive shells from infinity, the shell of charge $dQ$ at radius $r$ costs $Q_r\, dQ/(4\pi\epsilon_0 r)$ with $Q_r = Q r^3/R^3$, and these sum to $U = 4\pi\rho^2 R^5/(15\epsilon_0)$, the same number.

As $R \to 0$ with $Q \ne 0$ fixed, $U \to \infty$: a point charge has infinite electrostatic self-energy.

## Depends on

None.

## Proof depends on

- [Electric field of a uniformly charged ball](field-of-a-uniformly-charged-ball.md)

## Expansion

Insert the interior potential $\phi = Q(3 - r^2/R^2)/(8\pi\epsilon_0 R)$ and integrate in spherical shells: $\int_0^R (3 - r^2/R^2)\, 4\pi r^2\, dr = 16\pi R^3/5$. For the field form, integrate $|E|^2$ over $r < R$ and $r > R$ separately. The shell-by-shell form integrates $4\pi\rho^2 r^4/(3\epsilon_0)$ from $0$ to $R$.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 8-1, Eqs. (8.4)–(8.7); free online edition, California Institute of Technology, [Chapter 8](https://www.feynmanlectures.caltech.edu/II_08.html).
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 28-1 (the infinite energy of a point charge); free online edition, California Institute of Technology, [Chapter 28](https://www.feynmanlectures.caltech.edu/II_28.html).
