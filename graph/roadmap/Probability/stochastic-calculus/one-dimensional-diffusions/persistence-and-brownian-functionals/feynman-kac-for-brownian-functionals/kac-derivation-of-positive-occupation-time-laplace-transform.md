# Kac's Laplace transform of Brownian positive occupation time

Solving Kac's resolvent equation for the indicator potential $V(x) = \beta \mathbf{1}_{(0, \infty)}(x)$ yields the exact double Laplace transform $(\alpha(\alpha + \beta))^{-1/2}$ of the Brownian positive occupation time, providing a direct analytic proof of Lévy's arcsine law.

Let $(B_s)_{s \ge 0}$ be a standard real Brownian motion started at $x \in \mathbb{R}$, and let $\Gamma_t^+ = \int_0^t \mathbf{1}_{\{B_s > 0\}}\,ds$ be its positive occupation time up to $t \ge 0$. For every $\alpha > 0$ and $\beta \ge 0$, solving the Kac resolvent ODE with $V(x) = \beta \mathbf{1}_{(0, \infty)}(x)$, $C^1$ matching at $x = 0$, and boundedness at $\pm \infty$ gives

$$
\int_0^{\infty} e^{-\alpha t}\,\mathbb{E}_x\bigl[e^{-\beta \Gamma_t^+}\bigr]\,dt = \begin{cases} \dfrac{1}{\alpha + \beta} + \dfrac{\sqrt{\alpha + \beta} - \sqrt{\alpha}}{(\alpha + \beta)\sqrt{\alpha}}\,e^{-\sqrt{2(\alpha + \beta)}\,x}, & x \ge 0, \\[8pt] \dfrac{1}{\alpha} - \dfrac{\sqrt{\alpha + \beta} - \sqrt{\alpha}}{\alpha\sqrt{\alpha + \beta}}\,e^{\sqrt{2\alpha}\,x}, & x < 0, \end{cases}
$$

which simplifies at $x = 0$ to Kac's identity

$$
\int_0^{\infty} e^{-\alpha t}\,\mathbb{E}_0\bigl[e^{-\beta \Gamma_t^+}\bigr]\,dt = \frac{1}{\sqrt{\alpha(\alpha + \beta)}} \qquad (\alpha > 0,\ \beta \ge 0).
$$

Inverting in $(\alpha, \beta)$ recovers $\mathbb{P}_0(\Gamma_t^+ / t \le u) = \frac{2}{\pi} \arcsin(\sqrt{u})$ for $u \in [0, 1]$.

## Depends on

- [Kac's resolvent Feynman–Kac formula for Brownian functionals](feynman-kac-for-brownian-additive-functionals.md)

## Proof depends on

- [Kac's resolvent Feynman–Kac formula for Brownian functionals](feynman-kac-for-brownian-additive-functionals.md)

## Sources

- M. Kac, *On distributions of certain Wiener functionals*, Trans. Amer. Math. Soc. 65(1) (1949), 1–13, Section 3, [AMS](https://doi.org/10.1090/S0002-9947-1949-0027960-X).
- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Springer (1991), Chapter 4, Section 4.4, [Springer](https://doi.org/10.1007/978-1-4612-0949-2).
