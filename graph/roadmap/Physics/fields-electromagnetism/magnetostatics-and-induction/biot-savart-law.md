# The Biot–Savart law from the vector potential of a steady current

The magnetic field of a steady localized current density $j$, the curl of its vector potential $\tfrac{\mu_0}{4\pi}\int j/|x - y|$, is $\tfrac{\mu_0}{4\pi}\int j(y) \times (x - y)/|x - y|^3\, dy$.

Let $\mu_0 > 0$ and $j \in C_c^1(\mathbb R^3; \mathbb R^3)$ with $\nabla\cdot j = 0$. Define

$$A(x) = \frac{\mu_0}{4\pi} \int_{\mathbb R^3} \frac{j(y)}{|x - y|}\, dy .$$

Then $A$ is continuously differentiable on $\mathbb R^3$, $\nabla\cdot A = 0$, and

$$B(x) = \nabla\times A(x) = \frac{\mu_0}{4\pi} \int_{\mathbb R^3} \frac{j(y) \times (x - y)}{|x - y|^3}\, dy \qquad (x \in \mathbb R^3),$$

the integral converging absolutely. For a current $I$ in a closed $C^1$ curve $\Gamma$ (the limit of thin wires), the corresponding law is

$$B(x) = \frac{\mu_0 I}{4\pi} \oint_\Gamma \frac{ds \times (x - y)}{|x - y|^3}, \qquad x \notin \Gamma .$$

## Depends on

None.

## Proof depends on

None.

## Expansion

The formula for $B$ is differentiation under the integral sign, $\nabla_x \times (j(y)/|x - y|) = \nabla_x(1/|x - y|) \times j(y)$, but the kernel's derivative $|x - y|^{-2}$ is only locally integrable, so a page is needed for differentiating such weakly singular integrals (for example by writing $A = \frac{\mu_0}{4\pi}\int j(x - z)/|z|\, dz$ and differentiating $j$). The identity $\nabla\cdot A = 0$ needs that page plus an integration by parts using $\nabla\cdot j = 0$ and compact support. The thin-wire form needs a page on line integrals over closed curves as limits of volume currents. With these, a further page can show $\nabla\times B = \mu_0 j$, which also needs Poisson's equation for the Newtonian potential.

- Prove that for every $x\in\mathbb R^3$, $\nabla\times A(x)=\frac{\mu_0}{4\pi}\int_{\mathbb R^3}\nabla_x\frac{1}{|x-y|}\times j(y)\,dy$ (stated without proof in Feynman et al., 2010, §14-7, Eqs. (14.39)–(14.41)).
- Prove that for $x\neq y$, $\nabla_x\frac{1}{|x-y|}\times j(y)=\frac{j(y)\times(x-y)}{|x-y|^3}$ (Feynman et al., 2010, §14-7, Eqs. (14.41)–(14.42)).

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 14-2 and Section 14-7, Eqs. (14.39)–(14.43); free online edition, California Institute of Technology, [Chapter 14](https://www.feynmanlectures.caltech.edu/II_14.html).
