# Maxwell's equations in the Lorenz gauge are wave equations for the potentials

Fields written through potentials, $E = -\nabla\phi - \partial_t A$ and $B = \nabla\times A$, satisfy the two homogeneous Maxwell equations identically; when the potentials obey the Lorenz condition the other two become inhomogeneous wave equations for $\phi$ and $A$.

Let $c > 0$, $\epsilon_0 > 0$, $\phi \in C^2(\mathbb R \times \mathbb R^3)$, $A \in C^2(\mathbb R \times \mathbb R^3; \mathbb R^3)$, and let $\rho$, $j$ be given functions. Put $E = -\nabla\phi - \partial_t A$ and $B = \nabla\times A$. Then $\nabla\cdot B = 0$ and $\nabla\times E = -\partial_t B$ everywhere. If moreover the Lorenz condition

$$\nabla\cdot A + \frac{1}{c^2}\frac{\partial\phi}{\partial t} = 0$$

holds everywhere, then

$$\nabla\cdot E = \frac{\rho}{\epsilon_0} \iff \nabla^2\phi - \frac{1}{c^2}\frac{\partial^2\phi}{\partial t^2} = -\frac{\rho}{\epsilon_0}, \qquad c^2\,\nabla\times B - \frac{\partial E}{\partial t} = \frac{j}{\epsilon_0} \iff \nabla^2 A - \frac{1}{c^2}\frac{\partial^2 A}{\partial t^2} = -\frac{j}{\epsilon_0 c^2}.$$

For $\psi \in C^3$, the gauge transform $(\phi - \partial_t\psi,\ A + \nabla\psi)$ gives the same $E$ and $B$, and it preserves the Lorenz condition if and only if $\nabla^2\psi - c^{-2}\partial_t^2\psi = 0$.

## Expansion

The homogeneous equations are $\nabla\cdot(\nabla\times A) = 0$ and $\nabla\times\nabla\phi = 0$ (equality of mixed second partials). Substituting the potentials gives $-\nabla^2\phi - \partial_t\nabla\cdot A = \rho/\epsilon_0$ and, with $\nabla\times\nabla\times A = \nabla(\nabla\cdot A) - \nabla^2 A$, the source's Eq. (18.22); the Lorenz condition removes the gradient terms. The source writes $\mu_0 = 1/(\epsilon_0 c^2)$ throughout.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 18-6, Eqs. (18.16)–(18.26); free online edition, California Institute of Technology, [Chapter 18](https://www.feynmanlectures.caltech.edu/II_18.html). Section 18-6 gives the gauge transformation (18.20) and the Lorenz condition (18.23); it does not state the residual-gauge equivalence, which follows by substituting the former into the latter.
