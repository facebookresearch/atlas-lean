# Retarded potentials solve Maxwell's equations

For smooth charge and current densities that conserve charge and stay in a bounded region, the retarded potentials, Coulomb-type integrals of the sources at the retarded time $t - |x - y|/c$, obey the Lorenz condition and give fields solving Maxwell's equations.

Let $c > 0$, $\epsilon_0 > 0$, $K \subset \mathbb R^3$ compact, and $\rho \in C^\infty(\mathbb R^3\times\mathbb R)$, $j \in C^\infty(\mathbb R^3\times\mathbb R; \mathbb R^3)$ vanish for $y \notin K$ and satisfy $\partial_t\rho + \nabla\cdot j = 0$. Define

$$\phi(x, t) = \frac{1}{4\pi\epsilon_0}\int_{\mathbb R^3} \frac{\rho(y, t - |x - y|/c)}{|x - y|}\, dy, \qquad A(x, t) = \frac{1}{4\pi\epsilon_0 c^2}\int_{\mathbb R^3} \frac{j(y, t - |x - y|/c)}{|x - y|}\, dy .$$

Then $\phi$ and $A$ are smooth, satisfy the Lorenz condition $\nabla\cdot A + c^{-2}\partial_t\phi = 0$ and the wave equations $\nabla^2\phi - c^{-2}\partial_t^2\phi = -\rho/\epsilon_0$, $\nabla^2 A - c^{-2}\partial_t^2 A = -j/(\epsilon_0 c^2)$, and therefore $E = -\nabla\phi - \partial_t A$, $B = \nabla\times A$ satisfy all four Maxwell equations with sources $\rho$, $j$.

## Depends on

None.

## Proof depends on

- [Maxwell's equations in the Lorenz gauge are wave equations for the potentials](lorenz-gauge-wave-equations.md)

## Expansion

Two prerequisites need pages: (1) Kirchhoff's retarded solution: for a smooth source $s$ supported in $K\times\mathbb R$, $\psi(x, t) = \int s(y, t - |x - y|/c)/(4\pi|x - y|)\, dy$ is smooth and solves $\nabla^2\psi - c^{-2}\partial_t^2\psi = -s$ (the retarded Green function of the wave operator in three space dimensions, for sources unbounded in time); (2) the Lorenz condition for the retarded integrals, by differentiating under the integral, integrating by parts in $y$ and using charge conservation at the retarded time. The source obtains (1) by superposing spherical waves from point sources. Applied to a point dipole these potentials give the oscillating-dipole fields, and applied to a point charge the Liénard–Wiechert potentials; each is a further page.

- Prove that for every $C^2$ function $f\colon\mathbb R\to\mathbb R$, the function $\psi(x,t)=f(t-|x|/c)/|x|$ satisfies $\nabla^2\psi-c^{-2}\partial_t^2\psi=0$ for $x\neq0$ (Feynman et al., 2010, §20-4, Eqs. (20.31)–(20.35)).
- Prove that for every $s\in C^\infty(\mathbb R^3\times\mathbb R)$ vanishing for $y\notin K$, the function $\psi(x,t)=\int_{\mathbb R^3}s(y,t-|x-y|/c)/(4\pi|x-y|)\,dy$ satisfies $\nabla^2\psi-c^{-2}\partial_t^2\psi=-s$ (stated without proof in Feynman et al., 2010, §21-3, Eq. (21.14)).

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 21-2 and Section 21-3, Eqs. (21.14)–(21.16); free online edition, California Institute of Technology, [Chapter 21](https://www.feynmanlectures.caltech.edu/II_21.html).
