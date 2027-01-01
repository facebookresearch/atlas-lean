# Capacity and equilibrium potential of a reversible diffusion

Let $\Omega\subseteq\mathbb R^d$ be open, let $F\in C^2(\Omega)$, and let $\varepsilon > 0$. Consider the [linear](../../../Algebra/modules/linear-map.md) elliptic operator $L_\varepsilon = -\varepsilon e^{F/\varepsilon} \nabla \cdot e^{-F/\varepsilon} \nabla = -\varepsilon \Delta + (\nabla F, \nabla)$, as a differential expression on $C^2(\Omega)$. The diffusion has formal generator $-L_\varepsilon$; for the Dirichlet realization the killed semigroup is denoted $e^{-tL_\varepsilon}$. Call a set regular when its complement is a region with continuously differentiable boundary.

For $\lambda \in \mathbb{C}$ such that $L_\varepsilon - \lambda$ with Dirichlet boundary conditions on $\Omega$ has an inverse given by an integral kernel, the Dirichlet Green function $G^{\Omega}_\lambda(x, y)$ is that kernel, so that for compactly supported continuous $g$ the solution of $(L_\varepsilon - \lambda)f = g$ in $\Omega$ with $f = 0$ on $\Omega^c$ is $f(x) = \int_\Omega G^{\Omega}_\lambda(x, y) g(y)\,dy$.

For the capacitor, let $A, D \subset \mathbb{R}^d$ be disjoint regular plates and let $\lambda\in\mathbb C$. For the potential, $F$ has to be defined and $C^2$ on $(A\cup D)^c$; for the charge and the capacity, on $D^c$, which contains $A$. When the problem $(L_\varepsilon - \lambda)h = 0$ in $(A \cup D)^c$ with $h = 1$ on $A$ and $h = 0$ on $D$ has exactly one solution, that solution is the equilibrium potential $h^\lambda_{A,D}$ of the capacitor $(A, D)$. When the Green function $G^{D^c}_\lambda$ exists and there is exactly one measure $e$ on $\partial A$, complex if $\lambda$ is not real, with, for $x$ outside both plates, $h^\lambda_{A,D}(x) = \int_{\partial A} G^{D^c}_\lambda(x, y)\, e(dy)$, that measure is the equilibrium measure $e^\lambda_{A,D}$; thus, for $x$ outside both plates, $h^\lambda_{A,D}(x) = \int_{\partial A} G^{D^c}_\lambda(x, y)\, e^\lambda_{A,D}(dy)$. The $\lambda$-capacity is $\mathrm{cap}^\lambda_A(D) = \int_{\partial A} e^{-F(y)/\varepsilon}\, e^\lambda_{A,D}(dy)$, when this integral is defined; for $\lambda = 0$ this is the capacity $\mathrm{cap}_A(D)$, with $h_{A,D} = h^0_{A,D}$ and $e_{A,D} = e^0_{A,D}$.

## Depends on

- [Linear map](../../../Algebra/modules/linear-map.md)

## Proof depends on

None.

## Sources

- A. Bovier, M. Eckhoff, V. Gayrard and M. Klein, Metastability in reversible diffusion processes I: sharp asymptotics for capacities and exit times, J. Eur. Math. Soc. 6 (2004), <https://doi.org/10.4171/jems/14>: Section 2, Eqs. (2.1)-(2.4), (2.9)-(2.10), (2.13).
