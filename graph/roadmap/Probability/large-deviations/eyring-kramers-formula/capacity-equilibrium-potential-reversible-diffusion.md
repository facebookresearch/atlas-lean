# Capacity and equilibrium potential of a reversible diffusion

Let $\Omega \subseteq \mathbb{R}^d$ be open and $F \in C^2(\Omega)$, and let $\varepsilon > 0$. The generator is the [linear](../../../Algebra/modules/linear-map.md) elliptic operator $L_\varepsilon = -\varepsilon e^{F/\varepsilon} \nabla \cdot e^{-F/\varepsilon} \nabla = -\varepsilon \Delta + (\nabla F, \nabla)$, with initial domain $C^2(\Omega)$. It is symmetric on $L^2(\Omega, e^{-F/\varepsilon}\,dx)$ with Dirichlet boundary conditions, so $e^{-F/\varepsilon}\,dx$ is the reversible invariant measure with respect to Lebesgue measure. Call a set regular when its complement is a region with continuously differentiable boundary.

For $\lambda \in \mathbb{C}$, the Dirichlet Green function $G^{\Omega}_\lambda(x, y)$ is the kernel of the inverse of $L_\varepsilon - \lambda$ with Dirichlet boundary conditions, so that for compactly supported continuous $g$ the solution of $(L_\varepsilon - \lambda)f = g$ in $\Omega$ with $f = 0$ on $\Omega^c$ is $f(x) = \int_\Omega G^{\Omega}_\lambda(x, y) g(y)\,dy$.

Let $A, D \subset \mathbb{R}^d$ be regular with $(A \cup D)^c \subset \mathrm{dom}(F)$. The equilibrium potential of the capacitor $(A, D)$ is the function $h^\lambda_{A,D}$ solving $(L_\varepsilon - \lambda)h^\lambda_{A,D} = 0$ in $(A \cup D)^c$ with $h^\lambda_{A,D} = 1$ on $A$ and $h^\lambda_{A,D} = 0$ on $D$, unique when $\lambda$ is not in the Dirichlet spectrum of $L_\varepsilon$ on $(A \cup D)^c$. The equilibrium measure $e^\lambda_{A,D}$ is the unique measure on $\partial A$ with $h^\lambda_{A,D}(x) = \int_{\partial A} G^{D^c}_\lambda(x, y)\, e^\lambda_{A,D}(dy)$. The $\lambda$-capacity is $\mathrm{cap}^\lambda_A(D) = \int_{\partial A} e^{-F(y)/\varepsilon}\, e^\lambda_{A,D}(dy)$; for $\lambda = 0$ this is the capacity $\mathrm{cap}_A(D)$, with $h_{A,D} = h^0_{A,D}$ and $e_{A,D} = e^0_{A,D}$.

## Depends on

- [Linear map](../../../Algebra/modules/linear-map.md)

## Proof depends on

None.

## Sources

- A. Bovier, M. Eckhoff, V. Gayrard and M. Klein, Metastability in reversible diffusion processes I: sharp asymptotics for capacities and exit times, J. Eur. Math. Soc. 6 (2004), <https://doi.org/10.4171/jems/14>: Section 2, Eqs. (2.1)-(2.4), (2.9)-(2.10), (2.13).
