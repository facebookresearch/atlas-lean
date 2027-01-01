# Sharp asymptotics of capacities for reversible diffusions

Let $\Omega = \mathbb{R}^d$ and let $F \in C^3(\mathbb{R}^d)$ be confining, that is, $F(x) \to \infty$ as $|x| \to \infty$. Assume: $\liminf_{|x| \to \infty} |\nabla F(x)| = \infty$ and $\liminf_{|x| \to \infty} (|\nabla F(x)| - 2\Delta F(x)) = \infty$; $F$ has finitely many local minima, for any two local minima $x, y$ the gate $G(x, y)$, a minimal set of points at the height of the saddle between them that every minimal path from $x$ to $y$ meets, is unique and consists of finitely many isolated points; and the Hessian of $F$ is non-degenerate at every local minimum and every saddle point. Let $\varepsilon > 0$ and let $A,B$ be disjoint sufficiently small closed balls of radii at least $\varepsilon$ centred at distinct local minima, with $\mathrm{dist}(S(A,B), A \cup B) \ge \delta > 0$ for $\delta$ independent of $\varepsilon$, where $S(A,B)$ is the [set of saddle points](saddle-points-minimal-paths-gates.md) between $A$ and $B$. Assume that the capacitor $(A,B)$ is regular and that the Green kernel, the equilibrium potential and the equilibrium measure in its [capacity](capacity-equilibrium-potential-reversible-diffusion.md) are defined. If $S(A,B) = \{z_1^*, \dots, z_k^*\}$ with $F(z_1^*) = \dots = F(z_k^*)$, each $z_i^*$ with non-degenerate Hessian having unique negative eigenvalue $\lambda_1^*(z_i^*)$, then the capacity is $\mathrm{cap}_A(B) = e^{-F(z_1^*)/\varepsilon} (2\pi\varepsilon)^{d/2} (2\pi)^{-1} \sum_{i=1}^k |\lambda_1^*(z_i^*)| / \sqrt{|\det \nabla^2 F(z_i^*)|} (1 + O(\varepsilon^{1/2}|\ln\varepsilon|))$.

## Depends on

- [Capacity and equilibrium potential of a reversible diffusion](capacity-equilibrium-potential-reversible-diffusion.md)
- [Saddle points between two sets via minimal paths and gates](saddle-points-minimal-paths-gates.md)

## Proof depends on

- [Closed set](../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)

## Expansion

- Prove the estimate with the Dirichlet principle near the saddle points: the capacity is the infimum of $\varepsilon\int e^{-F(z)/\varepsilon}|\nabla h(z)|^2\,dz$ over the weakly differentiable functions $h$ with values in $[0,1]$, $h=1$ on $A$ and $h=0$ on $B$ (Bovier, Eckhoff, Gayrard and Klein, 2004, (2.14), (2.15) and Section 5, proof of Theorem 5.1).
- Determine under which hypotheses the same prefactor and the same relative error $O(\varepsilon^{1/2}|\ln\varepsilon|)$ hold for more general sets and domains, and prove it. The case in question: $\Omega\subseteq\mathbb R^d$ is open and connected and $F\in C^3(\Omega)$ satisfies the gate and Hessian conditions above, the growth conditions at infinity if $\Omega$ is unbounded, and $F(x_i)\to\infty$ for every sequence $x_i\in\Omega$ that converges to a point of $\partial\Omega$; $A,B\subset\mathbb R^d$ are disjoint [closed sets](../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md), each containing a closed ball of radius at least $\varepsilon$, with $\mathrm{dist}(S(A,B),A\cup B)\ge\delta>0$ for a $\delta$ independent of $\varepsilon$; and $S(A,B)$ is finite, with all its points at the same height and with a non-degenerate Hessian that has exactly one negative eigenvalue at each of them. The source proves the case of two balls of radius at least $\varepsilon$ centred at local minima that do not contain the saddle points, and remarks without proof that the precise form of the sets does not matter (Section 5, Theorem 5.1 and footnote 2, p. 414).

## Sources

- A. Bovier, M. Eckhoff, V. Gayrard and M. Klein, Metastability in reversible diffusion processes I: sharp asymptotics for capacities and exit times, J. Eur. Math. Soc. 6 (2004), <https://doi.org/10.4171/jems/14>: Section 3, Theorem 3.1, Eq. (3.1).
