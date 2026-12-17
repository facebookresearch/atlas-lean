# Sharp asymptotics of capacities for reversible diffusions

Let $\Omega \subseteq \mathbb{R}^d$ be open and connected and $F \in C^3(\Omega)$, and assume: if $\Omega$ is unbounded, $\liminf_{|x| \to \infty} |\nabla F(x)| = \infty$ and $\liminf_{|x| \to \infty} (|\nabla F(x)| - 2\Delta F(x)) = \infty$; $F$ has finitely many local minima, for any two local minima $x, y$ the gate $G(x, y)$, a minimal set of points at the height of the saddle between them that every minimal path from $x$ to $y$ meets, is unique and consists of finitely many isolated points, and the Hessian of $F$ is non-degenerate at every local minimum and every saddle point; and $F(x_i) \to \infty$ for every sequence $x_i \in \Omega$ converging to a point of $\partial\Omega$. Let $\varepsilon > 0$ and let $A, B \subset \mathbb{R}^d$ be closed with $\mathrm{dist}(S(A,B), A \cup B) \ge \delta > 0$ for $\delta$ independent of $\varepsilon$, and with $A$ and $B$ each containing a closed ball of radius at least $\varepsilon$, where $S(A,B)$ is the [set of saddle points](saddle-points-minimal-paths-gates.md) between $A$ and $B$. If $S(A,B) = \{z_1^*, \dots, z_k^*\}$ with $F(z_1^*) = \dots = F(z_k^*)$, each $z_i^*$ with non-degenerate Hessian having unique negative eigenvalue $\lambda_1^*(z_i^*)$, then the [capacity](capacity-equilibrium-potential-reversible-diffusion.md) is $\mathrm{cap}_A(B) = e^{-F(z_1^*)/\varepsilon} (2\pi\varepsilon)^{d/2} (2\pi)^{-1} \sum_{i=1}^k |\lambda_1^*(z_i^*)| / \sqrt{|\det \nabla^2 F(z_i^*)|} (1 + O(\varepsilon^{1/2}|\ln\varepsilon|))$.

## Depends on

- [Capacity and equilibrium potential of a reversible diffusion](capacity-equilibrium-potential-reversible-diffusion.md)
- [Saddle points between two sets via minimal paths and gates](saddle-points-minimal-paths-gates.md)

## Proof depends on

- [Closed set](../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)

## Expansion

- Prove that the capacity asymptotics of the statement extend from the case of two balls of radius at least $\varepsilon$ centred at local minima, whose saddle set is not contained in the balls, to [closed sets](../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md) $A$ and $B$ satisfying the hypotheses (stated without proof in Bovier, Eckhoff, Gayrard and Klein, 2004, Section 5, footnote to Theorem 5.1).

## Sources

- A. Bovier, M. Eckhoff, V. Gayrard and M. Klein, Metastability in reversible diffusion processes I: sharp asymptotics for capacities and exit times, J. Eur. Math. Soc. 6 (2004), <https://doi.org/10.4171/jems/14>: Section 3, Theorem 3.1, Eq. (3.1).
