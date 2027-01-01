# Jeans theorem for collisionless equilibria

A time-independent distribution function of a collisionless stellar system in a static potential is exactly a nonnegative function that is constant along orbits, so every steady state is a function of the integrals of motion, and every nonnegative $C^1$ composition of integrals is a steady state. When almost all orbits are regular with non-resonant frequencies, the strong form says the steady states are functions of the three action integrals alone.

Setting: Let $\Phi\in C^2(\mathbb R^3)$ be a static potential whose Hamiltonian flow $\varphi_t$ of $H(\mathbf x,\mathbf v)=\frac12|\mathbf v|^2+\Phi(\mathbf x)$ is complete. A distribution function $f\ge0$ is a steady solution of the collisionless Boltzmann (Vlasov) equation if

$$
\mathbf v\cdot\nabla_{\mathbf x}f-\nabla\Phi\cdot\nabla_{\mathbf v}f=0.
$$

A function $I(\mathbf x,\mathbf v)$ is an integral of motion if $I\circ\varphi_t=I$ for all $t$.

**Theorem (Jeans 1915; Lynden-Bell 1962).**

1. A nonnegative function $f\in C^1(\mathbb R^6)$ is a steady solution if and only if $f\circ\varphi_t=f$ for all $t$. In particular, if $I_1,\dots,I_k$ are $C^1$ integrals of motion and $F\in C^1(\mathbb R^k)$ is such that $f=F(I_1,\dots,I_k)$ is nonnegative, then $f$ is a steady solution.
2. If $\Phi$ is spherically symmetric, every nonnegative $f\in C^1(\mathbb R^6)$ of the form $f=F(E,|\mathbf L|)$ with $E=H$ and $\mathbf L=\mathbf x\times\mathbf v$ is a steady solution ($|\mathbf L|$ itself need not be differentiable at zero angular momentum), and one of the form $f=F(E)$ has an isotropic velocity distribution at each point.
3. Strong form: suppose that on an invariant region $\mathcal R$ the flow is integrable with action-angle variables $(\mathbf J,\boldsymbol\theta)\in\mathcal A\times\mathbb T^3$ and frequencies $\boldsymbol\omega(\mathbf J)$ that are non-resonant for almost every $\mathbf J$. Then every $f\in L^1_{\mathrm{loc}}(\mathcal R)$ that is a weak steady solution coincides almost everywhere on $\mathcal R$ with a function $F(\mathbf J)$ of the actions alone.

## Depends on

- [Liouville theorem for Hamiltonian flows](../../classical-mechanics/hamiltonian-and-lagrangian-mechanics/liouville-theorem-for-hamiltonian-flows.md)

## Proof depends on

- [Liouville theorem for Hamiltonian flows](../../classical-mechanics/hamiltonian-and-lagrangian-mechanics/liouville-theorem-for-hamiltonian-flows.md)

## Expansion

1. Write the characteristic system $\dot{\mathbf x}=\mathbf v$, $\dot{\mathbf v}=-\nabla\Phi$ and show that the left side of the steady equation is $\frac{d}{dt}f(\varphi_t(\mathbf x,\mathbf v))$ at $t=0$.
2. Conclude that a nonnegative $C^1$ function is steady if and only if it is invariant under the flow, and apply the chain rule to functions of integrals.
3. Verify that $E$ and $\mathbf L$ are integrals for spherical potentials, and compute the velocity moments of $F(E)$ to show isotropy.
4. Use Liouville's theorem to show that the flow preserves Lebesgue measure, so weak steady solutions are flow-invariant elements of $L^1_{\mathrm{loc}}$.
5. In action-angle variables the flow is $\boldsymbol\theta\mapsto\boldsymbol\theta+t\boldsymbol\omega(\mathbf J)$; prove by Fourier series in $\boldsymbol\theta$ that an invariant function is, for almost every $\mathbf J$ with non-resonant frequencies, almost everywhere independent of $\boldsymbol\theta$ on the torus of $\mathbf J$.

## Sources

- J. Binney and S. Tremaine, Galactic Dynamics, 2nd edition, Princeton University Press, 2008. ISBN 978-0-691-13027-9. Section 4.2 "Jeans theorems" (weak and strong Jeans theorems) and Section 3.5 "Angle-action variables".
