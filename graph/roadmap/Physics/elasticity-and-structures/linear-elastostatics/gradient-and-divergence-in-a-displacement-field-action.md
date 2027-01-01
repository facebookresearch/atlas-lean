# Gradient and divergence in a displacement-field action

Let $u(t,x)\in\mathbb R^3$ be a smooth displacement on a bounded open spatial region over a finite time interval, and $f$ a smooth vector load. Use real constants $\rho$, $a$, $b$, and let $|Du|^2=\sum_{i,j}(\partial_j u_i)^2$. For the action with density

$$\mathcal L=\tfrac12\rho|u_t|^2-\tfrac12 a|Du|^2-\tfrac12 b(\operatorname{div}u)^2+f\cdot u,$$

stationarity — vanishing of the derivative at $s = 0$ of the action $s \mapsto \int(\mathcal{L}(u+sv)-\mathcal{L}(u))$ — under all smooth variations supported in the spacetime interior is equivalent to

$$\rho u_{tt}=a\Delta u+b\nabla(\operatorname{div}u)+f,$$

where $\Delta$ acts componentwise as the divergence of the gradient. The momentum density is $\pi=\rho u_t$ and the Hamiltonian density, evaluated at that velocity, is

$$\pi\cdot u_t-\mathcal L=\tfrac12\rho|u_t|^2+\tfrac12 a|Du|^2+\tfrac12 b(\operatorname{div}u)^2-f\cdot u.$$

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=331), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §10.5.2, (10.5.19)–(10.5.22), p. 320, and Example 10.5.4, (10.5.30)–(10.5.32), p. 321. The ordered sum of squared spatial derivatives in the density is specified again in §14.1.2, Example 14.1.2, (14.1.14)–(14.1.15), pp. 395–396, for the unit-density unforced equation.
