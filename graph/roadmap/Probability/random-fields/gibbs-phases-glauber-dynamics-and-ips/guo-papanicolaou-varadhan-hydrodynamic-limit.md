# Guo-Papanicolaou-Varadhan hydrodynamic limit for gradient systems

For gradient interacting diffusions, the empirical density under diffusive scaling converges to the solution of a nonlinear diffusion equation; the proof introduced the entropy method.

**Theorem (Guo–Papanicolaou–Varadhan).** Let $V:\mathbb R\to\mathbb R$ be smooth with $V''$ bounded and $\inf V''>0$, and for $N\ge1$ consider the Ginzburg–Landau dynamics on $\mathbb T_N=\mathbb Z/N\mathbb Z$: diffusions $(\phi_x)_{x\in\mathbb T_N}$ with generator $\frac{N^2}{2}\sum_{x}\bigl(\partial_{\phi_{x+1}}-\partial_{\phi_x}\bigr)^2-\frac{N^2}{2}\sum_x\bigl(V'(\phi_{x+1})-V'(\phi_x)\bigr)\bigl(\partial_{\phi_{x+1}}-\partial_{\phi_x}\bigr)$. For $\lambda\in\mathbb R$ let $Z(\lambda)=\int_{\mathbb R}e^{\lambda\phi-V(\phi)}d\phi$ and $\nu_\lambda(d\phi)=Z(\lambda)^{-1}e^{\lambda\phi-V(\phi)}d\phi$ be the one-site Gibbs laws, with mean $R(\lambda)=\int\phi\,\nu_\lambda(d\phi)=(\log Z)'(\lambda)$; $R$ is a smooth increasing bijection of $\mathbb R$, and $\Phi=R^{-1}$ is the chemical potential as a function of the density. Let $\rho_0:\mathbb T\to\mathbb R$, $\mathbb T=\mathbb R/\mathbb Z$, be smooth, and let the initial law of $(\phi_x)_{x\in\mathbb T_N}$ be the product measure $\bigotimes_x\nu_{\Phi(\rho_0(x/N))}$. Then for every $t\ge0$ and every continuous $G:\mathbb T\to\mathbb R$,

$$\frac1N\sum_{x\in\mathbb T_N}G(x/N)\,\phi_x(t)\xrightarrow{\ \Pr\ }\int_{\mathbb T}G(u)\rho(t,u)\,du,\qquad \partial_t\rho=\tfrac12\partial_u^2\Phi(\rho),\quad\rho(0,\cdot)=\rho_0 .$$

## Expansion

Compute the time derivative of the relative entropy of the law at time t with respect to the product measure with constant chemical potential, and obtain the entropy bound of order N together with a bound on the time-integrated Dirichlet form of the density. Use the entropy inequality, a consequence of the Donsker-Varadhan variational formula for relative entropy, to transfer exponential estimates from the invariant measure to the dynamics. Prove the one-block and two-block replacement estimates for the continuous-spin gradient dynamics, which replace local averages of V'(phi_x) by Phi of mesoscopic empirical densities using the equivalence of ensembles for the one-site Gibbs laws. Show tightness of the empirical density process and identify limit points as weak solutions of the nonlinear diffusion equation, whose uniqueness gives convergence.

## Depends on

None.

## Proof depends on

- [Donsker–Varadhan variational formula](../../../InformationTheory/information-inequalities/donsker-varadhan-variational-formula/kl-div-eq-i-sup.md)

## Sources

- M. Z. Guo, G. C. Papanicolaou and S. R. S. Varadhan, Nonlinear diffusion limit for a system with nearest neighbor interactions, Communications in Mathematical Physics 118 (1988), 31-59, <https://doi.org/10.1007/BF01218476>.
- C. Kipnis and C. Landim, Scaling Limits of Interacting Particle Systems, Springer (1999), Chapter 5, <https://doi.org/10.1007/978-3-662-03752-2>.
