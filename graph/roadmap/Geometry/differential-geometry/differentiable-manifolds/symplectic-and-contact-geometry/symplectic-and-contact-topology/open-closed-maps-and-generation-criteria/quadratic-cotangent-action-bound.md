# Sharp action bound for a cotangent lift

Let $H$ be the quadratic mechanical Hamiltonian of a smooth time-periodic potential on a closed Riemannian manifold $(Q,g)$, and let $E$ be its Lagrangian action. For $\gamma\in W^{1,2}([0,1],Q)$ and any continuous covector field $p$ along $\gamma$, meaning $p(t)\in T_{\gamma(t)}^*Q$ for every $t\in[0,1]$, put $x(t)=(\gamma(t),p(t))$. The Hamiltonian action of this lift is given by the integral below and satisfies

$$
\mathcal A_H(x)=\int_0^1\bigl(p(t)[\dot\gamma(t)]-H(t,\gamma(t),p(t))\bigr)\,dt\le E(\gamma).
$$

Equality holds exactly when $p(t)=g_{\gamma(t)}(\dot\gamma(t),\cdot)$ for almost every $t\in[0,1]$. If $\gamma$ is $C^1$, equality holds exactly when this identity holds for every $t\in[0,1]$.

## Depends on

- [Lagrangian action of a quadratic mechanical Hamiltonian](quadratic-cotangent-lagrangian-action.md)
- [Canonical symplectic structure on a cotangent bundle](../linear-and-local-symplectic-geometry/canonical-symplectic-structure-on-cotangent-bundle.md)
- [Symplectic action functional and Floer's equation](../floer-theory-and-fukaya-categories/symplectic-action-functional-and-floer-equation.md)

## Proof depends on

None.

## Sources

- A. Abbondandolo and M. Schwarz, On the Floer homology of cotangent bundles, Communications on Pure and Applied Mathematics 59 (2006), doi:10.1002/cpa.20090, Introduction, arXiv:math/0408280v2, pp. 1–4, fiberwise Legendre maximum and the action comparison used in (5).
