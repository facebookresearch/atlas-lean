# Lagrangian action of a quadratic mechanical Hamiltonian

Let $(Q,g)$ be a closed Riemannian manifold, let $S^1=\mathbb R/\mathbb Z$, and let $V:S^1\times Q\to\mathbb R$ be smooth. For $q\in Q$ and $p\in T_q^*Q$, set $H(t,q,p)=\tfrac12|p|_{g^*}^2+V(t,q)$, where $g^*$ is the dual metric. The Lagrangian action associated to $H$ is the functional on $W^{1,2}([0,1],Q)$, the absolutely continuous paths with square-integrable speed, given by integrating its fiberwise Legendre dual:

$$
E(\gamma)=\int_0^1 L(t,\gamma(t),\dot\gamma(t))\,dt,\qquad
L(t,q,v)=\max_{p\in T_q^*Q}\{p(v)-H(t,q,p)\}=\tfrac12|v|_g^2-V(t,q),\quad v\in T_qQ.
$$

The periodic domain is the subspace with $\gamma(0)=\gamma(1)$. For prescribed points $q_0,q_1\in Q$, the fixed-end domain is the subspace with $\gamma(0)=q_0$ and $\gamma(1)=q_1$; the points may coincide.

## Depends on

- [Canonical symplectic structure on a cotangent bundle](../linear-and-local-symplectic-geometry/canonical-symplectic-structure-on-cotangent-bundle.md)

## Proof depends on

None.

## Sources

- A. Abbondandolo and M. Schwarz, On the Floer homology of cotangent bundles, Communications on Pure and Applied Mathematics 59 (2006), doi:10.1002/cpa.20090, Introduction, arXiv:math/0408280v2, pp. 2–3 and 5.
- A. Abbondandolo and M. Schwarz, Floer homology of cotangent bundles and the loop product, Geometry & Topology 14 (2010), doi:10.2140/gt.2010.14.1569, Introduction, p. 1570, and §2.1, p. 1583.
