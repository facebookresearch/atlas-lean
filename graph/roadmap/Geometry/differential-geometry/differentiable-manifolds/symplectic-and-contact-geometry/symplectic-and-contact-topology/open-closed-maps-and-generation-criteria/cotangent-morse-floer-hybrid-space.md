# Hybrid moduli space for the cotangent Morse–Floer comparison

Let $(Q,g)$ be a closed connected oriented Riemannian manifold, and use the quadratic mechanical Hamiltonian $H$ and its Lagrangian action $E$. Write $\pi:T^*Q\to Q$ for the projection, $\omega=d\lambda$ for the canonical symplectic form, and $X_H$ for the vector field specified by $\omega(X_H,\cdot)=-d_xH$, where the derivative is taken at fixed time. Choose either $D=S^1$ and the periodic domain of $E$, or $D=[0,1]$ and the fixed-end domain of $E$ for points $q_0,q_1\in Q$ that need not be distinct. Equip the chosen domain with a smooth strong Hilbert Riemannian metric $h$, and choose a smooth time-dependent $\omega$-compatible almost complex structure $J$, so that $\omega(\cdot,J\cdot)$ is a positive definite symmetric form. Let $a$ be a critical point of $E$ on that domain, and let $x:D\to T^*Q$ solve $\dot x=X_H(t,x)$, with $x(i)\in T^*_{q_i}Q$ for $i=0,1$ in the fixed-end case.

Fix $r>2$. The hybrid moduli space $\mathcal M^+(a,x)$ consists of maps $u:(0,\infty)\times D\to T^*Q$ that are smooth there and of Sobolev class $W^{1,r}$ on $(0,1)\times D$ near the boundary $s=0$. Write $u(0,\cdot)$ for the continuous boundary trace. Require

$$
\partial_su-J(t,u)(\partial_tu-X_H(t,u))=0\quad\text{for }s>0,\qquad u(s,\cdot)\longrightarrow x\text{ in }C^\infty(D)\text{ as }s\to\infty.
$$

In the fixed-end case require $u(s,i)\in T^*_{q_i}Q$ for every $s>0$ and $i=0,1$; this condition extends to $s=0$ by continuity. In both cases require that $\pi u(0,\cdot)=\eta(0)$ for a trajectory $\eta:(-\infty,0]\to\operatorname{dom}(E)$ satisfying $\eta'=-\nabla_hE(\eta)$ and converging to $a$ in the chosen Hilbert manifold as its parameter tends to $-\infty$. Here $\nabla_hE$ is determined by pairing with tangent vectors via $h$ to obtain $dE$.

## Depends on

- [Lagrangian action of a quadratic mechanical Hamiltonian](quadratic-cotangent-lagrangian-action.md)
- [Canonical symplectic structure on a cotangent bundle](../linear-and-local-symplectic-geometry/canonical-symplectic-structure-on-cotangent-bundle.md)
- [Symplectic action functional and Floer's equation](../floer-theory-and-fukaya-categories/symplectic-action-functional-and-floer-equation.md)

## Proof depends on

None.

## Sources

- A. Abbondandolo and M. Schwarz, On the Floer homology of cotangent bundles, Communications on Pure and Applied Mathematics 59 (2006), doi:10.1002/cpa.20090, arXiv:math/0408280v2, Introduction, equation (1) and p. 4 (periodic hybrid space); Lemma 1.7, p. 18 (half-strip regularity); §3, Theorem 3.1 (fixed-end hybrid construction).
