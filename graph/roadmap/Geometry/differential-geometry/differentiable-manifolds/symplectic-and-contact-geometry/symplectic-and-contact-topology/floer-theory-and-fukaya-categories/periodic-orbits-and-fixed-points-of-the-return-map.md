# Periodic Hamiltonian orbits and fixed points of the return map

Let $(M,\omega)$ be a closed symplectic manifold. Take $S^1=\mathbb R/(2\pi\mathbb Z)$ and a smooth Hamiltonian $H:S^1\times M\to\mathbb R$. Write $\phi_H^t$ for the flow from time zero of $X_{H_t}$, with $\omega(X_{H_t},\cdot)=dH_t$.

Evaluation at zero gives a bijection

$$
\{\gamma:S^1\to M\text{ smooth}:\dot\gamma(t)=X_{H_t}(\gamma(t))\}
\longrightarrow \operatorname{Fix}(\phi_H^{2\pi}),\qquad \gamma\longmapsto\gamma(0).
$$

Its inverse sends $p$ to $t\mapsto\phi_H^t(p)$. In particular, the subset $\mathcal P(H)$ of contractible orbits (loops homotopic to a constant) injects into the fixed point set. The orbits here are parametrized loops, with no choice of capping disk.

If $I-d(\phi_H^{2\pi})_p$ is invertible at every fixed point $p$, the fixed point set is finite.

## Depends on

- [Symplectic manifold and symplectomorphism](../linear-and-local-symplectic-geometry/symplectic-manifold-and-symplectomorphism.md)
- [Hamiltonian vector fields and the symplectic Poisson bracket](../hamiltonian-dynamics-and-symplectic-symmetries/hamiltonian-vector-field-and-symplectic-poisson-bracket.md)
- [Homotopy of continuous maps](../../../../../../Topology/algebraic-topology/homotopy-theory/homotopy.md)

## Proof depends on

- [Hamiltonian isotopies and the Hamiltonian diffeomorphism group](../hamiltonian-dynamics-and-symplectic-symmetries/hamiltonian-diffeomorphism-group.md)

## Expansion

- Set up the time-dependent initial value problem on the real line with periodic coefficients. Check uniqueness and the return condition at the ends of one period.
- For finiteness, treat transversality of the graph to the diagonal and compactness of the fixed point set.

## Sources

- B. Filippenko and K. Wehrheim, [*A polyfold proof of the Arnold conjecture*](https://par.nsf.gov/servlets/purl/10335704), Selecta Math. (N.S.) 28 (2022), article 11, §1, equation (1) and the discussion of the return map and nondegeneracy, pp. 1–2.
