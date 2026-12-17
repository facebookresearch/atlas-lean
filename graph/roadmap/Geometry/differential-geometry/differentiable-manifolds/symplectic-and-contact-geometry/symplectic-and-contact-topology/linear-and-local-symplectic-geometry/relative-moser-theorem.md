# Relative Moser isotopy theorem

If two symplectic forms on a manifold agree pointwise along a compact submanifold, then they are locally symplectomorphic on neighborhoods of that submanifold via a diffeomorphism fixing the submanifold pointwise.

Let $M$ be a smooth manifold of dimension $2n$ ($n \ge 1$), let $Q \subset M$ be a compact embedded submanifold without boundary, and let $\omega_0, \omega_1$ be symplectic forms on $M$ such that $(\omega_0)_p = (\omega_1)_p$ on $T_p M \times T_p M$ for every $p \in Q$.

Then there exist open neighborhoods $U_0$ and $U_1$ of $Q$ in $M$ and a diffeomorphism $\psi : U_0 \to U_1$ such that $\psi|_Q = \operatorname{id}_Q$ and $\psi^*\omega_1 = \omega_0$ on $U_0$.

On a tubular neighborhood $U$ of $Q$ retracting smoothly onto $Q$, the relative Poincaré lemma yields a smooth $1$-form $\sigma$ on $U$ vanishing along $Q$ with $d\sigma = \omega_1 - \omega_0$. Shrinking $U$ so that $\omega_t = (1-t)\omega_0 + t\omega_1$ remains nondegenerate on $U$ for all $t \in [0, 1]$, the vector field $X_t$ defined by $\iota_{X_t}\omega_t = -\sigma$ vanishes on $Q$, so its time-$1$ flow exists on a smaller neighborhood $U_0 \subseteq U$ of $Q$.

## Depends on

- [Symplectic manifold and symplectomorphism](symplectic-manifold-and-symplectomorphism.md)
- [Symplectic vector fields and Cartan's magic formula](symplectic-vector-field-and-cartan-formula.md)
- [Smooth retraction onto a closed embedded manifold in $\mathbb{R}^n$](../../../differential-topology/tubular-smooth-retraction.md)
- [Local primitives of closed forms](../../../differential-forms-and-integration/local-primitives-of-closed-forms.md)

## Proof depends on

- [Symplectic vector fields and Cartan's magic formula](symplectic-vector-field-and-cartan-formula.md)
- [Smooth retraction onto a closed embedded manifold in $\mathbb{R}^n$](../../../differential-topology/tubular-smooth-retraction.md)
- [Local primitives of closed forms](../../../differential-forms-and-integration/local-primitives-of-closed-forms.md)

## Sources

- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §3.2 (Relative Moser isotopy theorem).
- A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764, Springer, 2001, [doi:10.1007/978-3-540-45330-7](https://doi.org/10.1007/978-3-540-45330-7), Theorem 7.3 (Moser's relative theorem).
- A. Weinstein, *Symplectic manifolds and their Lagrangian submanifolds*, Adv. Math. 6 (1971), 329–346, [doi:10.1016/0001-8708(71)90020-X](https://doi.org/10.1016/0001-8708(71)90020-X).
