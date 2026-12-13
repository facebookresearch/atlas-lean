# Darboux–Weinstein symplectic neighborhood theorem

Every point of a symplectic manifold has Darboux coordinates, and more generally two compact symplectic or isotropic submanifolds with isomorphic symplectic normal bundles have symplectomorphic neighborhoods.

Let $(M, \omega)$ and $(M', \omega')$ be $2n$-dimensional symplectic manifolds ($n \ge 1$).

1. **Manifold Darboux theorem:** Every point $p \in M$ admits a coordinate chart $(U, \varphi)$ centered at $p$ such that $(\varphi^{-1})^*\omega = \sum_{i=1}^n dq^i \wedge dp_i$, extending the Euclidean chart result to arbitrary smooth symplectic manifolds.

2. **Symplectic submanifold neighborhood theorem:** Let $Q \subset M$ and $Q' \subset M'$ be compact embedded symplectic submanifolds (so $\omega|_Q$ and $\omega'|_{Q'}$ are symplectic) and let $f : Q \to Q'$ be a symplectomorphism covered by a symplectic vector-bundle isomorphism $\Phi : TQ^\omega \to (TQ')^{\omega'}$ between their symplectic normal bundles. Then there exist open neighborhoods $U \supset Q$ and $U' \supset Q'$ and a symplectomorphism $\psi : (U, \omega) \to (U', \omega')$ restricting to $f$ on $Q$ whose differential induces $\Phi$ on the symplectic normal bundle.

3. **Isotropic submanifold neighborhood theorem:** Let $Q \subset M$ and $Q' \subset M'$ be compact embedded isotropic submanifolds, and let $f : Q \to Q'$ be a diffeomorphism covered by a symplectic vector-bundle isomorphism $\Phi : TQ^\omega / TQ \to (TQ')^{\omega'} / TQ'$ between their reduced symplectic normal bundles. Then there exist open neighborhoods $U \supset Q$ and $U' \supset Q'$ and a symplectomorphism $\psi : (U, \omega) \to (U', \omega')$ extending $f$ and inducing $\Phi$.

## Depends on

- [Symplectic manifold and symplectomorphism](symplectic-manifold-and-symplectomorphism.md)
- [Relative Moser isotopy theorem](relative-moser-theorem.md)
- [Darboux's theorem](../../darboux-s-theorem/darboux.md)
- [Linear Darboux theorem](../../../../../../LinearAlgebra/bilinear-and-quadratic-forms/symplectic-vector-spaces/exists-is-symplectic-basis.md)

## Proof depends on

- [Relative Moser isotopy theorem](relative-moser-theorem.md)
- [Darboux's theorem](../../darboux-s-theorem/darboux.md)
- [Linear Darboux theorem](../../../../../../LinearAlgebra/bilinear-and-quadratic-forms/symplectic-vector-spaces/exists-is-symplectic-basis.md)

## Sources

- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §3.2 and §3.4 (Darboux, symplectic neighborhood, and isotropic neighborhood theorems).
- A. Weinstein, *Symplectic manifolds and their Lagrangian submanifolds*, Adv. Math. 6 (1971), 329–346, Theorem 4.1, [doi:10.1016/0001-8708(71)90020-X](https://doi.org/10.1016/0001-8708(71)90020-X).
