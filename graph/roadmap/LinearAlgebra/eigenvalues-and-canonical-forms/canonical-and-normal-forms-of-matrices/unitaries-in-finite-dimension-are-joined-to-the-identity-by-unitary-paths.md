# Every unitary of a finite-dimensional complex inner product space is joined to the identity by a continuous path of unitaries

Let $E$ be a complex inner product space of finite dimension and $U$ a unitary operator on $E$. Then there is a continuous map $t\mapsto U(t)$ from $[0,1]$ to the operators on $E$ with every $U(t)$ unitary, $U(0)=I$ and $U(1)=U$. Continuity is for the operator norm, equivalently for the matrix entries in any basis.

## Depends on

- [Adjoint of a bounded operator between Hilbert spaces](../../../Analysis/operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md): unitary operators, $U^*U=UU^*=I$.
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md): continuous maps.

## Proof depends on

- [Spectral theorem for normal matrices](spectral-theorem-for-normal-matrices/exists-unitary-diagonal-of-is-star-norma.md): a unitary is normal, so $U=PDP^*$ with $P$ unitary and $D$ diagonal.
- [A phase chosen in one turn](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-argument-of-a-complex-number/a-phase-chosen-in-one-turn.md): each diagonal entry, of modulus one, is $e^{i\theta_k}$ for a real $\theta_k$.
- [Complex exponential in real coordinates](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md): $|e^{it\theta}|=1$.
- [The complex exponential is holomorphic and equal to its own derivative](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): $t\mapsto e^{it\theta}$ is differentiable, hence continuous.
- [A function with a derivative at a point is continuous there](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/a-function-with-a-derivative-at-a-point-is-continuous-there.md): differentiability gives continuity.
- [Bounded linear operator between normed spaces, and its operator norm](../../../Analysis/operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md): the operator norm.
- The operator norm of a diagonal operator in an orthonormal basis is the largest modulus of its diagonal entries.
- Multiplying an operator by fixed unitaries on both sides preserves its operator norm.

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
