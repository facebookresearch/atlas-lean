# Principal symbol, ellipticity, and formal self-adjointness of the Dirac operator

The Dirac operator on any Dirac bundle over a Riemannian manifold is a first-order elliptic differential operator whose principal symbol squares to $\|\xi\|_g^2\,\mathrm{id}$, and it is formally self-adjoint on compactly supported smooth sections.

Let $(M, g)$ be a smooth $n$-dimensional Riemannian manifold ($n \ge 1$) with Riemannian volume form $d\mathrm{vol}_g$, and let $D : \Gamma^\infty(M, S) \to \Gamma^\infty(M, S)$ be the Dirac operator of a Dirac bundle $(S, c, \langle\cdot,\cdot\rangle_S, \nabla^S)$ (including the spin Dirac operator and any twisted Dirac operator $D_E$ with metric-compatible connection $\nabla^E$).

1. **Principal symbol and ellipticity:** For every $x \in M$ and cotangent vector $\xi \in T_x^* M$, the principal symbol $\sigma_D(x, \xi) \in \operatorname{End}(S_x)$ is given by $\sigma_D(x, \xi)\,\psi = i\,\xi^\sharp \cdot \psi$ (under the convention $[D, f]\,\psi = (\operatorname{grad} f) \cdot \psi = -i\,\sigma_D(df)\,\psi$). Consequently,

$$
\sigma_D(x, \xi)^2 = -\bigl(\xi^\sharp \cdot \xi^\sharp\bigr) = +\|\xi\|_g^2\, \mathrm{id}_{S_x},
$$

which is invertible for every nonzero $\xi \in T_x^* M \setminus \{0\}$; hence $D$ (and in even dimensions $D^\pm$) is a **first-order elliptic** differential operator and $D^2$ is a generalized Laplacian.

2. **Formal self-adjointness:** For all smooth sections $\psi, \phi \in \Gamma^\infty(M, S)$ at least one of which has compact support in the interior of $M$,

$$
\int_M \langle D\psi, \phi \rangle_S\, d\mathrm{vol}_g = \int_M \langle \psi, D\phi \rangle_S\, d\mathrm{vol}_g,
$$

obtained by applying the divergence theorem to the compactly supported vector field $V$ defined by $g(V, X) = \langle X \cdot \psi, \phi \rangle_S$. In even dimensions, $D_E^-$ is the formal $L^2$-adjoint of $D_E^+$.

## Depends on

- [Atiyah–Singer spin Dirac operator and twisted Dirac operators](atiyah-singer-dirac-operator.md)

## Proof depends on

- [Atiyah–Singer spin Dirac operator and twisted Dirac operators](atiyah-singer-dirac-operator.md)
- [Stokes’ theorem for a smooth manifold with boundary](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md)

## Sources

- H. B. Lawson and M.-L. Michelsohn, [*Spin Geometry*](https://doi.org/10.1515/9781400883912), Princeton University Press, 1989, Ch. II (pp. 77–165).
- T. Friedrich, [*Dirac Operators in Riemannian Geometry*](https://doi.org/10.1090/gsm/025), Graduate Studies in Mathematics 25, AMS, 2000, Ch. 3 and Ch. 4.
