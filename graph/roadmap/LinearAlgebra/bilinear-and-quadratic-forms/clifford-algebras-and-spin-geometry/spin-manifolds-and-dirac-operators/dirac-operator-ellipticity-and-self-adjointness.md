# Principal symbol, ellipticity, and formal self-adjointness of the Dirac operator

The Dirac operator on any Dirac bundle over a Riemannian manifold is a first-order elliptic differential operator whose principal symbol squares to $\|\xi\|_g^2\,\mathrm{id}$, and it is formally self-adjoint on compactly supported smooth sections.

Let $(M, g)$ be a smooth $n$-dimensional Riemannian manifold ($n \ge 1$) with Riemannian volume density $d\mathrm{vol}_g$, and let $D : \Gamma^\infty(M, S) \to \Gamma^\infty(M, S)$ be the Dirac operator of a Dirac bundle $(S, c, \langle\cdot,\cdot\rangle_S, \nabla^S)$ (including the spin Dirac operator and any twisted Dirac operator $D_E$ with metric-compatible connection $\nabla^E$).

No orientation is needed for the general operator. For real bundles take the symbol on the complexification. The chiral clauses refer to the twisted spin operator on an oriented even-dimensional spin manifold.

1. **Principal symbol and ellipticity:** For every $x \in M$ and cotangent vector $\xi \in T_x^* M$, the principal symbol $\sigma_D(x, \xi) \in \operatorname{End}(S_x)$ is given by $\sigma_D(x, \xi)\,\psi = i\,\xi^\sharp \cdot \psi$ (under the convention $[D, f]\,\psi = (\operatorname{grad} f) \cdot \psi = -i\,\sigma_D(df)\,\psi$). Consequently,

$$
\sigma_D(x, \xi)^2 = -\bigl(\xi^\sharp \cdot \xi^\sharp\bigr) = +\|\xi\|_g^2\, \mathrm{id}_{S_x},
$$

which is invertible for every nonzero $\xi \in T_x^* M \setminus \{0\}$; hence $D$ (and in even dimensions $D^\pm$) is a **first-order elliptic** differential operator and $D^2$ is a generalized Laplacian.

2. **Formal self-adjointness:** For all smooth sections $\psi, \phi \in \Gamma^\infty(M, S)$ at least one of which has compact support in the interior of $M$,

$$
\int_M \langle D\psi, \phi \rangle_S\, d\mathrm{vol}_g = \int_M \langle \psi, D\phi \rangle_S\, d\mathrm{vol}_g.
$$

For the twisted spin operator in even dimensions, $D_E^-$ is the formal $L^2$-adjoint of $D_E^+$.

## Depends on

- [The operator of a Dirac bundle](operator-of-a-dirac-bundle.md)
- [Atiyah–Singer spin Dirac operator and twisted Dirac operators](atiyah-singer-dirac-operator.md)

## Proof depends on

- [The operator of a Dirac bundle](operator-of-a-dirac-bundle.md)
- [Atiyah–Singer spin Dirac operator and twisted Dirac operators](atiyah-singer-dirac-operator.md)
- [Stokes’ theorem for a smooth manifold with boundary](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md), locally in oriented charts.
- [Smooth partitions of unity](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/partition-of-unity-existence.md)

## Sources

- C. Bär and W. Ballmann, [*Boundary value problems for elliptic differential operators of first order*](https://arxiv.org/pdf/1101.1196v2), arXiv:1101.1196v2, Definition 2.1 and Remark 2.2, pp. 14–15, and §2.2, p. 17 (the volume density and the integral pairing).
- C. Bär, [*Spectral bounds for Dirac operators on open manifolds*](https://arxiv.org/pdf/0810.5598v1), arXiv:0810.5598v1, §2, pp. 2–3, after Example 2.3, and (1), p. 4 (formal self-adjointness and product rule).
- K. Wernli, [*Lecture Notes on Spin Geometry*](https://arxiv.org/pdf/1911.09766v1), 25 November 2019, arXiv:1911.09766v1, Proposition 3.3.1, (3.13), and Corollaries 3.3.2 and 3.3.4, pp. 86–87 (symbol convention and chiral adjoints).
- S. Cecchini and R. Zeidler, [*Scalar and mean curvature comparison via the Dirac operator*](https://msp.org/gt/2024/28-3/gt-v28-n3-p06-s.pdf), *Geometry & Topology* **28** (2024), §2, pp. 1176–1177, Definition 2.1 and the following formula for the two formal adjoints.
- H. B. Lawson and M.-L. Michelsohn, [*Spin Geometry*](https://doi.org/10.1515/9781400883912), Princeton University Press, 1989, Ch. II (pp. 77–165) (not read; unverified).
- T. Friedrich, [*Dirac Operators in Riemannian Geometry*](https://doi.org/10.1090/gsm/025), Graduate Studies in Mathematics 25, AMS, 2000, Ch. 3 and Ch. 4 (not read; unverified).
