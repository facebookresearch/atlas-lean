# Transport under a Riemannian isometry

Let $f:M\to N$ be an isometry between smooth Riemannian manifolds and let $c:I\to M$ be a smooth path on an interval. Write $U_c(t,s)v$ for the value at $t$ of the field along $c$ with zero Levi-Civita covariant derivative and value $v\in T_{c(s)}M$ at $s$. Then for all $s,t\in I$,

$$U_{f\circ c}(t,s)\circ df_{c(s)}=df_{c(t)}\circ U_c(t,s).$$

## Depends on

- [Isometry of Riemannian manifolds](../../../differentiable-manifolds/riemannian-geometry/conformal-group/is-isometry-diffeomorph.md)
- [Covariant differentiation along a path](../../../differentiable-manifolds/riemannian-geometry/covariant-derivatives-along-curves-jacobi-fields/has-covariant-deriv-along.md)
- [Uniqueness of the metric torsion-free connection](../../../differentiable-manifolds/riemannian-geometry/levi-civita-connection/levi-civita-exists-unique.md)

## Proof depends on

- [Global existence and uniqueness for globally Lipschitz ODEs](../../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-global-exists-of-global-lipschitz.md)

## Expansion

Track the pullback connection and uniqueness of the transported field in local frames. The two differentials are evaluated at the same point exactly when $c(s)=c(t)$. In this case compare the return maps by conjugation with $df_{c(s)}$.

## Sources

- F. Paulin, [*Groupes et géométries*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf), M2 AAG, 2026–27, PDF dated 10 December 2026, pp. 216–217, formula (96), for transport, and Proposition 3.8, formula (118), p. 252, and verification of (118), p. 254.
