# Screen expansion of a null geodesic congruence

Let $k$ be a smooth nowhere-zero null vector field on an open set in a smooth spacetime $(M,g)$ of dimension $n\ge 3$ with Levi-Civita connection $\nabla$. At each point put $L(v)=\nabla_v k$. The **screen**

$$
E_k=k^\perp/\mathbb R k,\qquad h([v],[w])=g(v,w)
$$

is a Euclidean space of dimension $m=n-2$. The rule $B_k[v]=[L(v)]$ on $E_k$ defines an endomorphism exactly when $\nabla_k k$ is proportional to $k$.

Suppose $\nabla_k k=\kappa k$ throughout the open set. The integral curves of $k$ form a null geodesic congruence, affinely parametrized when $\kappa=0$. Its **expansion** $\theta_k=\operatorname{tr} B_k$ satisfies

$$
\theta_k=\operatorname{tr} L-\kappa
        =\sum_{i=1}^{m} g(\nabla_{e_i}k,e_i)
$$

for every orthonormal basis $(e_i)$ of any spacelike $m$-plane in $k^\perp$. When $n=4$ and $k$ is normal to a spacelike immersed surface, this value is the expansion on every orthonormal pair for the induced metric.

For any smooth nowhere-zero real function $f$, the field $fk$ has the same screen and

$$
\kappa_{fk}=f\kappa+df(k),\qquad B_{fk}=f B_k,\qquad \theta_{fk}=f\theta_k,
$$

where $\nabla_{fk}(fk)=\kappa_{fk}(fk)$.

## Depends on

- [Spacetime and its metric connection](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Null tangent vectors](../lorentzian-geometry-and-causal-structure/is-null.md)
- [Spacelike immersions](is-spacelike-immersion.md)
- [Normal vectors](is-normal-at.md)
- [Orthonormal pairs for the induced metric](is-induced-orthonormal-pair.md)
- [Expansion on a pair of tangent vectors](expansion-on-pair.md)

## Proof depends on

- [Nondegeneracy of a Lorentzian metric](../lorentzian-geometry-and-causal-structure/nondegenerate.md)
- [Descent of a bilinear pairing to quotients](../../../LinearAlgebra/bilinear-and-quadratic-forms/descending-a-pairing-to-two-quotient-modules/pairings-that-vanish-on-discarded-directions.md)
- [Trace additivity over an invariant subspace](../../../LinearAlgebra/linear-maps-and-duality/trace-on-invariant-subspaces/trace-eq-trace-restrict-add-trace-map-q.md)
- [Leibniz rule for a covariant derivative](../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/covariant-derivatives-and-affine-connections/covariant-derivative/covariant-derivative-on-a-vector-bundle.md)

## Expansion

- The decomposition of a Lorentzian vector space into a null pair containing a prescribed null vector and its positive-definite orthogonal complement.
- Affine reparametrization of curves whose acceleration is proportional to their velocity.

## Sources

- ATLAS, `Lorentzian.Spacetime` and `Lorentzian.Spacetime.IsNull`, for the metric, connection and null-vector conventions; `Lorentzian.Spacetime.expansionOnPair` for the surface trace convention. The screen criterion and transformation laws are derived here.
