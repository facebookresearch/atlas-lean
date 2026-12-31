# Continuation of a marked Teichmüller segment

Let $S=S_{g,n}$ be a connected oriented surface of genus $g$ with $n$ punctures, no
boundary and $2-2g-n < 0$. On the Teichmüller space $\mathcal T(S)$ of marked complete
finite-area hyperbolic structures, use the distance $d_T$ equal to half the logarithm of
the least quasiconformal dilatation in the change-of-marking class.

Take as geometric input the **finite-type Teichmüller extremal theorem**, for punctured
surfaces as well as closed ones, in the following form.

- For distinct $X,Y\in\mathcal T(S)$ the extremal change of marking is unique up to marked conformal identification. It is the stretch at time $d_T(X,Y)$ determined by a unique initial holomorphic quadratic differential $q$ on $X$ with $\int_X |q|=1$. At the punctures $q$ has at most simple poles.
- For every such differential the stretches at all real times give marked structures of the same type and extremal maps. In natural coordinates $w=u+iv$ with $q=dw^2$ away from the zeros, the stretch at time $t$ sends $(u,v)$ to $(e^t u,e^{-t}v)$. The stretched coordinates are natural coordinates of the transported differential.

For each ordered pair of distinct points $X,Y$ put $L=d_T(X,Y)$. There is exactly one
complete unit-speed line $\gamma\colon\mathbb R\to\mathcal T(S)$ with

$$
\gamma(0)=X,\qquad \gamma(L)=Y,\qquad
d_T(\gamma(s),\gamma(t))=|s-t|\quad(s,t\in\mathbb R).
$$

Every unit-speed minimizing segment from $X$ to $Y$ agrees with $\gamma$ on $[0,L]$.
Thus the initial time and the order of the two points fix the parametrization of the
continuation in both directions.

## Depends on

- [Teichmüller space, change of marking and metric normalization](teichmuller-displacement-of-a-mapping-class.md)
- [Quadratic differentials and horizontal directions](../../../AlgebraicGeometry/algebraic-curves/stable-curves-and-their-moduli/moduli-of-curves/witten-kontsevich-and-kdv/strebel-differentials-with-given-perimeters.md) for the definitions only, not the prescribed-perimeter condition
- [Geodesic segment](../../metric-geometry/geodesics-in-metric-spaces/is-geodesic-segment.md)
- [Geodesics defined for all times](../../metric-geometry/geodesics-in-metric-spaces/is-geodesic.md) with the stronger requirement of [exact distance preservation](../../../Topology/metric-spaces/isometries-of-extended-pseudometric-spaces/exact-preservation-of-extended-distances.md) for all pairs of times

## Proof depends on

- [Singular values of a linear map](../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-values/singular-values.md) for the ratio of the larger to the smaller stretch
- [Submultiplicativity of the operator norm](../../../Analysis/operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-submultiplicative.md)
- [Open mapping theorem for Riemann surfaces](../../differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-open-mapping-one-dim.md) and [identity theorem for holomorphic maps](../../differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md) in local charts

## Sources

The continuation statement is derived here from the finite-type extremal theorem specified above.

- B. Farb and D. Margalit, [*A Primer on Mapping Class Groups*](https://pagine.dm.unipi.it/~a019210/Farb%20Magalit_Primer%20on%20Teichmuller%20theory.pdf), authors’ version 5.0, Princeton University Press, Proposition 11.18 and Theorem 11.19, p. 355, for the closed-surface case only (not read; unverified).
