# Exact displacement correction for a bar with stiff interior point springs

Fix $0=x_0<x_1<\cdots<x_m<x_{m+1}=1$ with $m\ge1$ and positive weights $w_1,\ldots,w_m$. A unit-stiffness bar is fixed at both ends, with a spring of stiffness $\alpha w_j$ at each interior node. For real $f\in L^2(0,1)$ and $\alpha\ge0$, let $R_\alpha f=u$ be the displacement in $H^1_0(0,1)$ satisfying the identity below, where point values are those of the absolutely continuous representative vanishing at $0$ and $1$:

$$
 \int_0^1 u'v'\,dx+\alpha\sum_{j=1}^m w_j u(x_j)v(x_j)=\int_0^1 fv\,dx\qquad(v\in H^1_0(0,1)).
$$

Let $R_D$ instead impose zero displacement at *every* node, i.e. take the direct sum of the interval Dirichlet inverses on the mesh cells: $R_Df$ is the element of $H^1_0(0,1)$ that vanishes at every node and satisfies the identity with $\alpha=0$ for every $v\in H^1_0(0,1)$ vanishing at every node. Define $H:\mathbb R^m\to L^2(0,1)$ by $Hd=\sum_j d_j h_j$, where $h_j$ is the continuous piecewise affine nodal hat: affine on each mesh cell $[x_i,x_{i+1}]$, with $h_j(x_i)=\delta_{ij}$ for $0\le i\le m+1$. Set $K_{ij}=\int h_i'h_j'$, $W=\operatorname{diag}(w_j)$ and use $H^*$ for the Euclidean-to-$L^2$ map's adjoint, so $(H^*f)_j=\int_0^1h_jf\,dx$. Then the following is an exact correction of rank $m$, not a finite-element approximation:

$$
 R_\alpha-R_D=H(K+\alpha W)^{-1}H^*,\qquad
 \lim_{\alpha\to\infty}\alpha(R_\alpha-R_D)=HW^{-1}H^*\quad\text{in operator norm on }L^2.
$$

For one spring of stiffness $\alpha$ at $c\in(0,1)$ ($m=1$, $x_1=c$, $w_1=1$), the exact operator norm of $R_\alpha-R_D$ on $L^2$ is $c(1-c)/[3(1+\alpha c(1-c))]$. Thus its first-order coefficient in $1/\alpha$ as $\alpha\to\infty$ is $1/3$ for every fixed interior position: $\alpha\|R_\alpha-R_D\|\to1/3$.

## Depends on

- [Elements of H¹₀(0, 1) as primitives of square-integrable derivatives](../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/weak-h10.md)
- [Hat function of a mesh node](../../../Analysis/numerical-analysis/discretization-of-differential-equations/finite-element-methods/finite-element-method-in-one-dimension/hat.md)
- [Assembled stiffness matrix of the P1 method](../../../Analysis/numerical-analysis/discretization-of-differential-equations/finite-element-methods/finite-element-method-in-one-dimension/stiffness.md)
- [Green's kernel of the Dirichlet Laplacian on $[0, 1]$](../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/greens-kernel.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../../Analysis/operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../Analysis/operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Displacement of a bar clamped at every node](displacement-of-a-bar-clamped-at-every-node.md): existence and uniqueness of $R_Df$, vanishing at every node.
- [Elements of H¹₀(0, 1) as primitives of square-integrable derivatives](../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/weak-h10.md): the representation $u(x)=\int_0^xu'$.
- [Hat function of a mesh node](../../../Analysis/numerical-analysis/discretization-of-differential-equations/finite-element-methods/finite-element-method-in-one-dimension/hat.md): $h_j(x_i)=\delta_{ij}$.
- [Derivative of a P1 function inside an element](../../../Analysis/numerical-analysis/discretization-of-differential-equations/finite-element-methods/finite-element-method-in-one-dimension/has-deriv-at-p1.md): inside each cell $h_j$ is differentiable with constant derivative, the element slope.
- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Stiffness matrix is the Gram matrix of the hat functions](../../../Analysis/numerical-analysis/discretization-of-differential-equations/finite-element-methods/finite-element-method-in-one-dimension/energy-hat-hat.md): $\int_0^1h_i'h_j'=K_{ij}$.
- [Continuous functions equal almost everywhere agree everywhere](../../../MeasureTheory/measures/regular-measures/supports-and-positivity-of-measures/equality-of-continuous-functions-almost-everywhere.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Poincaré inequality on W^{1,p}_0(U)](../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/poincare-inequality-for-w1p0.md): $\|u\|_2\le C\|u'\|_2$ on $H^1_0(0,1)$.
- [Rank–nullity theorem](../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)
- [Adjoint preserves the operator norm](../../../Analysis/operator-theory/bounded-operators/douglas-factorization-lemma/norm-adjoint.md)
- [The operator norm is submultiplicative](../../../Analysis/operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-submultiplicative.md)
- Additivity of interval integrals over adjacent intervals (Mathlib, `intervalIntegral.integral_add_adjacent_intervals`).
- The rank-one operator $f\mapsto\langle h,f\rangle h$ has norm $\|h\|^2$ (Mathlib, `InnerProductSpace.norm_rankOne`).
- A nonnegative integrable function with zero integral vanishes almost everywhere (Mathlib, `MeasureTheory.integral_eq_zero_iff_of_nonneg`): applied to the square of a derivative.

## Expansion

- Formalize the exact displacement correction for a bar with stiff interior point springs.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=187), AMS Graduate Studies in Mathematics 157 (2014), §6.5, point-evaluation form example, printed p. 175, for the setting: the Dirichlet energy form on $[0,1]$ perturbed by a point-evaluation form at an interior point. The main result is derived here.
