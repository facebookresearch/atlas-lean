# The connection on covariant tensors determined by evaluation

Let $M$ be a smooth real manifold of dimension $n<\infty$ with a smooth
connection $\nabla$ on $TM$. For $r\ge0$ view a smooth section $A$ of
$(T^*M)^{\otimes r}$ as a smoothly varying real multilinear form on $r$
tangent vectors. For $r=0$ use the trivial real line bundle.

There is a unique connection $D$ on smooth sections of this tensor power
such that for smooth local vector fields $X,Y_1,\ldots,Y_r$,

$$
\begin{aligned}
X\bigl(A(Y_1,\ldots,Y_r)\bigr)
&=(D_X A)(Y_1,\ldots,Y_r)\\
&\quad+\sum_{s=1}^r A(Y_1,\ldots,\nabla_XY_s,\ldots,Y_r).
\end{aligned}
$$

For $r=1$ this is the dual connection, characterized by
$(D_X\omega)(Y)=X(\omega(Y))-\omega(\nabla_XY)$. For $r=0$ it gives
$D_X f=X(f)$.

In coordinates $x^1,\ldots,x^n$ set
$B^x_{i_0\ldots i_r}=(D_{\partial_{x^{i_0}}}A)(\partial_{x^{i_1}},\ldots,\partial_{x^{i_r}})$.
On the overlap with coordinates $y^1,\ldots,y^n$ these components satisfy

$$
B^y_{a_0\ldots a_r}=
\sum_{i_0,\ldots,i_r=1}^n
\left(\prod_{s=0}^r \frac{\partial x^{i_s}}{\partial y^{a_s}}\right)
B^x_{i_0\ldots i_r}.
$$

The direction of differentiation occupies the first slot, including
when it is the only slot.

## Depends on

- [Covariant derivative on a vector bundle](../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/covariant-derivatives-and-affine-connections/covariant-derivative/covariant-derivative-on-a-vector-bundle.md)
- [Coordinate changes of the tangent bundle](../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/tangent-bundles/tangent-bundle-coordinate-changes.md)

## Proof depends on

- [Local frame on a set](../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/smooth-sections-and-local-frames/smooth-section-of-a-vector-bundle/local-frame-on-a-set.md), for expansion in a coordinate frame.

## Expansion

Check linearity over smooth functions separately in the differentiating
field and in each evaluated field before changing frames.

## Sources

The evaluation rule and change of coordinates are derived here from the
connection axioms.
