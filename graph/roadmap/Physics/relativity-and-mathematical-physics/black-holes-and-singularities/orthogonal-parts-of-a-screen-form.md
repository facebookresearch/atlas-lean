# Orthogonal parts of a screen form

Let $(E,h)$ be a Euclidean space of dimension $m\ge1$ and let $B$ be a real bilinear form on $E$. In an orthonormal basis use $\langle B,C\rangle=\sum_{i,j} B_{ij}C_{ij}$ and $\theta=\sum_i B_{ii}$. With $B^{\mathsf T}(v,w)=B(w,v)$, set

$$
P=\tfrac12(B+B^{\mathsf T}),\qquad W=\tfrac12(B-B^{\mathsf T}),\qquad D=P-\tfrac{\theta}{m}h.
$$

Then $B=(\theta/m)h+D+W$ is the unique decomposition into a scalar multiple of the metric, a symmetric trace-free form and an alternating form. These three subspaces are pairwise orthogonal, and

$$
\|P\|^2=\theta^2/m+\|D\|^2,\qquad
\|B\|^2=\theta^2/m+\|D\|^2+\|W\|^2.
$$

For $m=1$ both $D$ and $W$ are zero.

## Depends on

- [Trace of a square matrix](../../../LinearAlgebra/linear-maps-and-duality/trace-of-a-linear-map/trace.md)
- [Frobenius norm](../../../Analysis/partial-differential-equations/elliptic-equations/hessian-estimates-for-the-equation/frobenius-norm.md): identify a form with the operator $T$ given by $B(v,w)=h(Tv,w)$.

## Proof depends on

- [Diagonal inner products sum to the trace](../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/trace-in-an-orthonormal-basis/diagonal-inner-products-sum-to-the-trace.md)
- [Existence of an orthonormal basis](../../../Analysis/hilbert-spaces/orthonormal-basis-existence-finite-dimensional.md)

## Expansion

Express the component inner product as a trace of an adjoint product, then pair the terms with indices $(i,j)$ and $(j,i)$.

## Sources

Derived here. The [screen expansion](null-screen-expansion.md) fixes the screen and trace conventions.
