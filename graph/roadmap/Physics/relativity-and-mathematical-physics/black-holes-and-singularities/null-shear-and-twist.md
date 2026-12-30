# Null shear and twist from spacetime contractions

Let $k$ be a smooth nowhere-zero null field on an open set of a smooth $n$-dimensional spacetime $(M,g)$, $n\ge 3$, with $\nabla_k k=\kappa k$ for the Levi-Civita connection $\nabla$. Write $m=n-2$. On the screen $E_k=k^\perp/\mathbb R k$ with induced metric $h$, put $b([v],[w])=g(\nabla_v k,w)$ and $\theta=\operatorname{tr}_h b$. The **shear** and **twist** are

$$
\sigma=\tfrac12(b+b^{\mathsf T})-\tfrac{\theta}{m}h,
\qquad \omega=\tfrac12(b-b^{\mathsf T}),
$$

where transposition exchanges the arguments. The congruence is twist-free when $\omega=0$.

Let $S$ and $A$ be the symmetric and alternating parts of the spacetime tensor $(v,w)\mapsto g(\nabla_v k,w)$. With indices raised by $g$ and screen norms given by the sum of squares of all components in an $h$-orthonormal basis, one has

$$
\begin{aligned}
\|\sigma\|_h^2 &= S_{ab}S^{ab}-\tfrac12\kappa^2-\frac{\theta^2}{m},\\
\|\omega\|_h^2 &= A_{ab}A^{ab}+\tfrac12\kappa^2.
\end{aligned}
$$

Under $k\mapsto fk$ for any smooth nowhere-zero real function $f$, both right-hand sides scale by $f^2$, even when $f$ varies along a ray. For $n=3$ both vanish.

## Depends on

- [Spacetime and its metric connection](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Null tangent vectors](../lorentzian-geometry-and-causal-structure/is-null.md)
- [Screen metric, optical endomorphism and expansion](null-screen-expansion.md)

## Proof depends on

- [Screen expansion and rescaling of the null field](null-screen-expansion.md)

## Expansion

- The inverse metric and tensor contractions in a frame consisting of a null pair and an orthonormal basis of its orthogonal complement.
- The orthogonal decomposition of a Euclidean bilinear form into scalar, symmetric trace-free and alternating parts.

## Sources

- ATLAS, `Lorentzian.Spacetime` for the metric and connection conventions, and [screen expansion](null-screen-expansion.md) for the screen and trace conventions. The two contraction identities and their rescaling law are derived here.
