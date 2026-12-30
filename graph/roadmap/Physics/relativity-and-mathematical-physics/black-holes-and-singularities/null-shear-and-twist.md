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
- [Contraction along a null pair](contraction-along-a-null-pair.md)
- [Orthogonal parts of a screen form](orthogonal-parts-of-a-screen-form.md)

## Expansion

Use metric compatibility to show $g(\nabla_v k,k)=0$. In the null-pair contraction the slot coefficients are $(\kappa/2,\kappa/2)$ for $S$ and $(\kappa/2,-\kappa/2)$ for $A$. Apply the screen decomposition before rescaling, so the derivative of $f$ never enters the screen norms.

## Sources

- ATLAS, `Lorentzian.Spacetime` for the metric and connection conventions, and [screen expansion](null-screen-expansion.md) for the screen and trace conventions. The two contraction identities and their rescaling law are derived here.
