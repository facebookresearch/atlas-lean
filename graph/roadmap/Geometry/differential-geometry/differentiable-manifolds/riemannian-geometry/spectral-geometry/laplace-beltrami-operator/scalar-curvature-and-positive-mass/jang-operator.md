# The Jang equation and its capillarity term

For initial data $(M^n,g,k)$, let $U\subseteq M$ be open and
$f\in C^2_{\mathrm{loc}}(U)$. In $M\times\mathbb R$ with metric $g+dt^2$
and vertical coordinate $t$, the graph
of $f$ carries $\bar g=g+df\otimes df$. Extend $k$ independently of $t$,
with vertical arguments giving zero. Put $W=\sqrt{1+|df|_g^2}$ and
$f^i=g^{ij}\partial_j f$, using summation over repeated indices.

The Jang operator is the mean curvature of the graph (tangential divergence
of the **downward** normal) minus the tangential trace of $k$:

$$
\mathcal J(f)=\left(g^{ij}-\frac{f^if^j}{W^2}\right)
\left(\frac{(\nabla_g^2f)_{ij}}{W}-k_{ij}\right).
$$

Here $\nabla_g^2$ is the covariant Hessian. The equation is
$\mathcal J(f)=0$; its capillarity regularization is
$\mathcal J(f)=\tau f$ for $\tau>0$.

## Depends on

- [Initial data and the dominant energy condition](initial-data-dominant-energy.md)
- [Riemannian gradient](../../../riemannian-gradient-and-hessian/riemannian-gradient.md)
- [Covariant Hessian](../../../riemannian-gradient-and-hessian/hessian.md)

## Proof depends on

None.

## Sources

- M. Eichmair, [*The Jang equation reduction of the spacetime positive energy theorem in dimensions less than eight*](https://arxiv.org/abs/1206.2553v3), Comm. Math. Phys. 319 (2013), arXiv:1206.2553v3, §2, definitions of the two traces and (8), p. 5; graph metric in Corollary 8, p. 9.
