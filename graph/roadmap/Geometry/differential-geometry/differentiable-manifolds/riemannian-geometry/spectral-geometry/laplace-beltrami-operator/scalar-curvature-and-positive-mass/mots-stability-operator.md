# Outer expansion and stability of marginally outer trapped hypersurfaces

In initial data $(M^n,g,k)$, fix $0<\alpha<1$ and a two-sided
$C^{3,\alpha}$ hypersurface $\Sigma$, possibly with boundary, with
chosen unit normal $\nu$. For
tangent vectors $A,B$ put $B_\Sigma(A,B)=g(\nabla_A\nu,B)$. Define

$$
H_\Sigma=\operatorname{tr}_\Sigma B_\Sigma,\qquad
\theta^+_\Sigma=H_\Sigma+\operatorname{tr}_\Sigma k.
$$

Both traces use the induced metric. A **marginally outer trapped
hypersurface** (MOTS) has $\theta^+_\Sigma=0$ everywhere for that normal.
Write $k_\Sigma$ for the tangential restriction, $R_\Sigma$ for intrinsic
scalar curvature, and $W$ for the tangent field dual to $k(\nu,\cdot)$ on
$\Sigma$. The potential and stability operator (acting on functions $v$
on a MOTS) are

$$
\begin{aligned}
Q_\Sigma&=\tfrac12 R_\Sigma-\mu-J(\nu)-\tfrac12|k_\Sigma+B_\Sigma|^2,\\
L_\Sigma v&=-\Delta_\Sigma v+2\langle W,\nabla_\Sigma v\rangle
 +(\operatorname{div}_\Sigma W-|W|^2+Q_\Sigma)v.
\end{aligned}
$$

All operators and norms in these formulas are intrinsic to $\Sigma$;
$\Delta_\Sigma$ is divergence of gradient. A compact MOTS is **stable**
when the principal eigenvalue of $L_\Sigma$ (least real part, Dirichlet
condition if there is boundary) is nonnegative.

## Depends on

- [Initial data and the dominant energy condition](initial-data-dominant-energy.md)
- [Levi-Civita connection](../../../levi-civita-connection/levi-civita-exists-unique.md)
- [Scalar curvature](../../../curvature-of-riemannian-manifolds/scalar-curvature.md)
- [Riemannian gradient](../../../riemannian-gradient-and-hessian/riemannian-gradient.md)
- [Laplace–Beltrami operator](../laplacian.md)

## Proof depends on

None.

## Sources

- M. Eichmair, L.-H. Huang, D. A. Lee and R. Schoen, [*The spacetime positive mass theorem in dimensions less than eight*](https://arxiv.org/abs/1110.2087v2), J. Eur. Math. Soc. 18 (2016), arXiv:1110.2087v2, §2, notation following Definition 4, p. 7; Proposition 2 and Definition 5, (3)–(4), p. 8.
