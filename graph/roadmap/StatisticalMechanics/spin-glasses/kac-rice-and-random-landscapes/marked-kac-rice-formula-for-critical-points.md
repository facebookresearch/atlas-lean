# Marked Kac–Rice formula for external-field critical points

Kac–Rice counts critical points of the mixed spherical Hamiltonian while simultaneously restricting their latitude, radial derivative, and energy.

Use the mixed spherical field $H_N$ on the open ball $B_{\sqrt r}$ from [Joint value, gradient, Hessian, and radial-derivative law of a mixed spherical field](mixed-spherical-field-joint-derivative-law.md). Fix $\mathbf u_N\in S^{N-1}$ and $h\ge0$, and set

$$
H_N^h(\sigma):=H_N(\sigma)+Nh\,\mathbf u_N\cdot\sigma.
$$

For measurable $\Gamma\subseteq[-1,1]$ and $R,E\subseteq\mathbb R$, define

$$
\mathcal E_{R,E}(\sigma)
:=\{N^{-1}\partial_rH_N(\sigma)\in R,\ N^{-1}H_N^h(\sigma)\in E\},
$$

and

$$
\mathcal N_N(\Gamma,R,E)
:=\bigl|\{\sigma\in S^{N-1}:\nabla_{\mathbb S}H_N^h(\sigma)=0,
\ \sigma\cdot\mathbf u_N\in\Gamma,
\ \mathcal E_{R,E}(\sigma)\}\bigr|.
$$

Let $f_{\nabla_{\mathbb S}H_N^h(\sigma)}$ denote the density of the spherical gradient.

**Theorem (marked Kac–Rice formula).**

$$
\begin{aligned}
\mathbb E[\mathcal N_N(\Gamma,R,E)]
={}&\int_{S^{N-1}}
\mathbb E\!\left[
|\det\nabla^2_{\mathbb S}H_N^h(\sigma)|
\mathbf1_{\mathcal E_{R,E}(\sigma)}
\ \middle|\
\nabla_{\mathbb S}H_N^h(\sigma)=0
\right]\\
&\qquad\times
\mathbf1_\Gamma(\sigma\cdot\mathbf u_N)
 f_{\nabla_{\mathbb S}H_N^h(\sigma)}(0)\,d\sigma.
\end{aligned}
$$

## Depends on

- [Kac–Rice formula for critical points on spheres](kac-rice-formula-for-critical-points-on-spheres.md): unmarked critical-point counting formula and its regularity hypotheses
- [Joint value, gradient, Hessian, and radial-derivative law of a mixed spherical field](mixed-spherical-field-joint-derivative-law.md): nondegenerate spherical-gradient density and joint random marks
- [Riemannian gradient and Hessian on the sphere](riemannian-gradient-and-hessian-on-the-sphere.md): Riemannian critical points and Hessian determinant

## Proof depends on

- [Kac–Rice formula for critical points on spheres](kac-rice-formula-for-critical-points-on-spheres.md): insertion of the measurable latitude and mark indicators in the local Kac–Rice density

## Sources

- R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer (2007), §12.1, equation (12.1.4), [doi:10.1007/978-0-387-48116-6](https://doi.org/10.1007/978-0-387-48116-6).
- D. Belius, J. Černý, S. Nakajima, and M. A. Schmidt, "Triviality of the Geometry of Mixed $p$-Spin Spherical Hamiltonians with External Field", *Journal of Statistical Physics* 186 (2022), article 12, equation (3.4), [doi:10.1007/s10955-021-02855-6](https://doi.org/10.1007/s10955-021-02855-6).
