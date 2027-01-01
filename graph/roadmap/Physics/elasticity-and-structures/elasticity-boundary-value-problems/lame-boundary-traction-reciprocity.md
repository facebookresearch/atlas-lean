# Boundary traction reciprocity for the isotropic Lamé system

**Lemma (variable coefficients).** Let $\Omega\subset\mathbb R^3$ be a bounded domain with smooth boundary. Write $x=(x_1,x_2,x_3)$ for Cartesian coordinates and $\nu=(\nu_1,\nu_2,\nu_3)$ for the outward unit normal on $\partial\Omega$. Fix Lamé coefficients $\lambda,\mu\in C^\infty(\overline{\Omega};\mathbb R)$ with $\mu>0$ and $\lambda+\mu>0$ on $\overline{\Omega}$. With $\delta_{ij}$ the Kronecker delta, set

$$
C_{ijkl}=\lambda\delta_{ij}\delta_{kl}+\mu(\delta_{ik}\delta_{jl}+\delta_{il}\delta_{jk}),\qquad i,j,k,l\in\{1,2,3\}.
$$

For a displacement $w=(w_1,w_2,w_3)\in H^2(\Omega;\mathbb R^3)$, the Lamé operator and boundary traction are

$$
\begin{aligned}
(L_{\lambda,\mu}w)_i&=\sum_{j,k,l=1}^3\partial_{x_j}\bigl(C_{ijkl}\partial_{x_l}w_k\bigr),\\
(T_{\lambda,\mu}w)_i&=\sum_{j,k,l=1}^3\nu_j\bigl(C_{ijkl}\partial_{x_l}w_k\bigr)\big|_{\partial\Omega},\qquad i=1,2,3.
\end{aligned}
$$

Let $u,v\in H^2(\Omega;\mathbb R^3)$ solve the homogeneous static isotropic Lamé equation $L_{\lambda,\mu}w=0$ in $\Omega$ for this same coefficient pair. Write $f=u|_{\partial\Omega}$ and $g=v|_{\partial\Omega}$ for their displacement traces. With $dS$ the surface measure and $\cdot$ the Euclidean inner product,

$$
\int_{\partial\Omega}(T_{\lambda,\mu}u)\cdot g\,dS
=
\int_{\partial\Omega}(T_{\lambda,\mu}v)\cdot f\,dS.
$$

Integrate the two divergence-form terms by parts, using the same coefficient pair for both displacements. The volume terms involving their first derivatives cancel: exchanging the two index pairs leaves the tensor unchanged, $C_{ijkl}=C_{klij}$. This gives

$$
\int_\Omega\bigl((L_{\lambda,\mu}u)\cdot v-u\cdot(L_{\lambda,\mu}v)\bigr)\,dx
=
\int_{\partial\Omega}\bigl((T_{\lambda,\mu}u)\cdot g-(T_{\lambda,\mu}v)\cdot f\bigr)\,dS,
$$

where $dx$ is volume measure. Both volume terms vanish by the homogeneous equations.

## Depends on

- [Classical full Cauchy data for the isotropic Lamé system](classical-full-cauchy-data-for-the-isotropic-lame-system.md)

## Sources

- O. Imanuvilov, G. Uhlmann and M. Yamamoto, *On uniqueness of Lamé coefficients from partial Cauchy data in three dimensions*, Inverse Problems 28 (2012), 125002, <https://doi.org/10.1088/0266-5611/28/12/125002>. [ArXiv version](https://arxiv.org/pdf/1205.4436v1), p. 1, (0.1)–(0.3) and the traction and operator formulas following (0.3); p. 2, opening paragraph for the full-boundary case; p. 4, equations (0.16) and (0.18) and the integration-by-parts display immediately after (0.18), for constant shear modulus $\mu$.
