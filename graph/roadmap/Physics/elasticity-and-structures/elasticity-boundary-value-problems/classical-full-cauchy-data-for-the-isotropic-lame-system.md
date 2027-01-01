# Classical full Cauchy data for the isotropic Lamé system

**Definition (Imanuvilov–Uhlmann–Yamamoto, pp. 1 and 4).** Let $\Omega\subset\mathbb R^3$ be a bounded domain with smooth boundary. Write $x=(x_1,x_2,x_3)$ for Cartesian coordinates and $\nu=(\nu_1,\nu_2,\nu_3)$ for the outward unit normal on $\partial\Omega$. Let $\lambda,\mu\in C^\infty(\overline{\Omega};\mathbb R)$ be Lamé coefficients with $\mu>0$ and $\lambda+\mu>0$ on $\overline{\Omega}$. Write $\delta_{ij}$ for the Kronecker delta and set

$$
C_{ijkl}=\lambda\delta_{ij}\delta_{kl}+\mu(\delta_{ik}\delta_{jl}+\delta_{il}\delta_{jk}),\qquad i,j,k,l\in\{1,2,3\}.
$$

For a displacement $u=(u_1,u_2,u_3)\in H^2(\Omega;\mathbb R^3)$, the Lamé operator is given by

$$
(L_{\lambda,\mu}u)_i=\sum_{j,k,l=1}^3\partial_{x_j}\bigl(C_{ijkl}\partial_{x_l}u_k\bigr),\qquad i=1,2,3.
$$

The homogeneous static isotropic Lamé equation is $L_{\lambda,\mu}u=0$ in $\Omega$. The boundary traction $T_{\lambda,\mu}u$ has components

$$
(T_{\lambda,\mu}u)_i=\sum_{j,k,l=1}^3\nu_j\bigl(C_{ijkl}\partial_{x_l}u_k\bigr)\big|_{\partial\Omega}\in H^{1/2}(\partial\Omega),\qquad i=1,2,3.
$$

The normal is contracted with the stress components after taking their boundary traces. The **full Cauchy data** are the set

$$
\left\{\bigl(u|_{\partial\Omega},T_{\lambda,\mu}u\bigr):\ u\in H^2(\Omega;\mathbb R^3),\quad L_{\lambda,\mu}u=0\ \text{in }\Omega\right\}.
$$

Here the first component is the displacement trace in $H^{3/2}(\partial\Omega;\mathbb R^3)$. Both components are taken on the entire boundary.

## Sources

- O. Imanuvilov, G. Uhlmann and M. Yamamoto, *On uniqueness of Lamé coefficients from partial Cauchy data in three dimensions*, Inverse Problems 28 (2012), 125002, <https://doi.org/10.1088/0266-5611/28/12/125002>. [ArXiv version](https://arxiv.org/pdf/1205.4436v1), p. 1, (0.1)–(0.3) and the traction and operator formulas following (0.3); p. 4, the definition of the full Cauchy data set following (0.19).
