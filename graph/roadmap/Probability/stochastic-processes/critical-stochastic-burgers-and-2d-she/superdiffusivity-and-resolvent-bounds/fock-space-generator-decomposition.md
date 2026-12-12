# Wiener–Itô Fock-space decomposition of the 2D Burgers and AKPZ generators

Acting on $L^2(\mu_N) = \bigoplus_{n=0}^\infty \mathcal{H}_n$ over the stationary Gaussian measure $\mu_N$ on $\mathbb{T}^2_N$, the Markov generator of both 2D SBE and 2D AKPZ decomposes as $\mathcal{L}_N = \mathcal{L}_0 + \mathcal{A}_+ + \mathcal{A}_-$, where $\mathcal{L}_0$ is diagonal in chaos degree and $\mathcal{A}_\pm$ shift chaos degree by $\pm 1$.

For either the regularized 2D SBE or the regularized 2D AKPZ equation on $\mathbb{T}^2_N$ with stationary Gaussian measure $\mu_N$, identify $L^2(\mu_N)$ with the symmetric bosonic Fock space $\Gamma L^2 = \bigoplus_{n=0}^\infty \mathcal{H}_n$, where $\mathcal{H}_n$ is the $n$-th homogeneous Wiener chaos represented by symmetric Fourier kernels $\psi_n(k_1, \dots, k_n)$ on $(\mathbb{Z}^2_N \setminus \{0\})^n$. The **Fock-space generator decomposition** writes the infinitesimal generator $\mathcal{L}_N$ on cylinder polynomials as

$$
\mathcal{L}_N = \mathcal{L}_0 + \mathcal{A}, \qquad \mathcal{A} = \mathcal{A}_+ + \mathcal{A}_-,
$$

where:

1. *(Symmetric diagonal Ornstein–Uhlenbeck part.)* $\mathcal{L}_0$ preserves each chaos $\mathcal{H}_n$ and acts as the Fourier multiplier

$$
\widehat{(\mathcal{L}_0 \psi_n)}(k_1, \dots, k_n) = -\frac{1}{2} \left(\sum_{j=1}^n |k_j|^2\right) \hat{\psi}_n(k_1, \dots, k_n).
$$

2. *(Antisymmetric creation and annihilation operators.)* $\mathcal{A}_+ : \mathcal{H}_n \to \mathcal{H}_{n+1}$ and $\mathcal{A}_- : \mathcal{H}_n \to \mathcal{H}_{n-1}$ satisfy $\mathcal{A}_+^* = -\mathcal{A}_-$ in $L^2(\mu_N)$ (reflecting stationarity of $\mu_N$ and time-reversal $\mathcal{L}_N^* = \mathcal{L}_0 - \mathcal{A}$), with explicit Fourier kernels proportional to $i \lambda\, \mathfrak{w} \cdot (k_1 + k_2)$ for 2D SBE and $\lambda\, \frac{|k_1 + k_2|\, \langle k_1, Q k_2 \rangle}{|k_1| |k_2|}$ for 2D AKPZ (in white-noise coordinates $\hat{\eta}(k) = |k|\hat{h}(k)$) (supported on $|k_1|, |k_2|, |k_1 + k_2| \le 1$).

## Depends on

- [Ultraviolet-regularized critical 2D stochastic Burgers and anisotropic KPZ equations](critical-2d-stochastic-burgers-and-anisotropic-kpz-equations.md)
- [Itô trick and Kipnis–Varadhan $H_{-1}$ bound for stationary processes](../energy-solutions-and-critical-2d-she/ito-trick-and-generator-resolvent-equation.md)

## Proof depends on

- [Ultraviolet-regularized critical 2D stochastic Burgers and anisotropic KPZ equations](critical-2d-stochastic-burgers-and-anisotropic-kpz-equations.md)
- [Itô trick and Kipnis–Varadhan $H_{-1}$ bound for stationary processes](../energy-solutions-and-critical-2d-she/ito-trick-and-generator-resolvent-equation.md)

## Sources

- G. Cannizzaro, D. Erhard, and F. Toninelli, *The stationary AKPZ equation: logarithmic superdiffusivity*, Comm. Pure Appl. Math. 76 (2023), 3044–3103, Section 2.2, [Wiley](https://doi.org/10.1002/cpa.22108).
- G. Cannizzaro, M. Gubinelli, and F. Toninelli, *Gaussian fluctuations for the stochastic Burgers equation in dimension $d \ge 2$*, Comm. Math. Phys. 405 (2024), article 89, Section 2.2, [Springer](https://doi.org/10.1007/s00220-024-04966-z).
