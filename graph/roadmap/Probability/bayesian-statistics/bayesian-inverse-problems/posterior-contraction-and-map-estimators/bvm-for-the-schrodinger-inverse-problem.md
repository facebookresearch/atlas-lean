# Bernstein-von Mises theorem for the Schrodinger-equation inverse problem

For recovering a potential in a Schrodinger-type equation from noisy observations of the solution, under the smoothness, cutoff and interior-truth assumptions below, priors given by exponentiated truncated wavelet series with independent uniform coefficients yield posteriors satisfying a Bernstein-von Mises theorem for smooth linear functionals.

**Theorem (Nickl).** Let $\mathcal{O}\subset\mathbb{R}^d$ be a bounded smooth domain, $g\in C^{s+2}(\partial\mathcal{O})$ with $g\ge g_{\min}>0$, and for $f>0$ let $u_f$ solve $\tfrac12\Delta u-fu=0$ in $\mathcal{O}$, $u=g$ on $\partial\mathcal{O}$. Observe $Y=u_f+\varepsilon\mathbb{W}$ with $\mathbb{W}$ Gaussian white noise on $L^2(\mathcal{O})$. Let $s\in\mathbb{N}$ with $s>\max(2+d/2,d)$, let $\{\Phi_{l,r}\}$ be $S$-regular boundary-corrected wavelets with $S>2+s+d$, and let the prior be the law of $f=\exp\bigl(\sum_{l\le J}\sum_rb_{l,r}\Phi_{l,r}\bigr)$ with independent $b_{l,r}\sim U\bigl(-B2^{-l(s+d/2)}\bar l^{-2},B2^{-l(s+d/2)}\bar l^{-2}\bigr)$, $\bar l=\max(l,1)$, $B>0$, and $2^J\simeq\varepsilon^{-2/(2s+4+d)}$. Let $f_0>0$ with $\varphi_0=\log f_0\in C^s_c(\mathcal{O})$ and $|\langle\varphi_0,\Phi_{l,r}\rangle|\le(B-\epsilon)2^{-l(s+d/2)}\bar l^{-2}$ for some $\epsilon>0$. Write $\mathbb{L}_f=\tfrac12\Delta-f$ with Dirichlet boundary conditions. Then the parameter-to-solution map has derivative $h\mapsto\mathbb{L}_f^{-1}(hu_f)$, and for every compact $K\subset\mathcal{O}$ and $\alpha>2+3d/2$,

$$
\beta_{(C^\alpha_K)^*}\Bigl(\mathcal{L}\bigl(\varepsilon^{-1}(f-\bar f)\mid Y\bigr),\ \mathcal{N}_{f_0}\Bigr)\to0\quad\text{in }P^Y_{f_0}\text{-probability},
$$

where $\bar f=E[f\mid Y]$, $\beta$ is the bounded-Lipschitz metric for laws on the dual of $C^\alpha_K$, and $\mathcal{N}_{f_0}$ is the centred Gaussian process with covariance $E\,\mathcal{N}_{f_0}(\psi)\mathcal{N}_{f_0}(\psi')=\langle\mathbb{L}_{f_0}[\psi/u_{f_0}],\mathbb{L}_{f_0}[\psi'/u_{f_0}]\rangle_{L^2}$ for $\psi,\psi'\in C^\alpha_K$.

For a test function $\psi\in C^\alpha_K$ as above and the functional $\langle f,\psi\rangle$, the adjoint equation $u_f\mathbb{L}_f^{-1}g=\psi$ gives the representer $g=\mathbb{L}_f[\psi/u_f]$, so the information lower bound is $\|\mathbb{L}_{f_0}[\psi/u_{f_0}]\|_{L^2}^2$; it is attained by $\langle\bar f,\psi\rangle$, which is therefore efficient.

## Expansion

Differentiate $\mathbb{L}_fu_f=0$ in $f$ to get $\mathbb{L}_f\dot u=hu_f$ and $\dot u=\mathbb{L}_f^{-1}(hu_f)$, and invert the linearization on test functions supported in $K$ using $u_f\ge c>0$ (maximum principle) and elliptic regularity. Prove posterior contraction at rate $\varepsilon^{2s/(2s+4+d)}$ up to logarithmic factors in a Sobolev norm, using stability estimates for the inverse map. Expand the log-likelihood around $f_0$ along the least-favourable perturbation determined by the representer $\mathbb{L}_{f_0}[\psi/u_{f_0}]$, control the second-order remainder by the contraction rate, and conclude convergence of Laplace transforms of $\varepsilon^{-1}\langle f-\bar f,\psi\rangle$, uniformly over the unit ball of $C^\alpha_K$, via a multiscale tightness argument.

## Depends on

- [Posterior measure of a potential](../posterior.md)

## Proof depends on

- [Posterior measure of a potential](../posterior.md)
- [Gaussian conjugacy for linear inverse problems in Hilbert space](gaussian-conjugacy-for-linear-inverse-problems.md)

## Sources

- R. Nickl, *Bernstein–von Mises theorems for statistical inverse problems I: Schrödinger equation*, Journal of the European Mathematical Society 22(8) (2020), 2697–2750, Condition 7 and Theorem 8, <https://doi.org/10.4171/JEMS/975>.
