# Bou-Rabee–Eberle–Zimmer Wasserstein contraction for Hamiltonian Monte Carlo

Let $d\ge 1$ be an integer and let $U\in C^4(\mathbb R^d;\mathbb R)$ have a local minimum at $0$ with $U(0)=0$. Suppose its second, third, and fourth derivatives are globally bounded, and write $L=\sup_{x\in\mathbb R^d}\|\nabla^2U(x)\|_{\mathrm{op}}$. Assume there are $K>0$ and $\mathcal R\ge 0$ such that, for all $x,y\in\mathbb R^d$ with $\|x-y\|\ge\mathcal R$,

$$
\langle x-y,\nabla U(x)-\nabla U(y)\rangle\ge K\|x-y\|^2.
$$

Here $\|\cdot\|$ is the Euclidean norm, and $0<K\le L$. Set $\Lambda=16L\mathcal R^2$ and fix $T>0$ satisfying

$$
LT^2\le\min\left\{\frac K L,\frac14,\frac{1}{16\Lambda}\right\},
$$

where the last constraint is omitted if $\mathcal R=0$. Write $q_t(x,v)$ for the position at time $t$ in the exact flow $\dot q=p$, $\dot p=-\nabla U(q)$ started at $(x,v)$. The exact HMC kernel $P_T(x,\cdot)$ is the law of $q_T(x,\xi)$ for $\xi\sim N(0,I_d)$, where $I_d$ is the identity matrix. There is no discretization or Metropolis rejection.

For $x,y\in\mathbb R^d$, let $z=x-y$ and $r=\|z\|$. Draw $\xi\sim N(0,I_d)$. If $r\ge 2\mathcal R$ or $r=0$, use $\eta=\xi$. If $0<r<2\mathcal R$, set $e=z/r$ and $\gamma=\min\{T^{-1},(4\mathcal R)^{-1}\}$. With $V$ uniform on $(0,1)$ and independent of $\xi$, set $\eta=\xi+\gamma z$ if $V\le\min\{1,\varphi(e\cdot\xi+\gamma r)/\varphi(e\cdot\xi)\}$, and $\eta=\xi-2(e\cdot\xi)e$ otherwise, where $\varphi$ is the standard normal density on $\mathbb R$. Thus $\eta$ also has law $N(0,I_d)$. When $\mathcal R=0$ the shifted branch is never used, and the convention for its parameter is $\gamma=T^{-1}$.

Set $a=T^{-1}$ and $R_1=\tfrac52(\mathcal R+T)$, and define

$$
f(s)=\int_0^s\exp\bigl(-a\min\{u,R_1\}\bigr)\,du\qquad(s\ge 0).
$$

The momentum coupling switches at $2\mathcal R$; $R_1$ is where the slope of $f$ becomes constant. With $D=\|q_T(x,\xi)-q_T(y,\eta)\|$, the coupled outputs satisfy, for every $x,y\in\mathbb R^d$,

$$
\mathbb E[f(D)]\le (1-c)f(r),\qquad
c=\frac1{10}\min\left\{1,\frac12KT^2\left(1+\frac{\mathcal R}{T}\right)e^{-\mathcal R/(2T)}\right\}e^{-2\mathcal R/T}.
$$

Consequently, if $W_f$ is the $1$-Wasserstein distance for the metric $d_f(x,y)=f(\|x-y\|)$, then for all Borel probability measures $\mu,\nu$ on $\mathbb R^d$ with finite Euclidean first moments,

$$
W_f(\mu P_T,\nu P_T)\le(1-c)W_f(\mu,\nu).
$$

Here $\mu P_T$ is the law obtained by applying the kernel to an initial point of law $\mu$. The globally Lipschitz flow makes the coupled transition Borel measurable. The free-flight estimate applied against the constant trajectory $(0,0)$ bounds $\|q_T(x,v)\|$ by $(1+LT^2)\max\{\|x\|,\|x+Tv\|\}$, so $P_T$ preserves finite first moments. Integrating the pointwise bound against any coupling of $\mu$ and $\nu$ and taking the infimum gives the stated Wasserstein bound. The rate has no explicit dimension dependence once $K,\mathcal R,T$ are fixed.

## Depends on

- [Hamiltonian Monte Carlo and the leapfrog transition kernel](hamiltonian-monte-carlo-and-leapfrog-kernel.md)
- [Reflection coupling of isotropic Gaussian proposals](reflection-coupling-for-gaussian-proposals.md)
- [Concave distance transform for HMC contraction](hmc-concave-distance-transform.md)
- [Wasserstein distance of order $p$](../../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)

## Proof depends on

- [Free-flight comparison for exact Hamiltonian trajectories](hmc-exact-flow-free-flight-bounds.md)
- [Squared-distance contraction under synchronous exact HMC](hmc-synchronous-squared-distance-contraction.md)
- [Branchwise distance bounds for shifted momentum coupling](hmc-shifted-momentum-branch-bounds.md)
- [Wasserstein contraction of Markov kernels](wasserstein-contraction-of-markov-kernels.md)

## Remarks

The numbered locators refer to the arXiv preprint, not the refereed journal version. Theorem 2.3 gives the pointwise coupling estimate; the measure inequality is its Wasserstein consequence.

## Sources

- N. Bou-Rabee, A. Eberle, and R. Zimmer, *Coupling and convergence for Hamiltonian Monte Carlo*, Ann. Appl. Probab. 30(3) (2020), 1209–1250, [DOI:10.1214/19-AAP1528](https://doi.org/10.1214/19-AAP1528). In the [arXiv preprint](https://arxiv.org/pdf/1805.00452), see Assumption 2.1 (p. 6), §§2.3.1–2.3.2 and (18)–(21) (p. 8), and Theorem 2.3 and (25)–(32) (p. 13).
