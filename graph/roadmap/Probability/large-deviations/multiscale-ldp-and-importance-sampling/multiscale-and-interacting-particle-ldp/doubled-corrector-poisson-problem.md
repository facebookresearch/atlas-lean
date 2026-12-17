# The doubled-corrector Poisson problem

Let $\mathcal P_2(\mathbb R)$ be the space of Borel probability laws with finite second moment, equipped with the $2$-Wasserstein metric. Let $b,f,\tau_1,\tau_2$ be real Borel functions on $\mathbb R^2\times\mathcal P_2(\mathbb R)$. For every $(x,\mu)\in\mathbb R\times\mathcal P_2(\mathbb R)$, consider the frozen Itô equation

$$
dY_t=f(x,Y_t,\mu)\,dt+\tau_1(x,Y_t,\mu)\,dW_t+\tau_2(x,Y_t,\mu)\,dB_t,
$$

where $W$ and $B$ are independent standard real Brownian motions. Assume that this equation has a nonexplosive weak solution, unique in law for each initial law, and a unique invariant Borel probability law $\pi_{x,\mu}$, meaning that the law of $Y_t$ is $\pi_{x,\mu}$ at every time $t\ge 0$ if $Y_0$ has that law. Its generator on twice continuously differentiable real functions is

$$
\mathcal L_{x,\mu}v(y)=f(x,y,\mu)v'(y)+\tfrac12(\tau_1^2+\tau_2^2)(x,y,\mu)v''(y).
$$

Assume that for every $(x,\mu)$ the function $b(x,\cdot,\mu)$ is integrable with mean zero under $\pi_{x,\mu}$. Take a family $\Phi$ defined on $\mathbb R^2\times\mathcal P_2(\mathbb R)$ such that, for every $(x,\mu)$, $\Phi(x,\cdot,\mu)\in C^2(\mathbb R;\mathbb R)$ is integrable with mean zero under $\pi_{x,\mu}$ and solves $\mathcal L_{x,\mu}\Phi(x,\cdot,\mu)=-b(x,\cdot,\mu)$. For every $x,y\in\mathbb R$, assume that $\mu\mapsto\Phi(x,y,\mu)$ is Lions differentiable on $\mathcal P_2(\mathbb R)$, and fix a real Borel representative $(x,y,\mu,z)\mapsto\partial_\mu\Phi(x,y,\mu)[z]$ with $\partial_\mu\Phi(x,y,\mu)[\cdot]\in L^2(\mathbb R,\mu)$ for each $(x,y,\mu)$. This means that on a fixed atomless probability space the lift $\xi\mapsto\Phi(x,y,\mathcal L(\xi))$ is Fréchet differentiable on the real $L^2$ space, and its derivative at $\xi$ with law $\mu$, applied to $H$ in the same $L^2$ space, is $\mathbb E[\partial_\mu\Phi(x,y,\mu)[\xi]H]$. Here $\mathcal L(\xi)$ denotes the law of $\xi$.

For $x,\bar x\in\mathbb R$ and $\mu\in\mathcal P_2(\mathbb R)$, the doubled-corrector problem asks for $\chi\in C^2(\mathbb R^2;\mathbb R)$, integrable under $\pi_{x,\mu}\otimes\pi_{\bar x,\mu}$, satisfying

$$
\begin{aligned}
(\mathcal L_{x,\mu}^{(y)}+\mathcal L_{\bar x,\mu}^{(\bar y)})\chi(y,\bar y)&=-b(x,y,\mu)\,\partial_\mu\Phi(\bar x,\bar y,\mu)[x],\\
\int_{\mathbb R^2}\chi(y,\bar y)\,\pi_{x,\mu}(dy)\pi_{\bar x,\mu}(d\bar y)&=0.
\end{aligned}
$$

The first equality holds for every $(y,\bar y)\in\mathbb R^2$. Each superscript specifies which fast coordinate the operator differentiates, with the other held fixed. The derivative on the right is evaluated using the fixed Borel representative.

## Depends on

None.

## Proof depends on

None.

## Sources

- Z. W. Bezemek and K. Spiliopoulos, Moderate deviations for fully coupled multiscale weakly interacting particle systems, Stoch. Partial Differ. Equ. Anal. Comput. 12 (2024), 1265–1373, doi:10.1007/s40072-023-00301-0, arXiv:2202.08403v3, Section 6, proof of Proposition 6.3, equations (59)–(63); Appendix D, Definition D.1 for the lift.
