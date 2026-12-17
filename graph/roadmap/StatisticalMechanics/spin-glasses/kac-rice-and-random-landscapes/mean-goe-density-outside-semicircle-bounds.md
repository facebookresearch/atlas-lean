# Mean GOE density outside the semicircle and uniform exponential bounds

The mean eigenvalue density of a normalized GOE matrix has a precise asymptotic outside the semicircle bulk and uniform exponential upper and lower bounds on the whole real line.

Let $\rho_N$ be the mean empirical spectral density of $\operatorname{GOE}_N(N^{-1})$, whose entries on and above the diagonal are independent centered Gaussians satisfying $\operatorname{Var}(M_{ij})=(1+\delta_{ij})/(2N)$. This normalization has limiting semicircle support $[-\sqrt2,\sqrt2]$. Define

$$
\Phi(x)
:=\left(
-\frac{|x|\sqrt{x^2-2}}2
+\log\frac{|x|+\sqrt{x^2-2}}{\sqrt2}
\right)\mathbf{1}_{\{|x|\ge\sqrt2\}}\le0.
$$

**Lemma (Belius–Černý–Nakajima–Schmidt, 2022, Lemma 2.2).**

1. For every $\delta>0$, uniformly for $|x|>\sqrt2(1+\delta)$,

    $$
    \rho_N(x)
    =
    \frac{e^{N\Phi(x)}}
    {2\sqrt{\pi N}\,(x^2-2)^{1/4}
     (|x|+\sqrt{x^2-2})^{1/2+o(1)}}.
    $$

2. For every $\varepsilon>0$ and all sufficiently large $N$, for every $x\in\mathbb{R}$,

    $$
    e^{N\Phi(x)(1+\varepsilon)-N\varepsilon}
    \le \rho_N(x)
    \le e^{N\Phi(x)(1-\varepsilon)+N\varepsilon}.
    $$

## Depends on

- [Semicircle logarithmic potential and GOE extreme-eigenvalue rate function](goe-determinant-representation-and-semicircle-potential.md): semicircle support and the outside-bulk rate function
- [Joint eigenvalue density of the Gaussian orthogonal and unitary ensembles](../../../Probability/high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/gaussian-ensembles-joint-eigenvalue-density.md): normalized GOE spectral density

## Proof depends on

- Mehta's Hermite-function formula for $\rho_N$ (Belius–Černý–Nakajima–Schmidt, 2022, Appendix A, Lemma A.1)
- Deift–Gioev uniform Hermite asymptotics in the bulk, outside the bulk, and through the spectral edge (Appendix A, Lemma A.2)
- Airy-function asymptotics at positive and negative infinity (Appendix A, Lemma A.3)

## Expansion

- Define the Hermite functions $\varphi_n(x)=(2^n n!\sqrt\pi)^{-1/2}H_n(x)e^{-x^2/2}$ for $n\ge0$, where $H_n$ is the $n$th Hermite polynomial (Belius, Černý, Nakajima and Schmidt, 2021, arXiv:2104.06345v1, Appendix A).
- Prove that $\rho_N(x)=N^{-1/2}(A_N(x)+B_N(x))$ for every $x\in\mathbb R$, where $A_N(x)=\sum_{i=0}^{N-1}\varphi_i(\sqrt Nx)^2$, $B_N=S_N+\alpha_N$, $S_N(x)=\sqrt{N/2}\,\varphi_{N-1}(\sqrt Nx)J_N(x)$, $J_N(x)=\int_{-\infty}^{\infty}\tfrac12\operatorname{sgn}(\sqrt Nx-t)\varphi_N(t)\,dt$, and $\alpha_N(x)=\varphi_{N-1}(\sqrt Nx)\big/\int_{-\infty}^{\infty}\varphi_{N-1}(t)\,dt$ for odd $N$ and $\alpha_N=0$ for even $N$ (used without proof in Belius, Černý, Nakajima and Schmidt, 2021, arXiv:2104.06345v1, Appendix A, Lemma A.1, citing Mehta, 2004).
- Prove that $A_N(x)=N\varphi_N(\sqrt Nx)^2-\sqrt{N(N+1)}\,\varphi_{N-1}(\sqrt Nx)\varphi_{N+1}(\sqrt Nx)$ (used without proof in Belius, Černý, Nakajima and Schmidt, 2021, arXiv:2104.06345v1, Appendix A, Lemma A.1, citing Mehta, 2004).
- Prove that for every $\delta>0$, $N^{-1/2}A_N(x)\to\frac1{2\pi}\sqrt{2-x^2}$ uniformly for $x\in[0,\sqrt2(1-\delta)]$ (used without proof in Belius, Černý, Nakajima and Schmidt, 2021, arXiv:2104.06345v1, Appendix A, Lemma A.2(1), citing Mehta, 2004, and Lindsey).
- Prove that for every $\delta>0$, $\varphi_N(\sqrt Nx)=O(N^{-1/4})$ uniformly for $x\in[0,\sqrt2(1-\delta)]$ (used without proof in Belius, Černý, Nakajima and Schmidt, 2021, arXiv:2104.06345v1, Appendix A, Lemma A.2(2), citing Deift and Gioev, 2007).
- Prove that for every $\delta>0$, $\varphi_N(\sqrt Nx)=\frac{e^{N\Phi(x)}g(x)}{\sqrt{4\pi\sqrt{2N}}}(1+o(1))$ uniformly for $x\ge\sqrt2(1+\delta)$, where $g(x)=\left|\frac{x-\sqrt2}{x+\sqrt2}\right|^{1/4}+\left|\frac{x+\sqrt2}{x-\sqrt2}\right|^{1/4}$ (used without proof in Belius, Černý, Nakajima and Schmidt, 2021, arXiv:2104.06345v1, Appendix A, Lemma A.2(3), citing Deift and Gioev, 2007).
- Prove that for every $\delta>0$, uniformly for $x\in[\sqrt2(1-\delta),\sqrt2(1+\delta)]$, $\varphi_N(\sqrt Nx)=(2N)^{-1/4}\big((x+\sqrt2)(\sqrt2N^{2/3})^{1/4}|\hat f_N(x)|^{1/4}\operatorname{Ai}(f_N(x))(1+o(1))-(x+\sqrt2)^{-1}(\sqrt2N^{2/3})^{-1/4}|\hat f_N(x)|^{-1/4}\operatorname{Ai}'(f_N(x))(1+o(1))\big)$, where $\operatorname{Ai}$ is the Airy function and $f_N(x)=\sqrt2N^{2/3}(x-\sqrt2)\hat f_N(x)$ for an analytic function $\hat f_N$ that, for $\delta$ small enough, satisfies $0<c\le\hat f_N(x)<C$ on that interval for constants $c<C$ (used without proof in Belius, Černý, Nakajima and Schmidt, 2021, arXiv:2104.06345v1, Appendix A, Lemma A.2(4), citing Deift and Gioev, 2007).
- Prove that $\int_0^\infty\varphi_N(x)\,dx\sim(2N)^{-1/4}$, and that $\int_{\mathbb R}\varphi_{N-1}(x)\,dx=2(2N)^{-1/4}(1+o(1))$ for odd $N$ and $=0$ for even $N$ (used without proof in Belius, Černý, Nakajima and Schmidt, 2021, arXiv:2104.06345v1, Appendix A, Lemma A.2(5), citing Deift and Gioev, 2007).
- Prove that $\int_{-\infty}^x\varphi_N(t)\,dt=O(N^{-1/4})$ uniformly for $x\in\mathbb R$, and $\sup_{x\ge0}|J_N(x)|=O(N^{-1/4})$ (used without proof in Belius, Černý, Nakajima and Schmidt, 2021, arXiv:2104.06345v1, Appendix A, Lemma A.2(6), citing Deift and Gioev, 2007).
- Prove that for every $\delta>0$ there is $c>0$ with $\int_{\sqrt2(1+\delta)}^\infty|\varphi_N(\sqrt Nx)|\,dx\le e^{-cN}$ for all large enough $N$ (used without proof in Belius, Černý, Nakajima and Schmidt, 2021, arXiv:2104.06345v1, Appendix A, Lemma A.2(7), citing Deift and Gioev, 2007).
- Prove the asymptotics of the Airy function and its derivative as $y\to\infty$: $\operatorname{Ai}(y)\sim\frac{1}{2\sqrt\pi y^{1/4}}e^{-\frac23y^{3/2}}$, $\operatorname{Ai}'(y)\sim-\frac{y^{1/4}}{2\sqrt\pi}e^{-\frac23y^{3/2}}$, $\operatorname{Ai}(-y)=\frac{1}{\sqrt\pi y^{1/4}}\sin\left(\frac23y^{3/2}+\frac\pi4\right)+o(y^{-1/4})$ and $\operatorname{Ai}'(-y)=-\frac{y^{1/4}}{\sqrt\pi}\cos\left(\frac23y^{3/2}+\frac\pi4\right)+o(y^{1/4})$ (used without proof in Belius, Černý, Nakajima and Schmidt, 2021, arXiv:2104.06345v1, Appendix A, Lemma A.3, citing Abramowitz and Stegun, 1964).

## Sources

- D. Belius, J. Černý, S. Nakajima, and M. A. Schmidt, "Triviality of the Geometry of Mixed $p$-Spin Spherical Hamiltonians with External Field", *Journal of Statistical Physics* 186 (2022), article 12, Lemma 2.2 and Appendix A, [doi:10.1007/s10955-021-02855-6](https://doi.org/10.1007/s10955-021-02855-6).
- arXiv:2104.06345v1 (2021), read; published as *Journal of Statistical Physics* 186 (2022), article 12.
