# Iterative diagonal bounds on the AKPZ resolvent operators $\mathcal{H}^N_k$

Starting from $\mathcal{H}^N_2 = 0$, the operators $\mathcal{H}^N_k = -\mathcal{A}^N_-\big[(\mu - \mathcal{L}_0) + \mathcal{H}^N_{k-1}\big]^{-1}\mathcal{A}^N_+$ of the rescaled 2D AKPZ generator are bounded above at odd $k$ and below at even $k$ by explicit Fourier multipliers of the form $(-\mathcal{L}_0)\,\mathcal{S}^N_k$, built from truncated exponential series in $\tfrac12 \log L$.

Let $\lambda > 0$, let $N \ge 1$ be an integer, and let $\mathbb{T}^2 = (\mathbb{R}/2\pi\mathbb{Z})^2$. Let $h^N$ be the solution on $\mathbb{T}^2$ of the regularized AKPZ equation with Fourier cutoff $N$,

$$
\partial_t h^N = \tfrac12 \Delta h^N + \lambda\, \Pi_N\big((\Pi_N \partial_1 h^N)^2 - (\Pi_N \partial_2 h^N)^2\big) + \xi, \qquad h^N(0) = \tilde\eta,
$$

where $\Pi_N$ keeps the Fourier modes $|k| \le N$, $\xi$ is a space-time white noise and $\tilde\eta$ an independent Gaussian free field on $\mathbb{T}^2$: this is the [regularized 2D AKPZ equation](critical-2d-stochastic-burgers-and-anisotropic-kpz-equations.md) on $\mathbb{T}^2_N$ after the diffusive rescaling $H_N(t, x) = h^N(t/N^2, x/N)$, an equality in law. The solution is stationary modulo constants only: its nonzero Fourier modes form a stationary process, while the spatial mean, driven by the zero mode of the full noise $\xi$ and of the nonlinearity, is not stationary. The nonlinearity does not see the mean. The field $u^N = (-\Delta)^{1/2} h^N$ has the mean-zero spatial white noise $\eta$ on $\mathbb{T}^2$ as a stationary law. Represent $L^2(\eta)$ by the Fock space $\Gamma L^2 = \bigoplus_{n \ge 0} \Gamma L^2_n$ of symmetric kernels $\hat\varphi_n$ on $(\mathbb{Z}^2 \setminus \{0\})^n$, with $\langle f, g \rangle = \sum_n n!\, \langle f_n, g_n \rangle$, and write $k_{1:n} = (k_1, \dots, k_n)$ and $|k_{1:n}|^2 = |k_1|^2 + \dots + |k_n|^2$. The generator of $u^N$ is $\mathcal{L}_0 + \mathcal{A}^N_+ + \mathcal{A}^N_-$ ([Fock-space decomposition](fock-space-generator-decomposition.md)), where $-\mathcal{L}_0$ acts on $\Gamma L^2_n$ as the Fourier multiplier $\tfrac12 |k_{1:n}|^2$, and

$$
\mathcal{F}(\mathcal{A}^N_+ \varphi_n)(k_{1:n+1}) = n \lambda\, |k_1 + k_2|\, K^N_{k_1, k_2}\, \hat\varphi_n(k_1 + k_2, k_{3:n+1}), \qquad \mathcal{F}(\mathcal{A}^N_- \varphi_n)(k_{1:n-1}) = 2n(n-1)\lambda \sum_{\ell + m = k_1} |m|\, K^N_{k_1, -\ell}\, \hat\varphi_n(\ell, m, k_{2:n-1}),
$$

each right-hand side symmetrized in its arguments, all variables in $\mathbb{Z}^2 \setminus \{0\}$, a kernel with an argument equal to $0$ or in an absent chaos being set to $0$ (so $\mathcal{A}^N_+ \varphi_0 = 0$ and $\mathcal{A}^N_- \varphi_0 = \mathcal{A}^N_- \varphi_1 = 0$), with $K^N_{\ell, m} = \frac{1}{2\pi}\,\frac{\ell_2 m_2 - \ell_1 m_1}{|\ell|\,|m|}\, \mathbb{1}_{\{0 < |\ell| \le N,\ 0 < |m| \le N,\ |\ell + m| \le N\}}$. The operator $\mathcal{A}^N_+$ maps $\Gamma L^2_n$ to $\Gamma L^2_{n+1}$, $\mathcal{A}^N_-$ maps it to $\Gamma L^2_{n-1}$, and $-\mathcal{A}^N_+$ is the adjoint of $\mathcal{A}^N_-$.

For $\mu > 0$ let $\mathcal{H}^N_2 = 0$ and $\mathcal{H}^N_k = -\mathcal{A}^N_-\big[(\mu - \mathcal{L}_0) + \mathcal{H}^N_{k-1}\big]^{-1}\mathcal{A}^N_+$ for $k \ge 3$; these operators are positive and leave every $\Gamma L^2_n$ invariant. For $x > 0$, $z \ge 1$ and integers $k \ge 0$, let

$$
L(x, z) = \lambda^2\big(z + \log(1 + x^{-1})\big) + 1, \qquad \mathrm{LB}_k(x, z) = \sum_{j=0}^{k} \frac{\big(\tfrac12 \log L(x, z)\big)^j}{j!}, \qquad \mathrm{UB}_k(x, z) = \frac{L(x, z)}{\mathrm{LB}_k(x, z)}.
$$

Fix $\delta > 0$ and set $z_k(n) = K_1(\lambda^2 \vee 1)(n + k)^{3 + 2\delta}$ and $f_k(n) = K_2 \sqrt{z_k(n)}$, where $K_1$ is a sufficiently large absolute constant and $K_2 = K_2(\lambda)$ is sufficiently large depending on $\lambda$. Let $\mathcal{S}^N_2 = 0$ and, for $k \ge 3$,

$$
\mathcal{S}^N_k = f_k(\mathcal{N})\, \sigma^N_k\big(\mu - \mathcal{L}_0, z_k(\mathcal{N})\big) \ \text{ for odd } k, \qquad \mathcal{S}^N_k = \frac{\sigma^N_k\big(\mu - \mathcal{L}_0, z_k(\mathcal{N})\big) - f_k(\mathcal{N})}{f_k(\mathcal{N})} \ \text{ for even } k,
$$

where $\mathcal{N}$ is the number operator ($g(\mathcal{N})$ multiplies $\Gamma L^2_n$ by $g(n)$), $\sigma^N_k(x, z) = \mathrm{UB}_{(k-3)/2}(x/N^2, z)$ for odd $k$ and $\sigma^N_k(x, z) = \mathrm{LB}_{k/2 - 1}\big((x \vee 1)/N^2, z\big)$ for even $k$, and $\sigma^N_k(\mu - \mathcal{L}_0, z)$ is the Fourier multiplier $\sigma^N_k\big(\mu + \tfrac12 |k_{1:n}|^2, z\big)$ on $\Gamma L^2_n$.

**Theorem (Cannizzaro–Erhard–Toninelli, Theorem 3.4).** For every integer $k \ge 1$ there are constants $c^+_{2k+1} = c^+_{2k+1}(\delta, \lambda) > 1$ and $c^-_{2k+2} = c^-_{2k+2}(\delta, \lambda) < 1$, independent of $\mu$ and $N$, such that, as quadratic forms on $\Gamma L^2$,

$$
\mathcal{H}^N_{2k+1} \le c^+_{2k+1}\, (-\mathcal{L}_0)\, \mathcal{S}^N_{2k+1}, \qquad \mathcal{H}^N_{2k+2} \ge c^-_{2k+2}\, (-\mathcal{L}_0)\, \mathcal{S}^N_{2k+2}.
$$

The constants can be chosen so that the sequences $(c^+_{2k+1})_{k \ge 1}$ and $(c^-_{2k+2})_{k \ge 1}$ converge to positive finite limits.

## Remarks

An absolute $K_2$ would not do. For $N = \mu = 1$ the operator $\mathcal{A}^N_+$ vanishes, since no two unit vectors of $\mathbb{Z}^2$ add up to a nonzero unit vector, so every $\mathcal{H}^N_k$ is $0$. But at fixed chaos $\mathrm{LB}_{k/2-1}/\sqrt{z_k}$ tends to $\lambda$ as $k \to \infty$, because its exponent $\tfrac12\log L$ grows only like $\log k$. With $\lambda > K_2$ the lower multiplier for large even $k$ would then be positive, which contradicts the lower bound.

With $c^-_2 = \tfrac12$, the source's explicit choice (3.18) (Theorem 3.4, p. 19) gives $c^+_3 = 3/\pi < 1$ at $k = 1$, so it cannot witness the strict inequality $c^+_{2k+1} > 1$, which the source's Lemmas 3.8 and 3.10 use at odd steps. The statement above keeps only the existence of the constants and the convergence of their sequences.

For even $k$ the source prints $\sigma_k(x, z) = \mathrm{LB}_{k/2-1}(x \vee 1, z)$ together with $\sigma^N_k(x, z) = \sigma_k(x/N^2, z)$ (3.15). Read literally this floors $x/N^2$ at $1$ and caps the logarithm in $L$ at $\log 2$, so that the lower bound no longer grows with $N$. Its proof uses the multiplier $\mathrm{LB}_{k/2-1}\big((x \vee 1)/N^2, z\big)$, which is the one stated here.

## Depends on

- [Ultraviolet-regularized critical 2D stochastic Burgers and anisotropic KPZ equations](critical-2d-stochastic-burgers-and-anisotropic-kpz-equations.md)
- [Wiener–Itô Fock-space decomposition of the 2D Burgers and AKPZ generators](fock-space-generator-decomposition.md)

## Proof depends on

- [Wiener–Itô Fock-space decomposition of the 2D Burgers and AKPZ generators](fock-space-generator-decomposition.md)

## Expansion

Cannizzaro–Erhard–Toninelli prove the theorem by induction on $k$ (Section 3.1, pp. 19–31): (3.16) at step $k$ gives (3.17) at step $k$, and (3.17) gives (3.16) at step $k + 1$, through the order reversal $0 < A \le B \iff 0 < B^{-1} \le A^{-1}$ (3.19). The steps a good expansion gives pages, with their hypotheses: Lemma 3.6 (p. 20), which splits $\langle \mathcal{Z}\mathcal{A}^N_+\varphi, \mathcal{A}^N_+\varphi \rangle$ for a diagonal operator $\mathcal{Z}$ into a diagonal part and two off-diagonal parts; Lemma 3.7 (p. 21), which compares such forms for two diagonal operators; Lemmas 3.8 and 3.9 (pp. 22–24), which bound the diagonal part from below and from above; and Lemma 3.10 (p. 25), which bounds the off-diagonal parts by $\lambda^2 C_{\mathrm{off}}$ times a diagonal form, with $C_{\mathrm{off}}$ independent of $\mu$, $\lambda$, $k$ and $N$.

## Sources

- G. Cannizzaro, D. Erhard, and F. Toninelli, *The stationary AKPZ equation: logarithmic superdiffusivity*, Comm. Pure Appl. Math. 76 (2023), 3044–3103, [Wiley](https://doi.org/10.1002/cpa.22108). Locators use the numbering and pages of arXiv:2007.12203v3: the rescaling (2.1)–(2.3) (p. 12), the Fourier form of the nonlinearity (2.9)–(2.12) (p. 13), Lemma 2.1 and the generator (2.18)–(2.20) (p. 15), the operators (3.7) and Lemma 3.2 (p. 17), the functions (3.10)–(3.15) and Definition 3.3 (pp. 18–19), Theorem 3.4 with (3.16)–(3.18) (p. 19).
