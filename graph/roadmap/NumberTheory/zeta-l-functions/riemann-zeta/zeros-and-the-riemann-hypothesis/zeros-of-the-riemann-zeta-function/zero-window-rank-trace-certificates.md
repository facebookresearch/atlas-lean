# Rank–trace estimates for extracting distinct and simple zeros

Let $f$ be analytic on the strip $0<\operatorname{Re}s<1$. Here a zero means a zero of $f$ in this strip, and $m_\rho$ is the order of the zero $\rho$. Suppose that for some constant $A$ and every real $t$ only finitely many zeros satisfy $t<\operatorname{Im}\rho\le t+1$, at most $A\log(|t|+3)$ of them counted with multiplicity, and that $f$ has the same order at $1-\overline\rho$ as at $\rho$ for every zero $\rho$. Put $\gamma_\rho=(\rho-1/2)/i$.

Fix real numbers $0<\lambda\le1$, $a>0$, $\delta>0$ and $B$. For all sufficiently large $T$, with a threshold that depends only on $A$, $\lambda$, $a$, $\delta$ and $B$, the following holds. Let $L=\lambda\log(T/2\pi)$, let $d\ge0$ be an integer with $2\pi d\le LT$, and let $\phi:\mathbb R\to\mathbb R$ be three times continuously differentiable with support in $[-L/2,L/2]$, $\int|\phi'''|\le B$ and $\int\phi^2\ge aL$. With $\tau_k=T+2\pi k/L$ put

$$
h_k(z)=\int_{\mathbb R}\phi(u)e^{i(z-\tau_k)u}\,du,\qquad
G_{kl}=\frac1{L\int\phi^2}\sum_\rho m_\rho\,h_k(\gamma_\rho)\,\overline{h_l(\overline{\gamma_\rho})}\qquad(0\le k,l<d),
$$

where $\rho$ runs over all zeros; these series converge absolutely. Let $N$ be the number of zeros with $T<\operatorname{Im}\rho\le2T$ counted with multiplicity, $D$ the number of distinct ones, and $D_0$ and $S$ the numbers of distinct ones and of simple ones on the line $\operatorname{Re}\rho=1/2$. Then, with $\|G\|_F^2=\sum_{k,l}|G_{kl}|^2$,

$$
\begin{aligned}
4\operatorname{Re}\operatorname{tr}G-\|G\|_F^2&\le2N+S+\delta T,\\
4\operatorname{Re}\operatorname{tr}G-\|G\|_F^2&\le N+D_0+D+\delta T.
\end{aligned}
$$

## Depends on

- [Zeros in a window](window-zeros.md)
- [The open critical strip](open-critical-strip.md)
- [Count with multiplicity](count-with-multiplicity.md)
- [Simple distinct points on the line](count-simple-on-line.md)

## Proof depends on

- [Rank–trace inequality with multiplicities](rank-trace-inequality-multiplicities.md)
- [Parseval's identity on the circle](../../../../../Analysis/harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md)

## Sources

- Anthropic, *formal-math*, commit `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`, `zeta23/Zeta23/Assembly/Certificate.lean`, lines 22–63 (not read; unverified).
- Anthropic, *formal-math*, commit `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`, `zeta23/Zeta23/Assembly/CertificateC3.lean`, lines 22–48 (not read; unverified).

This form of the certificate is derived here.
