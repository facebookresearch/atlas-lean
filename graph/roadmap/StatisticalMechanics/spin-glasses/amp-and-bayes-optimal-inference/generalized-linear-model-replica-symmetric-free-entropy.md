# Replica-symmetric free-entropy formula for high-dimensional generalized linear models

Consider the generalized linear model with $m_n/n\to\alpha>0$, written as

$$
Y_\mu=\varphi\!\left(\frac1{\sqrt n}[\Phi X^*]_\mu,A_\mu\right)+\sqrt\Delta\,Z_\mu.
$$

Here the $Z_\mu$ are i.i.d. standard Gaussian, the $A_\mu$ are i.i.d. with law $P_A$, and the two families are independent of each other and of the signal $X^*$ and the design $\Phi$. The density $P_{\mathrm{out}}(y\mid x)$, and with it $f_n$ and $f_{\mathrm{RS}}$, is taken with respect to one fixed reference measure $\nu$ on the outputs: Lebesgue measure on $\mathbb R$ if $\Delta>0$, and counting measure on $\mathbb N$ if $\Delta=0$. The formula is not claimed for other reference measures.

Assume that: (1) $P_0$ has finite third moment and at least two support points; (2) for some $\gamma>0$, the $(2+\gamma)$ moments of $\varphi(n^{-1/2}[\Phi X^*]_\mu,A_\mu)$ are bounded uniformly in $n$ and in the row $1\le\mu\le m_n$; (3) the independent design entries have mean $0$, variance $1$, and uniformly bounded third moments; (4) for $P_A$-almost every $a$, the map $x\mapsto\varphi(x,a)$ is continuous almost everywhere; and (5) either $\Delta>0$, or $\Delta=0$ and $\varphi$ takes values in $\mathbb N$.

**Theorem (Barbier–Krzakala–Macris–Miolane–Zdeborová, 2019, Theorem 1).** The normalized expected log-partition function has the limit

$$
\lim_{n\to\infty}f_n
=\sup_{q\in[0,\rho]}\inf_{r\ge0}f_{\mathrm{RS}}(q,r;\rho)
=\sup_{(q,r)\in\Gamma}f_{\mathrm{RS}}(q,r;\rho).
$$

If $P_{\mathrm{out}}$ is informative—some $P_{\mathrm{out}}(y\mid\cdot)$ is not almost everywhere constant—then the two extrema are attained by the same pairs $(q,r)$.

## Depends on

- [Replica-symmetric potential and state-evolution fixed points of a generalized linear model](generalized-linear-model-replica-symmetric-potential.md)

## Proof depends on

- [Fundamental adaptive-interpolation sum rule for generalized linear models](generalized-linear-model-adaptive-interpolation-sum-rule.md): the scalar-channel identity under the strong interpolation hypotheses
- [Nishimori identity for Bayes-optimal planted inference](nishimori-identity-for-bayesian-inference.md): Bayes-optimal overlap identities

## Expansion

In every step the reference measure of $P_{\mathrm{out}}$ and the laws of $Z$ and $A$ are those fixed above.

- Under the linked regular positive-noise interpolation hypotheses, prove that for every $\varepsilon\in B_n$ and $t\in(0,1)$,
  $\frac{d}{dt}f_{n,\varepsilon}(t)=-\frac12\mathbb E\big\langle\big(\frac1n\sum_{\mu=1}^m u'_{Y_{t,\mu}}(S_{t,\mu})\,u'_{Y_{t,\mu}}(s_{t,\mu})-r_\varepsilon(t)\big)\big(Q_n-q_\varepsilon(t)\big)\big\rangle_{n,t,\varepsilon}+\frac{r_\varepsilon(t)}2\big(q_\varepsilon(t)-\rho\big)+o_n(1)$,
  where $u_y(x)=\ln P_{\mathrm{out}}(y\mid x)$, $S_{t,\mu}$ and $s_{t,\mu}$ are the interpolated inputs of the $\mu$th output for the planted signal and for a posterior sample, and $o_n(1)\to0$ uniformly in $t$, $\varepsilon$ and the interpolation functions (Barbier, Krzakala, Macris, Miolane and Zdeborová, 2019, SI Proposition 3 and Appendix A.5).
- Under the same regular positive-noise interpolation hypotheses, prove that $F_n(t,r_1,r_2)=\mathbb E\langle Q_n\rangle$, the posterior overlap averaged over all planted and channel randomness, in the two linked channels with $R_1$, $R_2$ replaced directly by $r_1$, $r_2$, whether or not the paths reach these values, is continuous from $D_n=\{(t,r_1,r_2)\in[0,1]\times\mathbb R_+^2:r_2\le\rho t+2s_n\}$ to $[0,\rho]$, with continuous nonnegative partial derivatives in $r_1$ and $r_2$ on the interior (Barbier, Krzakala, Macris, Miolane and Zdeborová, 2019, SI Proposition 6 and Appendix A.7).
- For the smooth approximation argument below assume $\Delta>0$. Prove that under the strong hypotheses (H1)–(H3) of SI §4 (prior supported in $[-S,S]$; $\varphi$ bounded and $C^2$ in its first argument with bounded first and second derivatives; independent standard Gaussian design entries), $\liminf_n f_n\ge\sup_{r\ge0}\inf_{q\in[0,\rho]}f_{\mathrm{RS}}(q,r)$ (Barbier, Krzakala, Macris, Miolane and Zdeborová, 2019, SI Proposition 7).
- Prove that under the same hypotheses $\limsup_n f_n\le\sup_{r\ge0}\inf_{q\in[0,\rho]}f_{\mathrm{RS}}(q,r)$ (Barbier, Krzakala, Macris, Miolane and Zdeborová, 2019, SI Proposition 8).
- Prove that $\sup_{r\ge0}\inf_{q\in[0,\rho]}f_{\mathrm{RS}}(q,r)=\sup_{q\in[0,\rho]}\inf_{r\ge0}f_{\mathrm{RS}}(q,r)$ when $\Psi_{P_{\mathrm{out}}}$ is convex, Lipschitz and nondecreasing (Barbier, Krzakala, Macris, Miolane and Zdeborová, 2019, SI §4.4 and Appendix D, Corollary 8).
- Prove that $\lim_n f_n=\sup_{q\in[0,\rho]}\inf_{r\ge0}f_{\mathrm{RS}}(q,r)$ when $P_0$ has a finite third moment and at least two support points, $\varphi$ satisfies (H2) and the design is Gaussian (stated without proof in Barbier, Krzakala, Macris, Miolane and Zdeborová, 2019, SI Appendix C.1, Lemma 17).
- Prove that for random vectors $U,V\in\mathbb R^n$ with all $2n$ entries independent and all displayed moments and expectations finite, and for $f\in C^3(\mathbb R^n)$, with $a_i=|\mathbb EU_i-\mathbb EV_i|$ and $b_i=|\mathbb E[U_i^2]-\mathbb E[V_i^2]|$,
  $|\mathbb Ef(U)-\mathbb Ef(V)|\le\sum_{i=1}^n\Big(a_i\mathbb E|\partial_if(U_{1:i-1},0,V_{i+1:n})|+\frac{b_i}2\mathbb E|\partial_i^2f(U_{1:i-1},0,V_{i+1:n})|+\frac12\mathbb E\int_{\min(0,U_i)}^{\max(0,U_i)}|\partial_i^3f(U_{1:i-1},s,V_{i+1:n})|(U_i-s)^2\,ds+\frac12\mathbb E\int_{\min(0,V_i)}^{\max(0,V_i)}|\partial_i^3f(U_{1:i-1},s,V_{i+1:n})|(V_i-s)^2\,ds\Big)$
  (used without proof in Barbier, Krzakala, Macris, Miolane and Zdeborová, 2019, SI Appendix C.1, Theorem 5, citing Korada and Montanari, 2011, *Applications of the Lindeberg principle in communications and statistical learning*, Theorem 2).
- Prove that for $\varphi$ of class $C^\infty$ with compact support, the free entropy with design entries independent of mean 0, variance 1 and bounded third moments differs from the Gaussian-design free entropy by at most $C/\sqrt n$ (Barbier, Krzakala, Macris, Miolane and Zdeborová, 2019, SI Lemma 18).
- Prove that for every $\epsilon>0$ there is a compactly supported $\hat\varphi\in C^\infty$ with $\mathbb E(\varphi(\sqrt\rho G,A)-\hat\varphi(\sqrt\rho G,A))^2\le\epsilon$ and the same bound, uniformly in the row $1\le\mu\le m_n$, for $n^{-1/2}[\Phi X^*]_\mu$ in place of $\sqrt\rho G$ for large $n$ (Barbier, Krzakala, Macris, Miolane and Zdeborová, 2019, SI Proposition 26).
- For $\Delta>0$, prove that replacing $\varphi$ by $\hat\varphi$ changes $\frac1nI(X^*;Y\mid\Phi)$ and the replica-symmetric formula by at most $C\sqrt\epsilon$ for large $n$ (Barbier, Krzakala, Macris, Miolane and Zdeborová, 2019, SI Lemmas 19 and 20 and Proposition 25).
- Under the hypotheses of the theorem, including the moment bound uniform in the row, prove that $\lim_nf_n=\sup_{q\in[0,\rho]}\inf_{r\ge0}f_{\mathrm{RS}}(q,r;\rho)$ also when $\Delta=0$ and $\varphi$ takes values in $\mathbb N$ (Barbier, Krzakala, Macris, Miolane and Zdeborová, 2019, SI Appendix C.3).

## Sources

- J. Barbier, F. Krzakala, N. Macris, L. Miolane, and L. Zdeborová, "Optimal errors and phase transitions in high-dimensional generalized linear models", *Proceedings of the National Academy of Sciences* 116 (2019), 5451–5460, Theorem 1 and Methods and Proofs, “Main Theorems” and “Sketch of Proof by the Adaptive Interpolation Method”; SI Appendix §2.1, Theorem 1, §4 and Appendix C, [doi:10.1073/pnas.1802705116](https://doi.org/10.1073/pnas.1802705116).
