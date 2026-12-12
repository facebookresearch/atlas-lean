# Constant Brownian-scale boundary of the O'Brien–Fleming design

In an equal-information $K$-look O'Brien–Fleming group-sequential design, rejecting when $|Z_k| \ge C_{\mathrm{OF}} / \sqrt{k/K}$ is equivalent to a constant stopping threshold $C_{\mathrm{OF}}$ on the Brownian-scale sum statistic $B(t_k)$, and the unique calibration constant $C_{\mathrm{OF}}(K, \alpha)$ lies between the fixed-sample critical value and the reflection-principle upper bound.

**Theorem (O'Brien–Fleming boundary characterization).** Let $(Z_1, \dots, Z_K)$ follow the [canonical joint-normal distribution](canonical-joint-normal-information-time-statistics.md) under $\theta = 0$ at equal information fractions $t_k = k/K$ ($k = 1, \dots, K$), with Brownian-scale statistics $B(t_k) = \sqrt{k/K}\,Z_k$. For any significance level $\alpha \in (0, 1)$, consider the O'Brien–Fleming boundary family $c_k(C) = C / \sqrt{k/K}$ ($C > 0$).

**1. (Constant $B$-scale equivalence.)** The rejection event $\bigcup_{k=1}^K \{|Z_k| \ge c_k(C)\}$ equals $\{\max_{1 \le k \le K} |B(t_k)| \ge C\}$.

**2. (Unique calibration and bounds.)** The function $g_K(C) = \mathbb{P}_0(\max_{1 \le k \le K} |B(t_k)| \ge C)$ is continuous and strictly decreasing from $1$ to $0$ on $(0, \infty)$, so there exists a unique constant $C_{\mathrm{OF}}(K, \alpha) > 0$ solving $g_K(C_{\mathrm{OF}}) = \alpha$. Moreover,

$$z_{\alpha/2} \le C_{\mathrm{OF}}(K, \alpha) \le z_{\alpha/4},$$

where the lower bound is attained at $K = 1$ and the upper bound holds uniformly for all $K \ge 1$ by Lévy's reflection principle for Brownian motion.

**Proof sketch.** Multiplying $|Z_k| \ge C / \sqrt{k/K}$ by $\sqrt{k/K} > 0$ immediately gives $|B(t_k)| \ge C$, proving (1). Since $(B(t_1), \dots, B(t_K))$ has a strictly positive multivariate Gaussian density on $\mathbb{R}^K$, the probability of exiting $[-C, C]^K$ is continuous and strictly decreasing from $1$ as $C \to 0^+$ to $0$ as $C \to \infty$, giving a unique $C_{\mathrm{OF}}(K, \alpha)$. Interpolating $(B(t_k))$ by a standard Brownian motion $W$ gives $|B(1)| \le \max_k |B(t_k)| \le \sup_{t \le 1} |W(t)|$, and hence

$$2\bigl(1 - \Phi(C)\bigr) = \mathbb{P}_0(|B(1)| \ge C) \le g_K(C) \le \mathbb{P}_0\Bigl(\sup_{0 \le t \le 1} |W(t)| \ge C\Bigr) \le 4\bigl(1 - \Phi(C)\bigr),$$

where the last inequality applies the reflection principle $\mathbb{P}(\sup_{t \le 1} W(t) \ge C) = 2(1 - \Phi(C))$ to $W$ and $-W$ and uses a union bound. Evaluating at $C = C_{\mathrm{OF}}$ yields $z_{\alpha/2} \le C_{\mathrm{OF}}(K, \alpha) \le z_{\alpha/4}$.

## Depends on

- [Canonical joint-normal information-time test statistics](canonical-joint-normal-information-time-statistics.md)

## Proof depends on

- [Canonical joint-normal information-time test statistics](canonical-joint-normal-information-time-statistics.md)

## Sources

- P. C. O'Brien and T. R. Fleming, "A multiple testing procedure for clinical trials", *Biometrics* 35(3) (1979), 549–556, Section 2, <https://doi.org/10.2307/2530245>.
- C. Jennison and B. W. Turnbull, *Group Sequential Methods with Applications to Clinical Trials*, Chapman & Hall/CRC (2000), Chapter 2 (O'Brien–Fleming constant $B$-scale boundary), <https://doi.org/10.1201/9780367805326>.
