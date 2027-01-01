# Chernoff–Savage theorem

Two-sample linear rank statistics with smooth scores are asymptotically normal, with an explicit variance, and the normal-scores test is at least as efficient as the $t$-test against every shift family with finite variance and finite normal-scores efficacy.

**Theorem (Chernoff–Savage).** Let $X_1, \dots, X_m$ i.i.d. with continuous distribution function $F$ and $Y_1, \dots, Y_n$ i.i.d. with continuous $G$ be independent, $N = m + n$, $\lambda_N = m/N \to \lambda \in (0, 1)$, $H = \lambda F + (1-\lambda) G$, and $T_N = m^{-1}\sum_{i=1}^N J\bigl(\tfrac{i}{N+1}\bigr) Z_{N,i}$, where $Z_{N,i} = 1$ if the $i$-th smallest pooled observation is an $X$. Assume $J$ is twice differentiable on $(0,1)$ with $|J^{(k)}(u)| \le K [u(1-u)]^{-k-1/2+\delta}$ for $k = 0,1,2$ and some $\delta > 0$. Define the centred functions

$$
\psi_F(z) = \int \bigl(\mathbf{1}\{z \le x\} - F(x)\bigr) J'(H(x))\, dF(x), \qquad \psi_G(z) = \int \bigl(\mathbf{1}\{z \le x\} - G(x)\bigr) J'(H(x))\, dF(x),
$$

so that $\psi_F(X_1)$ and $\psi_G(Y_1)$ are almost surely finite and square integrable under the growth bounds (since $1 - H \ge \lambda(1 - F)$, $1 - H \ge (1-\lambda)(1 - G)$ and similarly at the lower end), and

$$
\sigma^2 = \frac{1}{\lambda} \operatorname{Var}\bigl( J(H(X_1)) + \lambda\, \psi_F(X_1) \bigr) + (1 - \lambda)\operatorname{Var}\bigl( \psi_G(Y_1) \bigr).
$$

If $\sigma^2 > 0$, then $\sqrt{N}\bigl(T_N - \int J(H_N(x))\, dF(x)\bigr)/\sigma \rightsquigarrow N(0, 1)$, where $H_N = \lambda_N F + (1-\lambda_N) G$. For the normal scores $J = \Phi^{-1}$ and shift alternatives $G(x) = F(x - \Delta)$ with $F$ having a density $f$, finite variance $\sigma_F^2$ and finite efficacy integral $\int_{\{0 < F < 1\}} f(x)^2/\varphi(\Phi^{-1}(F(x)))\, dx$ (the integrand is taken as zero off $\{0 < F < 1\}$; the integral can be infinite, e.g. for the uniform law, a case not covered here), the Pitman efficiency of the normal-scores test relative to the two-sample $t$-test is

$$
\sigma_F^2 \Bigl( \int_{\{0 < F < 1\}} \frac{f(x)^2}{\varphi\bigl(\Phi^{-1}(F(x))\bigr)}\, dx \Bigr)^2 \ \ge\ 1,
$$

with equality if and only if $F$ is normal.

## Expansion

The node decomposes into: the representation $T_N = \int J(\tfrac{N}{N+1}\hat H_N)\, d\hat F_m$ with empirical distribution functions; a Taylor expansion of $J$ around $H_N$ whose linear part is $L_N = \int J(H_N)\, d(\hat F_m - F) + \int J'(H_N)(\hat H_N - H_N)\, dF$; writing $\hat H_N - H_N = \lambda_N(\hat F_m - F) + (1 - \lambda_N)(\hat G_n - G)$ and expanding the empirical distribution functions observation by observation, $L_N$ becomes $m^{-1}\sum_i[J(H(X_i)) - \mathbb{E}J(H(X_1)) + \lambda\psi_F(X_i)] + (1-\lambda)n^{-1}\sum_j\psi_G(Y_j) + o_P(N^{-1/2})$, a sum of two independent i.i.d. averages of mean-zero square-integrable terms (the centring inside the integrals is what makes them finite: without it, $\int\mathbf{1}\{z \le x\}J'(H(x))\,dF(x)$ can diverge, e.g. for $J(u) = (1-u)^{-1/4}$), whose variances give $\sigma^2$; control of the remainders near $0$ and $1$ using the growth bounds on $J$ and weighted bounds on the empirical process; and the Lindeberg central limit theorem for $L_N$. The efficiency claim combines the efficacy of the normal-scores statistic, $\int (d/dx)\Phi^{-1}(F(x))\, f(x)\, dx = \int f^2/\varphi(\Phi^{-1}(F))\, dx$, with the Pitman–Noether formula and a variational inequality whose equality case forces $F$ to be normal.

## Depends on

- [Mann–Whitney U statistic](../../hypothesis-testing/rank-and-permutation-tests/mann-whitney-statistic-and-roc-area/mann-whitney-u.md)

## Proof depends on

- [Mann–Whitney U statistic](../../hypothesis-testing/rank-and-permutation-tests/mann-whitney-statistic-and-roc-area/mann-whitney-u.md)
- [Pitman–Noether theorem on asymptotic relative efficiency](pitman-noether-asymptotic-relative-efficiency.md)
- [Lindeberg–Feller central limit theorem](../../central-limit-theorems/lindeberg-feller-central-limit-theorem/lindeberg-feller-clt-triangular.md)

## Sources

- H. Chernoff and I. R. Savage, "Asymptotic normality and efficiency of certain nonparametric test statistics", *The Annals of Mathematical Statistics*, 1958, Theorem 1 and Section 4, <https://doi.org/10.1214/aoms/1177706436>.
