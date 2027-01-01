# Pitman–Noether theorem on asymptotic relative efficiency

For tests whose statistics are asymptotically normal along all alternatives that shrink to the null hypothesis, not only along local ones, the Pitman relative efficiency is the ratio of squared efficacies, each efficacy being $\mu'(\theta_0)/\sigma(\theta_0)$.

**Theorem (Pitman–Noether).** Let $\Theta \subseteq \mathbb{R}$, $\theta_0$ interior, and consider two sequences of tests of $H_0 : \theta = \theta_0$ against $\theta > \theta_0$ rejecting for large $T_{n,j}$, $j = 1, 2$. Assume there are functions $\mu_j, \sigma_j$ with $\mu_j$ differentiable at $\theta_0$, $\mu_j'(\theta_0) > 0$, $\sigma_j$ continuous at $\theta_0$ with $\sigma_j(\theta_0) > 0$, such that for every sequence of sample sizes $n_k \to \infty$ and parameters $\theta_k \ge \theta_0$ with $\theta_k \to \theta_0$ (at any rate, so local scales $\sqrt{n_k}(\theta_k - \theta_0)$ may stay bounded or diverge), writing $n = n_k$ and $\theta_n = \theta_k$,

$$
\frac{\sqrt{n}\,\bigl(T_{n,j} - \mu_j(\theta_n)\bigr)}{\sigma_j(\theta_n)} \rightsquigarrow N(0, 1) \quad \text{under } P_{\theta_n}.
$$

Fix $0 < \alpha < \beta < 1$. The tests rejecting when $\sqrt{n}(T_{n,j} - \mu_j(\theta_0))/\sigma_j(\theta_0) > z_\alpha$ have asymptotic size $\alpha$ and local power $1 - \Phi(z_\alpha - h\, e_j)$ along sequences with $\sqrt n(\theta_n-\theta_0)\to h\in[0,\infty)$, with efficacy $e_j = \mu_j'(\theta_0)/\sigma_j(\theta_0)$. For alternatives $\theta_\nu \downarrow \theta_0$ and $j = 1, 2$, let $(n_{\nu,j})_\nu$ be any sample sizes with $n_{\nu,j} \to \infty$ such that the power of test $j$ with sample size $n_{\nu,j}$ at $\theta_\nu$ converges to $\beta$. Then

$$
\lim_{\nu \to \infty} \frac{n_{\nu,2}}{n_{\nu,1}} = \Bigl(\frac{e_1}{e_2}\Bigr)^2 = \frac{\mu_1'(\theta_0)^2/\sigma_1(\theta_0)^2}{\mu_2'(\theta_0)^2/\sigma_2(\theta_0)^2},
$$

the Pitman asymptotic relative efficiency of test 1 with respect to test 2.

## Expansion

The node needs: the local power formula along converging local sequences, obtained from the asymptotic normality and a Taylor expansion of $\mu_j$; power tending to one when $\sqrt{n_k}(\theta_k - \theta_0) \to \infty$, which follows from the same hypothesis because then $\sqrt{n_k}(\mu_j(\theta_k) - \mu_j(\theta_0)) \ge \tfrac12\mu_j'(\theta_0)\sqrt{n_k}(\theta_k - \theta_0) \to \infty$ while $\sigma_j(\theta_k) \to \sigma_j(\theta_0)$ (requiring the normal approximation only along local scales would allow tests that misbehave in the moderate-deviation regime); the Pitman definition through diverging sample-size sequences (the minimal hitting sample size is not used, because finitely many small-sample tests with arbitrary behaviour could otherwise determine it); the fact that $\sqrt{n_{\nu,j}}(\theta_\nu - \theta_0) \to (z_\alpha - z_\beta)/e_j$ with $z_\beta = \Phi^{-1}(1-\beta)$, proved by contradiction: along any subsequence with $\sqrt{n_{\nu,j}}(\theta_\nu - \theta_0) \to h \in [0, \infty]$ the power converges to $1 - \Phi(z_\alpha - h e_j)$ (to $1$ if $h = \infty$), which equals $\beta$ only for $h = (z_\alpha - z_\beta)/e_j$; and division of the two limits. Existence of such sequences follows from the local power formula and continuity in $h$. In LAN models with the requisite joint Gaussian limit of the statistic and the log-likelihood ratio and with matching covariance, Le Cam's third lemma provides the required asymptotic normality along converging local alternatives.

## Depends on

- [Le Cam's third lemma (general law shift under contiguity)](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-efficiency-and-adaptive-estimation/qmd-lan-and-le-cam-lemmas/le-cam-third-lemma-general.md)

## Proof depends on

- [Le Cam's third lemma (general law shift under contiguity)](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-efficiency-and-adaptive-estimation/qmd-lan-and-le-cam-lemmas/le-cam-third-lemma-general.md)

## Sources

- G. E. Noether, "On a theorem of Pitman", *The Annals of Mathematical Statistics*, 1955, Theorem 1, <https://doi.org/10.1214/aoms/1177728593>.
- A. W. van der Vaart, "Asymptotic Statistics", *Cambridge University Press*, 1998, Section 14.3, <https://doi.org/10.1017/cbo9780511802256>.
