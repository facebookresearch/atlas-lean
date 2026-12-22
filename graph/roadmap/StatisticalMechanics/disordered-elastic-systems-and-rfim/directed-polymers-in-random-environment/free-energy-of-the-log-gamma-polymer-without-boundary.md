# Free energy of the log-gamma polymer without boundary

For the log-gamma polymer with i.i.d. bulk weights only and a fixed endpoint, the free energy has an explicit limit, and its fluctuations are at most of order $N^{1/3}$.

Fix $\mu > 0$ and take the [log-gamma polymer](log-gamma-polymer-with-boundary-weights.md) without boundary: weights $\{Y_{i,j} : i, j \in \mathbb{N}\}$ i.i.d. with $Y_{i,j}^{-1} \sim \operatorname{Gamma}(\mu, 1)$, and $Z_{(1,1),(m,n)}$ the sum over up-right paths from $(1,1)$ to $(m,n)$ of the product of the weights along the path, leaving out the weight at $(1,1)$. Let $\Psi_0$ and $\Psi_1$ be the digamma and trigamma functions, $\Psi_k(s) = \frac{d^{k+1}}{ds^{k+1}} \log \Gamma(s)$. Since $\Psi_1(0+) = \infty$, for $0 < s, t < \infty$ there is a unique $\theta = \theta_{s,t} \in (0, \mu)$ with

$$
\frac{\Psi_1(\mu - \theta)}{\Psi_1(\theta)} = \frac{s}{t},
$$

and one puts

$$
f_{s,t}(\mu) = -\big(s\,\Psi_0(\theta_{s,t}) + t\,\Psi_0(\mu - \theta_{s,t})\big).
$$

**Theorem (Seppäläinen, 2012).** Let $0 < s, t < \infty$.

1. $N^{-1} \log Z_{(1,1),(\lfloor N s \rfloor, \lfloor N t \rfloor)}$ converges to $f_{s,t}(\mu)$ in probability as $N \to \infty$.
2. There are finite constants $N_0$ and $C_0$, depending on $s$, $t$ and $\mu$, such that for all $b \ge 1$ and $N \ge N_0$,

    $$
    \mathbb{P}\Big( \big|\log Z_{(1,1),(\lfloor N s \rfloor, \lfloor N t \rfloor)} - N f_{s,t}(\mu)\big| \ge b N^{1/3} \Big) \;\le\; C_0\, b^{-3/2} .
    $$

Part 1 follows from part 2, as the source notes. In particular $\mathbb{E}\,\big|(\log Z_{(1,1),(\lfloor N s \rfloor, \lfloor N t \rfloor)} - N f_{s,t}(\mu))/N^{1/3}\big|^p$ is bounded for $N \ge N_0$ and $1 \le p < 3/2$. The source proves the theorem by comparing $Z_{(1,1),(m,n)}$ with the partition function of the model with boundary, where $\theta_{s,t}$ is the boundary parameter whose characteristic direction is $(s, t)$. It gives no matching lower bound for the fluctuations in part 2. The published proof of the comparison (its Lemma 7.1) uses a lemma (Lemma 5.4(ii) there, Lemma 5.5(ii) in the revised version) whose proof covered only part of the range of its parameter; the author's corrected version (arXiv:0911.2446v4, Introduction and the proof of its Lemma 5.5(ii)) and the erratum (p. 2057) complete it.

## Remarks

The source's claims beyond the statement above. Its (2.17) (p. 8 of arXiv:0911.2446v4; p. 27 of the published article (not read; unverified)) states the limit in part 1 as an almost sure limit. The proof of Theorem 2.4 (p. 40 of arXiv:0911.2446v4; p. 61 of the published article (not read; unverified)) gets convergence in probability from the bound of part 2 and says that the subadditive ergodic theorem gives the almost sure limit, without the argument. The source does not give the proof of the almost sure convergence.

## Depends on

- [Log-gamma directed polymer with stationary boundary weights](log-gamma-polymer-with-boundary-weights.md): the bulk weights and the partition functions $Z_{(1,1),(m,n)}$

## Proof depends on

- [Burke property of the log-gamma polymer](burke-property-of-the-log-gamma-polymer.md): the mean $\mathbb{E} \log Z_{m,n} = -m\Psi_0(\theta) - n\Psi_0(\mu - \theta)$ of the model with boundary
- [Free-energy variance of the stationary log-gamma polymer](free-energy-variance-of-the-stationary-log-gamma-polymer.md): the variance upper bound for the model with boundary, to which $Z_{(1,1),(m,n)}$ is compared
- [Exit-point bounds for the stationary log-gamma polymer](exit-point-bounds-for-the-stationary-log-gamma-polymer.md): the quenched exit-point tails behind the comparison of the two partition functions (the source's Lemma 7.1)

## Sources

- T. Seppäläinen, "Scaling for a one-dimensional directed polymer with boundary conditions", *The Annals of Probability* 40 (2012), 19–73, §2, (2.5), (2.14)–(2.19) and Theorem 2.4, proved in §7 with Lemma 7.1; numbering as in the author's corrected version [arXiv:0911.2446v4](https://arxiv.org/abs/0911.2446v4), whose Corollary 5.6, Lemma 5.5 and (7.5) are Corollary 5.5, Lemma 5.4 and (7.6) of the published article, [doi:10.1214/10-AOP617](https://doi.org/10.1214/10-AOP617).
- T. Seppäläinen, "Erratum to 'Scaling for a one-dimensional directed polymer with boundary conditions'", *The Annals of Probability* 45 (2017), 2056–2058, [doi:10.1214/16-AOP1096](https://doi.org/10.1214/16-AOP1096).
