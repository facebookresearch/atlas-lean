# Weak convergence of LAN experiments to the Gaussian shift limit

Any sequence of local experiments $\mathcal{E}_n = \{P_{n, h} : h \in \mathbb{R}^d\}$ satisfying local asymptotic normality at $0$ with symmetric positive definite Fisher information matrix $I \succ 0$ converges weakly in the Le Cam sense to the Gaussian shift experiment $\mathcal{G}_I = \{N_d(h, I^{-1}) : h \in \mathbb{R}^d\}$.

Let $d \ge 1$, let $I \in \mathbb{R}^{d \times d}$ be symmetric positive definite ($I \succ 0$), and let $\mathcal{E}_n = (\mathcal{X}_n, \mathcal{A}_n, \{P_{n, h} : h \in \mathbb{R}^d\})$ be a sequence of statistical experiments indexed by $\mathbb{R}^d$. Assume that there exist measurable random vectors $\Delta_n : \mathcal{X}_n \to \mathbb{R}^d$ such that under $P_{n, 0}$:

1. $\Delta_n \xrightarrow{d} N_d(0, I)$ as $n \to \infty$;
2. for every $h \in \mathbb{R}^d$,

$$
\log \frac{dP_{n, h}}{dP_{n, 0}} = h^\top \Delta_n - \frac{1}{2} h^\top I h + o_{P_{n, 0}}(1) \qquad \text{as } n \to \infty.
$$

Then $\mathcal{E}_n$ converges weakly to the Gaussian shift experiment $\mathcal{G}_I = (\mathbb{R}^d, \mathcal{B}(\mathbb{R}^d), \{N_d(h, I^{-1}) : h \in \mathbb{R}^d\})$: for every finite nonempty subset $K \subset \mathbb{R}^d$,

$$
\lim_{n \to \infty} \Delta(\mathcal{E}_{n, K}, \mathcal{G}_{I, K}) = 0.
$$

## Proof sketch

In the limit experiment $\mathcal{G}_I$, for $X \sim N_d(0, I^{-1})$ the Radon–Nikodym derivative is $\frac{dN_d(h, I^{-1})}{dN_d(0, I^{-1})}(X) = \exp\bigl(h^\top (I X) - \frac{1}{2} h^\top I h\bigr)$, where $\Delta = I X \sim N_d(0, I)$. For any finite nonempty $K \subset \mathbb{R}^d$ with $0 \in K$ (enlarging $K$ by $0$ if needed), conditions (1)–(2) together with continuous mapping imply that under $P_{n, 0}$, the finite-dimensional likelihood-ratio vector $\bigl(dP_{n, h}/dP_{n, 0}\bigr)_{h \in K}$ converges in distribution in $[0, \infty)^K$ to $\bigl(\exp(h^\top \Delta - \frac{1}{2} h^\top I h)\bigr)_{h \in K}$, which has the exact same law as $\bigl(dN_d(h, I^{-1})/dN_d(0, I^{-1})\bigr)_{h \in K}$ under $N_d(0, I^{-1})$. Because $N_d(h, I^{-1}) \ll N_d(0, I^{-1})$ for every $h \in K$ (equivalently each limit has mean $1$, giving $P_{n, h} \lhd P_{n, 0}$ by Le Cam's first lemma and shifted convergence under each $h_0 \in K$ by Le Cam's third lemma), the likelihood-ratio process convergence criterion yields $\Delta(\mathcal{E}_{n, K}, \mathcal{G}_{I, K}) \to 0$.

## Depends on

- [Weak convergence of statistical experiments](../weak-convergence-of-experiments/weak-convergence-of-experiments.md)
- [Gaussian shift and white noise limit experiments](../local-asymptotic-efficiency-and-equivalence/gaussian-shift-limit-experiment.md)

## Proof depends on

- [Likelihood-ratio process convergence criterion for weak convergence of experiments](../weak-convergence-of-experiments/likelihood-ratio-process-convergence-criterion.md)
- [Le Cam's first lemma (general contiguity characterization)](le-cam-first-lemma-general.md)
- [Le Cam's third lemma (general law shift under contiguity)](le-cam-third-lemma-general.md)

## Sources

- L. Le Cam, "Limits of experiments", *Proceedings of the Sixth Berkeley Symposium on Mathematical Statistics and Probability*, Vol. 1, University of California Press, 1972, 245–261, [Project Euclid](https://projecteuclid.org/ebooks/berkeley-symposium-on-mathematical-statistics-and-probability/Proceedings-of-the-Sixth-Berkeley-Symposium-on-Mathematical-Statistics-and-Probability/chapter/Limits-of-experiments/bsmsp/1200514104).
- A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Section 9.2, [DOI:10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256).
- H. Strasser, *Mathematical Theory of Statistics*, Walter de Gruyter, 1985, Theorem 80.2, [DOI:10.1515/9783110850826](https://doi.org/10.1515/9783110850826).
