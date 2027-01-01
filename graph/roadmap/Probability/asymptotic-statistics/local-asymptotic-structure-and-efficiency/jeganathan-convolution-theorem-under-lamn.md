# Jeganathan's convolution theorem under local asymptotic mixed normality

When log-likelihood ratios are asymptotically quadratic with a random information, as in explosive autoregressions or branching processes, regular estimators are still asymptotically no better than a mixed normal law whose mixing variable is the inverse limiting information.

**Theorem (Jeganathan).** Let $\Theta \subseteq \mathbb{R}^k$ be open, $\theta \in \Theta$, and let $(P_{n,\vartheta})_{\vartheta \in \Theta}$ be statistical experiments with nonsingular normalizing matrices $\delta_n \to 0$. Assume local asymptotic mixed normality at $\theta$: there are random vectors $\Delta_n$ and random symmetric positive definite matrices $J_n$, measurable with respect to the $n$-th observation, such that for every $h \in \mathbb{R}^k$

$$
\log \frac{dP_{n, \theta + \delta_n h}}{dP_{n, \theta}} = h^\top \Delta_n - \tfrac12 h^\top J_n h + o_{P_{n,\theta}}(1),
$$

and $(\Delta_n, J_n) \rightsquigarrow (J^{1/2} Z, J)$ under $P_{n,\theta}$, where $J$ is almost surely positive definite and $Z \sim N_k(0, I_k)$ is independent of $J$. Let $T_n$ be estimators that are regular in the sense that $(\delta_n^{-1}(T_n - \theta - \delta_n h), J_n) \rightsquigarrow (L, J)$ under $P_{n, \theta + \delta_n h}$ for every $h$, with a joint law not depending on $h$. Then there is a random vector $W$ such that

$$
L \overset{d}{=} J^{-1/2} Z + W, \qquad Z \text{ independent of } (J, W) \text{ conditionally on } J,
$$

so the conditional law of $L$ given $J$ is the convolution of $N_k(0, J^{-1})$ with the conditional law of $W$ given $J$.

## Expansion

The node needs the definition of LAMN experiments, contiguity of $P_{n,\theta+\delta_n h}$ and $P_{n,\theta}$ under LAMN (via Le Cam's first lemma, since the limit likelihood ratio has mean one), and the joint limit of $(T_n, \Delta_n, J_n)$ under alternatives from Le Cam's third lemma. The central lemma is a conditional characteristic-function identity: regularity forces $E[e^{i u^\top L} \mid J]$ to factor as $e^{-u^\top J^{-1} u/2}$ times a characteristic function, proved by integrating over a Gaussian prior on $h$ given $J$. The LAN convolution theorem is the special case of deterministic $J$.

## Depends on

- [Quadratic mean differentiability implies local asymptotic normality](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-efficiency-and-adaptive-estimation/qmd-lan-and-le-cam-lemmas/qmd-implies-local-asymptotic-normality.md)
- [Hájek–Le Cam multivariate convolution theorem via limit experiments](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-efficiency-and-adaptive-estimation/local-asymptotic-efficiency-and-equivalence/hajek-le-cam-multivariate-convolution-theorem.md)

## Proof depends on

- [Quadratic mean differentiability implies local asymptotic normality](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-efficiency-and-adaptive-estimation/qmd-lan-and-le-cam-lemmas/qmd-implies-local-asymptotic-normality.md)
- [Hájek–Le Cam multivariate convolution theorem via limit experiments](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-efficiency-and-adaptive-estimation/local-asymptotic-efficiency-and-equivalence/hajek-le-cam-multivariate-convolution-theorem.md)
- [Le Cam's third lemma (general law shift under contiguity)](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-efficiency-and-adaptive-estimation/qmd-lan-and-le-cam-lemmas/le-cam-third-lemma-general.md)

## Sources

- L. Le Cam and G. L. Yang, "Asymptotics in Statistics: Some Basic Concepts", *Springer*, 2000, Chapter 6, <https://doi.org/10.1007/978-1-4612-1166-2>.
