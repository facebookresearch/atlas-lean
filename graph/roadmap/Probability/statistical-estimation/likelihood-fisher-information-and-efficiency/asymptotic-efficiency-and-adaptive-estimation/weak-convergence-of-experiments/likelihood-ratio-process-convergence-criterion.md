# Likelihood-ratio process convergence criterion for weak convergence of experiments

A sequence of statistical experiments $\mathcal{E}_n$ converges weakly to $\mathcal{E}$ on $\Theta$ if and only if, for every finite nonempty $I \subseteq \Theta$, the standard measures converge weakly on $\Delta_{|I|-1}$, equivalently the finite-dimensional likelihood-ratio vectors $(dP_{n,\theta}/dP_{n,\theta_0})_{\theta \in I}$ converge in distribution under every $P_{n,\theta_0}$.

Let $\Theta$ be nonempty and let $\mathcal{E}_n = (\mathcal{X}_n, \mathcal{A}_n, \{P_{n,\theta} : \theta \in \Theta\})$ and $\mathcal{E} = (\mathcal{X}, \mathcal{A}, \{P_\theta : \theta \in \Theta\})$ be statistical experiments. For any finite nonempty $I \subseteq \Theta$ and $\theta_0 \in I$, write $dP_{n,\theta}/dP_{n,\theta_0}$ for the Radon–Nikodym derivative of the $P_{n,\theta_0}$-absolutely continuous part of $P_{n,\theta}$ (in $[0, \infty)$ $P_{n,\theta_0}$-a.e.), and similarly $dP_\theta/dP_{\theta_0}$ under $P_{\theta_0}$. Then the following three conditions are equivalent:

1. $\mathcal{E}_n \to \mathcal{E}$ weakly, i.e. $\Delta(\mathcal{E}_{n, I}, \mathcal{E}_I) \to 0$ for every finite nonempty $I \subseteq \Theta$.
2. For every finite nonempty $I \subseteq \Theta$, the standard probability measures $\mu_{\mathcal{E}_{n, I}}$ converge weakly on the compact simplex $\Delta_{|I|-1}$ to $\mu_{\mathcal{E}_I}$.
3. For every finite nonempty $I \subseteq \Theta$ and every $\theta_0 \in I$, the finite-dimensional likelihood-ratio vector

$$
\left(\frac{dP_{n,\theta}}{dP_{n,\theta_0}}\right)_{\theta \in I} \xrightarrow{d} \left(\frac{dP_\theta}{dP_{\theta_0}}\right)_{\theta \in I} \qquad \text{in } [0, \infty)^I \text{ under } P_{n, \theta_0} \text{ and } P_{\theta_0} \text{ respectively.}
$$

When $\mathcal{E}$ is homogeneous on $I$ (meaning $P_\theta \ll P_{\theta_0}$ for every $\theta \in I$ for a fixed $\theta_0 \in I$), condition (3) for that single base point $\theta_0$ already implies (1)–(2), because $\mathbb{E}_{P_{\theta_0}}[dP_\theta/dP_{\theta_0}] = 1$ prevents escape of likelihood-ratio mass to infinity.

## Proof sketch

$(1) \iff (2)$: Fix a finite nonempty $I \subseteq \Theta$ with $|I| = k$. By Le Cam's randomization criterion, $\Delta(\mathcal{E}_{n,I}, \mathcal{E}_I) \to 0$ holds iff the Bayes risks $r_\pi(\mathcal{E}_{n,I}, W) \to r_\pi(\mathcal{E}_I, W)$ uniformly over all finite decision problems with $\|W\|_\infty \le 1$, equivalently $\int_{\Delta_{k-1}} \psi\,d\mu_{\mathcal{E}_{n,I}} \to \int_{\Delta_{k-1}} \psi\,d\mu_{\mathcal{E}_I}$ uniformly over every equicontinuous bounded family of concave functions $\psi$ on $\Delta_{k-1}$. Since differences of continuous concave functions are uniformly dense in $C(\Delta_{k-1})$ and bounded Lipschitz concave functions form a precompact set by Arzelà–Ascoli, uniform convergence of Bayes risks is equivalent to weak convergence $\mu_{\mathcal{E}_{n,I}} \Rightarrow \mu_{\mathcal{E}_I}$ on $\Delta_{k-1}$.

$(2) \iff (3)$: On the set $\{z \in \Delta_{k-1} : z_{\theta_0} > 0\}$, the likelihood-ratio map $z \mapsto (z_\theta / z_{\theta_0})_{\theta \in I}$ is a homeomorphism onto $\{r \in [0, \infty)^I : r_{\theta_0} = 1\}$ with continuous inverse $r \mapsto r / \sum_{\theta \in I} r_\theta$, and the pushforward of $k z_{\theta_0}\,\mu_{\mathcal{E}_I}(dz)$ is the law of $(dP_\theta / dP_{\theta_0})_{\theta \in I}$ under $P_{\theta_0}$. Because the open sets $\{z_{\theta_0} > 0\}$ ($\theta_0 \in I$) cover $\Delta_{k-1}$ and the functions $z \mapsto k z_{\theta_0}$ sum to $k$, weak convergence of $\mu_{\mathcal{E}_{n,I}}$ to $\mu_{\mathcal{E}_I}$ is equivalent to weak convergence of the tilted laws $k z_{\theta_0}\,\mu_{\mathcal{E}_{n,I}}$ on $\{z_{\theta_0} > 0\}$ for every $\theta_0 \in I$, which is precisely (3).

## Depends on

- [Weak convergence of statistical experiments](weak-convergence-of-experiments.md)
- [Standard experiment and likelihood-ratio law](../../../minimax-lower-bounds/comparison-of-statistical-experiments/blackwell-sherman-stein-randomization/standard-experiment-and-likelihood-ratio-law.md)
- [Radon–Nikodym derivative as a ratio of densities](../../../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/rn-deriv-eq-div-rn-deriv-add.md)
- [Lebesgue decomposition theorem](../../../../../MeasureTheory/absolute-continuity-densities/lebesgue-decomposition-of-measures/have-lebesgue-decomposition-of-sigma-finite.md)

## Proof depends on

- [Le Cam's randomization criterion for epsilon-deficiency](../../../minimax-lower-bounds/comparison-of-statistical-experiments/le-cam-deficiency-and-torgersen-comparison/le-cam-randomization-criterion.md)
- [Standard experiment and likelihood-ratio law](../../../minimax-lower-bounds/comparison-of-statistical-experiments/blackwell-sherman-stein-randomization/standard-experiment-and-likelihood-ratio-law.md)

## Sources

- L. Le Cam, "Limits of experiments", *Proceedings of the Sixth Berkeley Symposium on Mathematical Statistics and Probability*, Vol. 1, University of California Press, 1972, 245–261, [Project Euclid](https://projecteuclid.org/ebooks/berkeley-symposium-on-mathematical-statistics-and-probability/Proceedings-of-the-Sixth-Berkeley-Symposium-on-Mathematical-Statistics-and-Probability/chapter/Limits-of-experiments/bsmsp/1200514104).
- A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Theorem 9.2 and Lemma 9.4, [DOI:10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256).
- H. Strasser, *Mathematical Theory of Statistics*, Walter de Gruyter, 1985, Theorem 60.3, [DOI:10.1515/9783110850826](https://doi.org/10.1515/9783110850826).
- E. Torgersen, *Comparison of Statistical Experiments*, Cambridge University Press, 1991, Theorem 6.5.2, [DOI:10.1017/CBO9780511666353](https://doi.org/10.1017/CBO9780511666353).
