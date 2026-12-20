# Le Cam's asymptotic representation theorem

If statistical experiments $\mathcal{E}_n$ converge weakly to a dominated experiment $\mathcal{E}$ on $\Theta$, and randomized decision rules $\rho_n$ into a Polish space $D$ have laws $\rho_n P_{n,\theta}$ converging weakly to $L_\theta$ for every $\theta \in \Theta$, then there exists a randomized decision rule $\rho$ in $\mathcal{E}$ satisfying $\rho P_\theta = L_\theta$ for all $\theta \in \Theta$.

Let $\Theta$ be a nonempty parameter set, let $\mathcal{E}_n = (\mathcal{X}_n, \mathcal{A}_n, \{P_{n,\theta} : \theta \in \Theta\})$ converge weakly to a *dominated* statistical experiment $\mathcal{E} = (\mathcal{X}, \mathcal{A}, \{P_\theta : \theta \in \Theta\})$, and let $D$ be a Polish space with its Borel $\sigma$-algebra $\mathcal{B}(D)$. Suppose $(\rho_n)_{n \ge 1}$ is a sequence of randomized decision rules (Markov kernels $\rho_n : \mathcal{X}_n \times \mathcal{B}(D) \to [0, 1]$) such that for every $\theta \in \Theta$, the induced laws $\rho_n P_{n,\theta}$ converge weakly on $D$ to a Borel probability measure $L_\theta$:

$$
\int_D f(a)\,(\rho_n P_{n,\theta})(da) \longrightarrow \int_D f(a)\,L_\theta(da) \qquad \text{for every } f \in C_b(D).
$$

Then there exists a Markov kernel $\rho : \mathcal{X} \times \mathcal{B}(D) \to [0, 1]$ (a randomized decision rule in the limit experiment $\mathcal{E}$) such that

$$
\rho P_\theta = L_\theta \qquad \text{for every } \theta \in \Theta.
$$

Without domination of $\mathcal{E}$, an abstract transition $T : L(\mathcal{E}) \to \mathrm{ca}(D, \mathcal{B}(D))$ still exists with $T P_\theta = L_\theta$.

## Proof sketch

Because $\mathcal{E}$ is dominated, the Halmos–Savage countable domination lemma yields an equivalent probability measure $\bar{P} = \sum_{j \in J} c_j P_{\theta_j}$ on $(\mathcal{X}, \mathcal{A})$. For each finite nonempty subset $I \subseteq \Theta$, weak convergence $\Delta(\mathcal{E}_{n,I}, \mathcal{E}_I) \to 0$ furnishes transitions $T_{n,I} : L(\mathcal{E}_I) \to L(\mathcal{E}_{n,I})$ with $\sup_{\theta \in I} \|T_{n,I} P_\theta - P_{n,\theta}\|_1 \to 0$. Composing with $\rho_n$ produces bilinear forms $B_{n,I}(\mu, f) = \int_D f\,d(\rho_n T_{n,I} \mu)$ on $L(\mathcal{E}) \times C_b(D)$ bounded in norm by $\|\mu\|_1 \|f\|_\infty$.

By Banach–Alaoglu–Bourbaki compactness of the unit ball of bilinear forms on $L(\mathcal{E}) \times C_0(\bar{D})$ (where $\bar{D}$ is a compact metrizable compactification of the Polish space $D$), the net of composed transitions admits a cluster point $B : L(\mathcal{E}) \times C(\bar{D}) \to \mathbb{R}$ satisfying $B(P_\theta, f) = \int_D f\,dL_\theta$ for every $\theta \in \Theta$ and $f \in C(\bar{D})$. Because each $L_\theta$ is a probability measure supported on the $G_\delta$ subset $D \subseteq \bar{D}$ and $P_\theta \ll \bar{P}$, the represented measure $B(\bar{P}, \cdot)$ is supported on $D$, and the Radon–Nikodym / disintegration theorem on the Polish space $D$ represents $B$ on $L(\mathcal{E})$ by a Markov kernel $\rho : \mathcal{X} \times \mathcal{B}(D) \to [0, 1]$ satisfying $\rho P_\theta = L_\theta$ for every $\theta \in \Theta$.

## Depends on

- [Weak convergence of statistical experiments](weak-convergence-of-experiments.md)
- [Statistical experiment and dominated experiment](../../../minimax-lower-bounds/comparison-of-statistical-experiments/statistical-experiments-and-decision-risk/statistical-experiment.md)
- [Randomized decision rule, Bayes risk, and minimax risk](../../../minimax-lower-bounds/comparison-of-statistical-experiments/statistical-experiments-and-decision-risk/randomized-decision-rule-and-risk.md)

## Proof depends on

- [Weak convergence of statistical experiments](weak-convergence-of-experiments.md)
- [Le Cam's randomization criterion for epsilon-deficiency](../../../minimax-lower-bounds/comparison-of-statistical-experiments/le-cam-deficiency-and-torgersen-comparison/le-cam-randomization-criterion.md)
- [Halmos–Savage countable domination lemma](../../../minimax-lower-bounds/comparison-of-statistical-experiments/statistical-experiments-and-decision-risk/dominated-experiment-countable-domination.md)
- [Prokhorov's theorem: tight sets of probability measures are relatively compact](../../../../convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)
- [Banach–Alaoglu–Bourbaki theorem](../../../../../Analysis/banach-spaces/duality-and-weak-topologies/banach-alaoglu-theorem/banach-alaoglu-bourbaki.md)

## Sources

- L. Le Cam, "Limits of experiments", *Proceedings of the Sixth Berkeley Symposium on Mathematical Statistics and Probability*, Vol. 1, University of California Press, 1972, 245–261, [Project Euclid](https://projecteuclid.org/ebooks/berkeley-symposium-on-mathematical-statistics-and-probability/Proceedings-of-the-Sixth-Berkeley-Symposium-on-Mathematical-Statistics-and-Probability/chapter/Limits-of-experiments/bsmsp/1200514104).
- A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Theorem 9.3, [DOI:10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256).
- H. Strasser, *Mathematical Theory of Statistics*, Walter de Gruyter, 1985, Theorem 62.3, [DOI:10.1515/9783110850826](https://doi.org/10.1515/9783110850826).
