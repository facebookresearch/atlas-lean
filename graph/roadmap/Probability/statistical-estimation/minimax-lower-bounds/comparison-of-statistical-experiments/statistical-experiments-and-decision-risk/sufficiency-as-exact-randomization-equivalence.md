# Sufficiency as exact randomization equivalence

For a dominated statistical experiment $\mathcal{E} = (\mathcal{X}, \mathcal{A}, \{P_\theta\}_{\theta \in \Theta})$ on a standard Borel space, a measurable statistic $S : \mathcal{X} \to \mathcal{S}$ is sufficient if and only if a $\theta$-free Markov kernel $K$ satisfies $K(P_\theta \circ S^{-1}) = P_\theta$ for every $\theta \in \Theta$.

Let $\mathcal{E} = (\mathcal{X}, \mathcal{A}, \{P_\theta : \theta \in \Theta\})$ be a dominated experiment with $(\mathcal{X}, \mathcal{A})$ a standard Borel space, let $(\mathcal{S}, \mathcal{B})$ be a measurable space, and let $S : (\mathcal{X}, \mathcal{A}) \to (\mathcal{S}, \mathcal{B})$ be measurable. Denote the induced experiment by $\mathcal{E}^S = (\mathcal{S}, \mathcal{B}, \{P_\theta^S : \theta \in \Theta\})$, where $P_\theta^S = P_\theta \circ S^{-1}$. Then the following statements are equivalent:

1. The sub-$\sigma$-algebra $\sigma(S)$ is sufficient for $\{P_\theta : \theta \in \Theta\}$.
2. There exists a Markov kernel $K : \mathcal{S} \times \mathcal{A} \to [0, 1]$ (independent of $\theta$) such that

$$
K P_\theta^S = P_\theta \qquad \text{for every } \theta \in \Theta.
$$

Since the deterministic Markov kernel $x \mapsto \delta_{S(x)}$ always satisfies $\delta_{S(\cdot)} P_\theta = P_\theta^S$, condition (2) expresses sufficiency of $S$ as exact two-way Markov randomization between $\mathcal{E}$ and $\mathcal{E}^S$.

## Proof sketch

For $(1) \implies (2)$, apply the Halmos–Savage countable domination lemma to obtain an equivalent probability measure $\bar{P} = \sum_{j \in J} c_j P_{\theta_j}$. Because $(\mathcal{X}, \mathcal{A})$ is standard Borel, a regular conditional distribution $K(s, A) = \bar{P}(A \mid S = s)$ exists as a Markov kernel from $(\mathcal{S}, \mathcal{B})$ to $(\mathcal{X}, \mathcal{A})$. By Halmos–Savage factorization, each density $g_\theta = dP_\theta / d\bar{P}$ is $\sigma(S)$-measurable ($\bar{P}$-a.e.), say $g_\theta = \tilde{g}_\theta \circ S$, whence for every $A \in \mathcal{A}$, $\int_{\mathcal{S}} K(s, A)\,dP_\theta^S(s) = \int_{\mathcal{X}} \bar{P}(A \mid S)\,\tilde{g}_\theta(S)\,d\bar{P} = \int_A g_\theta\,d\bar{P} = P_\theta(A)$.

For $(2) \implies (1)$, let $\bar{P} = \sum_{j \in J} c_j P_{\theta_j}$ be an equivalent probability measure; linearity gives $K \bar{P}^S = \bar{P}$. Let $g_\theta = dP_\theta / d\bar{P}$ and $h_\theta = dP_\theta^S / d\bar{P}^S$, so $h_\theta \circ S = \mathbb{E}_{\bar{P}}[g_\theta \mid \sigma(S)]$ $\bar{P}$-a.e. By conditional Jensen's inequality for the strictly convex function $\varphi(u) = -\sqrt{u}$ on $[0, \infty)$, $\int (-\sqrt{g_\theta})\,d\bar{P} \ge \int (-\sqrt{h_\theta})\,d\bar{P}^S$, with equality if and only if $g_\theta = h_\theta \circ S$ $\bar{P}$-a.e. Conversely, applying Jensen's inequality along $K$ (data processing for the Hellinger affinity) to $P_\theta = K P_\theta^S$ and $\bar{P} = K \bar{P}^S$ yields the reverse inequality $\int (-\sqrt{g_\theta})\,d\bar{P} \le \int (-\sqrt{h_\theta})\,d\bar{P}^S$. Hence $g_\theta = h_\theta \circ S$ $\bar{P}$-a.e. for every $\theta \in \Theta$, and the sufficiency half of Halmos–Savage factorization concludes that $\sigma(S)$ is sufficient.

## Depends on

- [Statistical experiment and dominated experiment](statistical-experiment.md)
- [Markov kernel randomization and abstract Le Cam transition](markov-kernel-randomization-and-transition.md)
- [Sufficient sub-σ-algebra](../../../sufficient-statistics-and-the-factorization-theo/is-sufficient.md)

## Proof depends on

- [Halmos–Savage countable domination lemma](dominated-experiment-countable-domination.md)
- [Halmos–Savage factorization, necessity](../../../sufficient-statistics-and-the-factorization-theo/exists-factorization-of-is-sufficient-co.md)
- [Factorization implies sufficiency](../../../sufficient-statistics-and-the-factorization-theo/is-sufficient-of-with-density.md)
- [Existence of regular conditional distributions (kernel form)](../../../../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/exists-regular-conditional-distribution.md)

## Sources

- E. Torgersen, *Comparison of Statistical Experiments*, Cambridge University Press, 1991, Theorem 1.5.2 and Corollary 6.2.15, [DOI:10.1017/CBO9780511666353](https://doi.org/10.1017/CBO9780511666353).
- H. Strasser, *Mathematical Theory of Statistics*, Walter de Gruyter, 1985, Theorem 22.5, [DOI:10.1515/9783110850826](https://doi.org/10.1515/9783110850826).
- P. R. Halmos and L. J. Savage, "Application of the Radon–Nikodym theorem to the theory of sufficient statistics", *Annals of Mathematical Statistics* 20(2) (1949), 225–241, [DOI:10.1214/aoms/1177730032](https://doi.org/10.1214/aoms/1177730032).
