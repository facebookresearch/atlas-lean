# Le Cam's convex-hull minimax lower bound

Le Cam's convex-hull method strengthens the two-point minimax bound by testing between mixtures: if two separated families have mixtures that are close in total variation, no estimator can distinguish them well.

**Theorem (Le Cam).** Let $\mathcal{P}$ be a family of probability measures on $(\mathcal{X}, \mathcal{A})$, $\theta : \mathcal{P} \to (\mathcal{T}, d)$ a parameter with values in a pseudometric space, and $\mathcal{F}_1, \mathcal{F}_2 \subseteq \mathcal{P}$ two subfamilies with $d(\theta(P), \theta(Q)) \ge 2\delta > 0$ for all $P \in \mathcal{F}_1$, $Q \in \mathcal{F}_2$. Let $\operatorname{co}(\mathcal{F}_j)$ denote the set of finite mixtures of members of $\mathcal{F}_j$ (or, more generally, mixtures $\int P\, \pi(dP)$ for probability measures $\pi$ on $\mathcal{F}_j$). Then for every estimator $\hat\theta$,

$$
\max_{j \in \{1,2\}} \sup_{P \in \mathcal{F}_j} \mathbb{E}_P\, d\bigl(\hat\theta, \theta(P)\bigr) \ \ge\ \frac{\delta}{2} \sup_{\bar P_1 \in \operatorname{co}(\mathcal{F}_1),\, \bar P_2 \in \operatorname{co}(\mathcal{F}_2)} \bigl( 1 - \| \bar P_1 - \bar P_2 \|_{\mathrm{TV}} \bigr),
$$

where $\|\cdot\|_{\mathrm{TV}}$ is the total variation distance.

## Expansion

The proof reduces estimation to testing: the test that decides $\mathcal{F}_1$ when $\hat\theta$ is closer to $\theta(\mathcal{F}_1)$ has error probabilities bounded by $\sup_P \mathbb{E}_P d(\hat\theta,\theta(P))/\delta$ by Markov's inequality and the triangle inequality. Errors of a fixed test are linear in the underlying measure, so their suprema over $\mathcal{F}_j$ dominate the errors under any mixture $\bar P_j$. Finally the sum of the two error probabilities of any test between $\bar P_1$ and $\bar P_2$ is at least $1 - \|\bar P_1 - \bar P_2\|_{\mathrm{TV}}$, which is the two-point bound. Formalization needs mixtures of measures (measurable families or finite mixtures).

## Depends on

- [Le Cam's two-point bound](../../statistical-estimation/minimax-lower-bounds/lecam-two-point.md)
- [Assouad's lemma](../../statistical-estimation/minimax-lower-bounds/mul-one-sub-le-minimax.md)

## Proof depends on

- [Le Cam's two-point bound](../../statistical-estimation/minimax-lower-bounds/lecam-two-point.md)
- [Assouad's lemma](../../statistical-estimation/minimax-lower-bounds/mul-one-sub-le-minimax.md)

## Sources

- L. Le Cam, "Convergence of estimates under dimensionality restrictions", *The Annals of Statistics*, 1973, Lemma 1, <https://doi.org/10.1214/aos/1193342380>.
- B. Yu, "Assouad, Fano, and Le Cam", *Festschrift for Lucien Le Cam (Springer)*, 1997, Lemma 1, <https://doi.org/10.1007/978-1-4612-1880-7_29>.
