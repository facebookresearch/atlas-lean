# Non-interactive locally private minimax risk

Let $\mathcal{P}$ be a set of probability measures on a measurable space $\mathcal{X}$, let $\theta : \mathcal{P} \to \Theta$ be a map into a measurable space, and let $\rho : \Theta \times \Theta \to [0, \infty)$ and $\Phi : [0, \infty) \to [0, \infty)$ be functions. Usually $\rho$ is a semimetric and $\Phi$ is nondecreasing with $\Phi(0) = 0$, but the definition needs neither. For $n \ge 0$ respondents and a real number $\varepsilon$, the *non-interactive locally private minimax risk* is

$$
\mathfrak{M}_n^{\mathrm{ni}}\bigl(\theta(\mathcal{P}), \Phi \circ \rho; \varepsilon\bigr) = \inf_{Q \in \mathcal{Q}_{\varepsilon, \mathrm{ni}}} \inf_{\hat{\theta}} \sup_{P \in \mathcal{P}} \int \Phi\bigl(\rho(\hat{\theta}(z), \theta(P))\bigr)\, dM_Q^n(P)(z).
$$

It is the [locally private minimax risk](locally-private-minimax-risk.md) with fewer channels: $Q$ ranges over the [sequentially interactive $\varepsilon$-LDP channels](sequential-ldp-channel.md) for $n$ respondents that are [non-interactive](non-interactive-channel.md), with any measurable output spaces $\mathcal{Z}_1, \dots, \mathcal{Z}_n$ in the same set-theoretic universe as $\mathcal{X}$. As there, $\hat{\theta}$ ranges over the measurable maps $\mathcal{Z}_1 \times \dots \times \mathcal{Z}_n \to \Theta$, and $M_Q^n(P)$ is the [law of the private transcript](private-transcript-law.md) when the raw data are $n$ independent draws from $P$.

The integral is a lower Lebesgue integral with values in $[0, \infty]$, so the risk is defined without measurability assumptions on $\rho$ and $\Phi$ and may be infinite. An infimum over no choice is $\infty$, and a supremum over an empty $\mathcal{P}$ is $0$.

## Sources

- J. C. Duchi, M. I. Jordan, and M. J. Wainwright, *Minimax optimal procedures for locally private estimation*, Journal of the American Statistical Association 113 (2018), 182–201, [DOI:10.1080/01621459.2017.1389735](https://doi.org/10.1080/01621459.2017.1389735), Section 2.1–2.3 (Definition 2, with the infimum restricted to non-interactive channels).
