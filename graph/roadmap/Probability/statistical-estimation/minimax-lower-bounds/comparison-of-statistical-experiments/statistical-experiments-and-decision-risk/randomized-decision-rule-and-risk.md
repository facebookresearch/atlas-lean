# Randomized decision rule, Bayes risk, and minimax risk

For a statistical experiment $\mathcal{E} = (\mathcal{X}, \mathcal{A}, \{P_\theta : \theta \in \Theta\})$, a measurable decision space $(D, \mathcal{D})$, and a bounded measurable loss $W : \Theta \times D \to \mathbb{R}$, a randomized decision rule is a Markov kernel $\rho : \mathcal{X} \times \mathcal{D} \to [0, 1]$, with risk, Bayes risk, and minimax risk defined by expectation over $\rho$ and $P_\theta$.

Assume $D$ is nonempty and for each $\theta \in \Theta$ the map $a \mapsto W(\theta, a)$ is $\mathcal{D}$-measurable and bounded, with $\|W(\theta, \cdot)\|_\infty = \sup_{a \in D} |W(\theta, a)| < \infty$. A *randomized decision rule* (behavioral procedure) in $\mathcal{E}$ is a Markov kernel $\rho : \mathcal{X} \times \mathcal{D} \to [0, 1]$: for every $x \in \mathcal{X}$, $\rho(x, \cdot)$ is a probability measure on $(D, \mathcal{D})$, and for every $B \in \mathcal{D}$, the function $x \mapsto \rho(x, B)$ is $\mathcal{A}$-measurable.

The *risk function* of $\rho$ at $\theta \in \Theta$ is the finite real number

$$
R(\theta, \rho) = \int_{\mathcal{X}} \left(\int_D W(\theta, a)\,\rho(x, da)\right) P_\theta(dx).
$$

For any finitely supported prior distribution $\pi$ on $\Theta$ ($\pi(\theta) \ge 0$, $\sum_{\theta \in \Theta} \pi(\theta) = 1$, with $\{\theta : \pi(\theta) > 0\}$ finite), the *Bayes risk* of $\mathcal{E}$ for $(\pi, W)$ is

$$
r_\pi(\mathcal{E}, W) = \inf_{\rho} \sum_{\theta \in \Theta} \pi(\theta)\, R(\theta, \rho),
$$

and when $\sup_{\theta \in \Theta} \|W(\theta, \cdot)\|_\infty < \infty$, the *minimax risk* of $\mathcal{E}$ for $W$ is

$$
R_{\mathrm{mm}}(\mathcal{E}, W) = \inf_{\rho} \sup_{\theta \in \Theta} R(\theta, \rho),
$$

where both infima range over all Markov kernels $\rho$ from $(\mathcal{X}, \mathcal{A})$ to $(D, \mathcal{D})$. A deterministic measurable rule $\delta : \mathcal{X} \to D$ embeds as the Dirac kernel $\rho(x, B) = \mathbf{1}_B(\delta(x))$, recovering ordinary frequentist risk.

## Depends on

- [Statistical experiment and dominated experiment](statistical-experiment.md)
- [Frequentist risk](../../../bias-and-mean-squared-error-of-estimators/frequentist-risk.md)

## Proof depends on

None.

## Sources

- A. Wald, *Statistical Decision Functions*, Wiley, 1950, Chapter 1, Sections 1.1–1.3.
- L. Le Cam, *Asymptotic Methods in Statistical Decision Theory*, Springer, 1986, Chapter 1, Sections 2–4, [DOI:10.1007/978-1-4612-4946-7](https://doi.org/10.1007/978-1-4612-4946-7).
- E. Torgersen, *Comparison of Statistical Experiments*, Cambridge University Press, 1991, Sections 1.2 and 6.1, [DOI:10.1017/CBO9780511666353](https://doi.org/10.1017/CBO9780511666353).
