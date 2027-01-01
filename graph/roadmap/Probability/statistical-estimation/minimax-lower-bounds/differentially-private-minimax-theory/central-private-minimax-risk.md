# Central differentially private minimax risk

Let $\mathcal{P}$ be a set of probability measures on a measurable space $\mathcal{X}$, let $\theta : \mathcal{P} \to \Theta$ be a map into a measurable space, and let $\rho : \Theta \times \Theta \to [0, \infty)$ and $\Phi : [0, \infty) \to [0, \infty)$ be functions. Usually $\rho$ is a semimetric and $\Phi$ is nondecreasing with $\Phi(0) = 0$, but the definition needs neither. For a sample size $n \ge 0$, a real number $\varepsilon$ and $\delta \in [0, \infty]$, the *central $(\varepsilon, \delta)$-differentially private minimax risk* is

$$
\inf_{M} \sup_{P \in \mathcal{P}} \int_{\mathcal{X}^n} \int_{\Theta} \Phi\bigl(\rho(t, \theta(P))\bigr)\, dM(x)(t)\, dP^n(x),
$$

where $P^n$ is the $n$-fold product of $P$ and $M$ ranges over the randomized estimators that see the whole sample and are [$(\varepsilon, \delta)$-differentially private](../../../../ComputerScience/cryptography/differential-privacy/differentially-private.md) for samples that [differ in at most one record](../../../../ComputerScience/cryptography/differential-privacy/hamming-adj.md). That is, $M$ is a Markov kernel from $\mathcal{X}^n$ to $\Theta$ with

$$
M(x)(S) \le e^{\varepsilon} M(x')(S) + \delta
$$

for every measurable $S \subseteq \Theta$ and all $x, x' \in \mathcal{X}^n$ that differ in at most one coordinate.

The integrals are lower Lebesgue integrals with values in $[0, \infty]$, so the risk is defined without measurability assumptions on $\rho$ and $\Phi$ and may be infinite. An infimum over no choice is $\infty$, and a supremum over an empty $\mathcal{P}$ is $0$.

## Sources

- T. T. Cai, Y. Wang, and L. Zhang, *The cost of privacy: Optimal rates of convergence for parameter estimation with differential privacy*, Annals of Statistics 49 (2021), 2825–2850, [DOI:10.1214/21-AOS2058](https://doi.org/10.1214/21-AOS2058) ([arXiv:1902.04495v5](https://arxiv.org/abs/1902.04495v5)), Section 1 (Definition 1) and Section 2.1 (Eq. (2.1)).
