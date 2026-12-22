# Weak convergence of statistical experiments

Weak convergence of statistical experiments on a parameter set $\Theta$ is the Le Cam notion of convergence on finite parameter subsets, and the weak $\Delta$-topology on the space $\mathbf{E}(\Theta)$ of experiment types is the initial topology induced by the finite-subset Le Cam pseudometrics.

Let $\Theta$ be a nonempty parameter set. For an experiment $\mathcal{E} = (\mathcal{X}, \mathcal{A}, \{P_\theta : \theta \in \Theta\})$ and any finite nonempty subset $I \subseteq \Theta$, write $\mathcal{E}_I = (\mathcal{X}, \mathcal{A}, \{P_\theta : \theta \in I\})$ for the restricted sub-experiment.

1. A sequence (or net) of experiments $(\mathcal{E}_n)$ indexed by $\Theta$ *converges weakly* (in Le Cam's sense) to an experiment $\mathcal{E}$ indexed by $\Theta$, written $\mathcal{E}_n \to \mathcal{E}$, if

$$
\lim_{n \to \infty} \Delta(\mathcal{E}_{n, I}, \mathcal{E}_I) = 0 \qquad \text{for every finite nonempty } I \subseteq \Theta.
$$

2. The *weak $\Delta$-topology* on the space $\mathbf{E}(\Theta)$ of experiment types is the coarsest topology making the finite-subexperiment pseudometrics $\mathcal{E} \mapsto \Delta(\mathcal{E}_I, \mathcal{F}_I)$ continuous for every finite nonempty $I \subseteq \Theta$ and every $\mathcal{F} \in \mathbf{E}(\Theta)$.

This is strictly weaker than global Le Cam convergence $\Delta(\mathcal{E}_n, \mathcal{E}) \to 0$ when $\Theta$ is infinite, and coincides with it when $\Theta$ is finite.

## Depends on

- [Statistical experiment and dominated experiment](../../../minimax-lower-bounds/comparison-of-statistical-experiments/statistical-experiments-and-decision-risk/statistical-experiment.md)
- [Le Cam pseudometric and experiment types](../../../minimax-lower-bounds/comparison-of-statistical-experiments/le-cam-deficiency-and-torgersen-comparison/le-cam-pseudometric.md)

## Proof depends on

None.

## Sources

- L. Le Cam, "Limits of experiments", *Proceedings of the Sixth Berkeley Symposium on Mathematical Statistics and Probability*, Vol. 1, University of California Press, 1972, 245–261, [Project Euclid](https://projecteuclid.org/ebooks/berkeley-symposium-on-mathematical-statistics-and-probability/Proceedings-of-the-Sixth-Berkeley-Symposium-on-Mathematical-Statistics-and-Probability/chapter/Limits-of-experiments/bsmsp/1200514104).
- E. Torgersen, *Comparison of Statistical Experiments*, Cambridge University Press, 1991, Section 6.5, [DOI:10.1017/CBO9780511666353](https://doi.org/10.1017/CBO9780511666353).
- A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Section 9.1, [DOI:10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256).
