# One-sided Le Cam deficiency

The one-sided Le Cam deficiency $\delta(\mathcal{E}, \mathcal{F})$ measures how closely an experiment $\mathcal{F}$ can be approximated uniformly over $\Theta$ by applying a transition or Markov kernel to $\mathcal{E}$ in total-variation ($L^1$) norm.

Let $\mathcal{E} = (\mathcal{X}, \mathcal{A}, \{P_\theta : \theta \in \Theta\})$ and $\mathcal{F} = (\mathcal{Y}, \mathcal{B}, \{Q_\theta : \theta \in \Theta\})$ be statistical experiments with a common nonempty parameter set $\Theta$. Writing $\|\mu - \nu\|_1 = |\mu - \nu|(\mathcal{Y}) = 2\,d_{\mathrm{TV}}(\mu, \nu) \in [0, 2]$ for the total-variation ($L^1$) norm between probability measures $\mu, \nu$ on $(\mathcal{Y}, \mathcal{B})$ (where $d_{\mathrm{TV}}(\mu, \nu) = \sup_{B \in \mathcal{B}} |\mu(B) - \nu(B)| \in [0, 1]$), the *one-sided Le Cam deficiency* of $\mathcal{E}$ with respect to $\mathcal{F}$ is

$$
\delta(\mathcal{E}, \mathcal{F}) = \inf_{T} \sup_{\theta \in \Theta} \|T P_\theta - Q_\theta\|_1 \in [0, 2],
$$

where the infimum ranges over all abstract Le Cam transitions $T : L(\mathcal{E}) \to L(\mathcal{F})$. When $\mathcal{E}$ is dominated and $(\mathcal{Y}, \mathcal{B})$ is a standard Borel space, realization of transitions by Markov kernels identifies this infimum with the infimum over all Markov kernels $K : \mathcal{X} \times \mathcal{B} \to [0, 1]$:

$$
\delta(\mathcal{E}, \mathcal{F}) = \inf_{K} \sup_{\theta \in \Theta} \|K P_\theta - Q_\theta\|_1.
$$

*Normalization convention.* The $L^1$-norm convention $\delta(\mathcal{E}, \mathcal{F}) \in [0, 2]$ follows Le Cam (1964) and Torgersen (1991). The half-normalized total-variation convention $\delta_{\mathrm{TV}}(\mathcal{E}, \mathcal{F}) = \frac{1}{2}\delta(\mathcal{E}, \mathcal{F}) = \inf_T \sup_{\theta \in \Theta} d_{\mathrm{TV}}(T P_\theta, Q_\theta) \in [0, 1]$ differs by a constant factor of $2$. For dominated $\mathcal{E}$, vanishing deficiency characterizes Blackwell informativeness: $\delta(\mathcal{E}, \mathcal{F}) = 0 \iff \mathcal{E} \succeq \mathcal{F}$ (for general undominated $\mathcal{E}$, $\delta(\mathcal{E}, \mathcal{F}) = 0$ characterizes dominance in terms of Le Cam's generalized decision procedures).

## Depends on

- [Statistical experiment and dominated experiment](../statistical-experiments-and-decision-risk/statistical-experiment.md)
- [Markov kernel randomization and abstract Le Cam transition](../statistical-experiments-and-decision-risk/markov-kernel-randomization-and-transition.md)
- [Realization of abstract transitions by Markov kernels](../statistical-experiments-and-decision-risk/transition-realization-by-markov-kernel.md)
- [Blackwell informativeness preorder](../blackwell-sherman-stein-randomization/blackwell-informativeness-preorder.md)
- [Total variation distance between finite measures](../../../../convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)
- [Total variation norm is twice the supremum over events](../../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/tv-dist-eq-two-mul-total-variation-dist.md)

## Proof depends on

None.

## Sources

- L. Le Cam, "Sufficiency and approximate sufficiency", *Annals of Mathematical Statistics* 35(4) (1964), 1419–1455, Definition 2, [DOI:10.1214/aoms/1177700372](https://doi.org/10.1214/aoms/1177700372).
- E. Torgersen, *Comparison of Statistical Experiments*, Cambridge University Press, 1991, Section 6.2, [DOI:10.1017/CBO9780511666353](https://doi.org/10.1017/CBO9780511666353).
- L. Le Cam and G. L. Yang, *Asymptotics in Statistics: Some Basic Concepts*, 2nd ed., Springer, 2000, Chapter 1, Section 1.2, [DOI:10.1007/978-1-4612-1166-2](https://doi.org/10.1007/978-1-4612-1166-2).
