# Markov kernel randomization and abstract Le Cam transition

A Markov kernel randomization between experiments $\mathcal{E}$ and $\mathcal{F}$ is a $\theta$-free Markov kernel post-processing observations, and an abstract Le Cam transition is a positive norm-preserving linear map $T : L(\mathcal{E}) \to L(\mathcal{F})$.

Let $\mathcal{E} = (\mathcal{X}, \mathcal{A}, \{P_\theta : \theta \in \Theta\})$ and $\mathcal{F} = (\mathcal{Y}, \mathcal{B}, \{Q_\theta : \theta \in \Theta\})$ be statistical experiments with the same nonempty parameter set $\Theta$.

1. A *Markov kernel randomization* (or stochastic kernel) from $(\mathcal{X}, \mathcal{A})$ to $(\mathcal{Y}, \mathcal{B})$ is a Markov kernel $K : \mathcal{X} \times \mathcal{B} \to [0, 1]$. Its action on any finite signed measure $\mu \in \mathrm{ca}(\mathcal{X}, \mathcal{A})$ is the finite signed measure $K\mu$ on $(\mathcal{Y}, \mathcal{B})$ defined by

$$
(K\mu)(B) = \int_{\mathcal{X}} K(x, B)\,\mu(dx) \qquad (B \in \mathcal{B}).
$$

The kernel $K$ *exact-randomizes* $\mathcal{E}$ into $\mathcal{F}$ if $K P_\theta = Q_\theta$ for every $\theta \in \Theta$.

2. An *abstract transition* (Le Cam transition) from $\mathcal{E}$ to $\mathcal{F}$ is a linear map $T : L(\mathcal{E}) \to L(\mathcal{F})$ that is positive ($\mu \ge 0 \implies T\mu \ge 0$) and preserves the total-variation norm on the positive cone $L(\mathcal{E})_+$:

$$
\|T\mu\|_1 = \|\mu\|_1 \qquad \text{for all } \mu \in L(\mathcal{E})_+,
$$

equivalently $(T\mu)(\mathcal{Y}) = \mu(\mathcal{X})$ for every nonnegative $\mu \in L(\mathcal{E})_+$. Every Markov kernel $K$ satisfying $K P_\theta \in L(\mathcal{F})$ for all $\theta \in \Theta$ induces an abstract transition $T_K(\mu) = K\mu$.

## Depends on

- [Statistical experiment and dominated experiment](statistical-experiment.md)

## Proof depends on

None.

## Sources

- L. Le Cam, "Sufficiency and approximate sufficiency", *Annals of Mathematical Statistics* 35(4) (1964), 1419–1455, Section 2, [DOI:10.1214/aoms/1177700372](https://doi.org/10.1214/aoms/1177700372).
- L. Le Cam, *Asymptotic Methods in Statistical Decision Theory*, Springer, 1986, Chapter 1, Section 3 and Chapter 2, [DOI:10.1007/978-1-4612-4946-7](https://doi.org/10.1007/978-1-4612-4946-7).
- E. Torgersen, *Comparison of Statistical Experiments*, Cambridge University Press, 1991, Sections 1.3 and 6.2, [DOI:10.1017/CBO9780511666353](https://doi.org/10.1017/CBO9780511666353).
