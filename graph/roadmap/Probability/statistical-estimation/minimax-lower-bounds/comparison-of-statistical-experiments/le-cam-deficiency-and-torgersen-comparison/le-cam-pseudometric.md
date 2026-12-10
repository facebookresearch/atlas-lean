# Le Cam pseudometric and experiment types

The Le Cam distance $\Delta(\mathcal{E}, \mathcal{F}) = \max(\delta(\mathcal{E}, \mathcal{F}), \delta(\mathcal{F}, \mathcal{E}))$ symmetrizes one-sided deficiency into a pseudometric on statistical experiments with a common parameter set $\Theta$, whose zero-distance equivalence classes are called experiment types.

Let $\Theta$ be a nonempty parameter set, and let $\mathcal{E}$ and $\mathcal{F}$ be statistical experiments indexed by $\Theta$. The *Le Cam distance* (or *deficiency distance*) between $\mathcal{E}$ and $\mathcal{F}$ is

$$
\Delta(\mathcal{E}, \mathcal{F}) = \max\bigl(\delta(\mathcal{E}, \mathcal{F}),\,\delta(\mathcal{F}, \mathcal{E})\bigr) \in [0, 2],
$$

under the $L^1$-norm convention for $\delta$ (equivalently $\Delta_{\mathrm{TV}}(\mathcal{E}, \mathcal{F}) = \frac{1}{2}\Delta(\mathcal{E}, \mathcal{F}) \in [0, 1]$ under the supremum-over-events total-variation convention). Two experiments $\mathcal{E}$ and $\mathcal{F}$ have the same *experiment type* if $\Delta(\mathcal{E}, \mathcal{F}) = 0$; when both $\mathcal{E}$ and $\mathcal{F}$ are dominated, this coincides with Blackwell equivalence $\mathcal{E} \sim \mathcal{F}$ (for general undominated experiments, it coincides with equivalence under generalized decision procedures). The set of experiment types on $\Theta$ is denoted $\mathbf{E}(\Theta)$.

## Depends on

- [One-sided Le Cam deficiency](le-cam-deficiency.md)
- [Blackwell informativeness preorder](../blackwell-sherman-stein-randomization/blackwell-informativeness-preorder.md)

## Proof depends on

None.

## Sources

- L. Le Cam, "Sufficiency and approximate sufficiency", *Annals of Mathematical Statistics* 35(4) (1964), 1419–1455, Section 3, [DOI:10.1214/aoms/1177700372](https://doi.org/10.1214/aoms/1177700372).
- L. Le Cam, *Asymptotic Methods in Statistical Decision Theory*, Springer, 1986, Chapter 2, Section 2, [DOI:10.1007/978-1-4612-4946-7](https://doi.org/10.1007/978-1-4612-4946-7).
- E. Torgersen, *Comparison of Statistical Experiments*, Cambridge University Press, 1991, Section 6.2, [DOI:10.1017/CBO9780511666353](https://doi.org/10.1017/CBO9780511666353).
