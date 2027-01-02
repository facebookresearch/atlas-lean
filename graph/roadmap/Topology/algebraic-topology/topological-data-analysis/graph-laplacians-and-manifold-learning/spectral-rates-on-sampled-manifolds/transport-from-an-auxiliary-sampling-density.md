# Transport from an auxiliary sampling density

In the epsilon graph setting with comparison parameters $\varepsilon,s,\theta$, with probability at least $1-n\exp(-cn\theta^2s^m)$ there exist a probability density $\widetilde p$ with respect to $V$ and a measurable map $\widetilde T$ from $M$ to the sample such that

$$
\|\widetilde p-p\|_{L^\infty(\mu)}\le C_0(\theta+s),\qquad
\widetilde T_\#(\widetilde p\,dV)=\mu_n,\qquad
\sup_{x\in M}d(x,\widetilde T(x))\le s.
$$

Here $c,C_0>0$ are independent of the sample and comparison parameters.

## Depends on

- [Comparison parameters for the unnormalized epsilon graph](epsilon-graph-comparison-parameters.md)
- [Monge's optimal transport problem and Kantorovich relaxation](../../../../../MeasureTheory/optimal-transport/geometric-and-dynamic-optimal-transport/monge-optimal-transport-problem.md)

## Proof depends on

- [Maximal separated nets in the Gromov precompactness theorem](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-volume/volume-comparison/gromov-precompactness-ricci-lower-bound.md)
- [Bishop–Gromov relative volume comparison theorem](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-volume/volume-comparison/bishop-gromov-volume-comparison.md)
- [Multiplicative Chernoff bounds](../../../../../Probability/concentration-inequalities/chernoff-and-bernoulli-comparison-bounds/multiplicative-chernoff-bounds.md)
- [Sierpiński's theorem on atomless measures](../../../../../MeasureTheory/measures/atomless-measures/is-atomless-exists-subset-measure-eq.md)

## Sources

- J. Calder and N. García Trillos, [*Improved spectral convergence rates for graph Laplacians on $\varepsilon$-graphs and $k$-NN graphs*](https://doi.org/10.1016/j.acha.2022.02.004), Appl. Comput. Harmon. Anal. 60 (2022), 123–175, [arXiv:1910.13476v2](https://arxiv.org/pdf/1910.13476v2#page=13), Proposition 2.11, pp. 13–14, and Appendix A, pp. 39–40.
