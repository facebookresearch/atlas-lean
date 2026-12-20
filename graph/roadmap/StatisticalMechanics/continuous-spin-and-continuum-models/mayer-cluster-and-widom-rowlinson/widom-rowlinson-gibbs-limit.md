# Gibbs limit with a Poisson exterior of one species

Fix $R,z>0$, put $\Lambda_n=[-n,n)^2$ for integers $n\ge 1$ and use the
Widom–Rowlinson laws $G_{\Lambda_n}^A$ with Poisson particles of species $A$
alone outside. These laws converge weakly on pairs of locally finite point
configurations to a translation-invariant Gibbs measure $\mu_z^A$.
Here point configurations are viewed as counting measures with the vague
topology (testing against continuous functions of compact support).

For the unit square $D=[0,1)^2$ the mean species excess has the finite limit

$$
\lim_{n\to\infty}\mathbb E_{G_{\Lambda_n}^A}
  [\#(X_A\cap D)-\#(X_B\cap D)]
=\rho_A(\mu_z^A)-\rho_B(\mu_z^A).
$$

## Depends on

- [Widom–Rowlinson Gibbs measures](widom-rowlinson-gibbs-measures.md): specification and species densities.
- [Poisson exterior](widom-rowlinson-wired-law.md): the laws $G_{\Lambda_n}^A$.
- [Vague convergence](../../../MeasureTheory/measures/regular-measures/vague-limits-of-euclidean-radon-measures/vague-convergence-on-compactly-supported-tests.md): the topology on each counting-measure coordinate.

## Proof depends on

- [Prokhorov's theorem](../../../Probability/convergence-of-measures/prokhorov-theorem-on-a-polish-space.md): compactness for tight families of laws.

- [Holley–Preston comparison](holley-preston-point-processes.md): stochastic comparison and the Poisson bound on local counts.
- [Poisson counts](../../../Probability/point-processes/poisson-point-processes/map-apply-eq-poisson-measure.md): integrability of the dominating counts in the unit square.

## Sources

- H.-O. Georgii, [*Phase transition and percolation in Gibbsian particle models*](https://arxiv.org/pdf/math/9910005v1), survey (1999), p. 14, (17) and the following compactness argument; pp. 15–17, (18), passage of the mean difference in (20) to a Gibbs limit, and the monotone limit discussion after (21).
