# Martinelli-Olivieri: strong spatial mixing implies log-Sobolev for Glauber dynamics

Strong spatial mixing of a lattice Gibbs measure implies a logarithmic Sobolev inequality for its Glauber dynamics with a constant uniform in the volume.

**Theorem (Martinelli–Olivieri).** Let $\mu^\tau_\Lambda$ be the finite-volume Gibbs measures, on finite boxes $\Lambda\subset\mathbb Z^d$ with boundary condition $\tau$, of a finite-range, translation-invariant lattice spin system with finite single-spin space, and assume they are attractive (monotone in the boundary condition). Suppose the specification satisfies strong spatial mixing on all cubes: there are $C,m>0$ such that for every cube $\Lambda$, every pair of boundary conditions $\tau,\tau'$ differing at a single site $y$, and every $\Delta\subseteq\Lambda$, the total-variation distance between the marginals of $\mu^\tau_\Lambda$ and $\mu^{\tau'}_\Lambda$ on $\Delta$ is at most $Ce^{-m\operatorname{dist}(y,\Delta)}$. Then there is $\alpha>0$ such that for every cube $\Lambda$ and boundary condition $\tau$, the heat-bath Glauber dynamics on $\Lambda$ satisfies the logarithmic Sobolev inequality

$$\operatorname{Ent}_{\mu^\tau_\Lambda}(f^2)\le\frac{1}{\alpha}\,\mathcal E^\tau_\Lambda(f,f)\qquad\text{for all }f,$$

where $\mathcal E^\tau_\Lambda$ is the Dirichlet form of the dynamics. Consequently the spectral gap is uniformly positive and the dynamics on $\Lambda$ mixes in time $O(\log|\Lambda|)$.

## Expansion

Recall the Dirichlet form, entropy and log-Sobolev constant of Glauber dynamics. Use strong spatial mixing to prove approximate independence of block marginals under conditioning, which allows a recursive block decomposition of the entropy. Show the log-Sobolev constant on a cube is bounded below by that on smaller cubes times a factor close to one, and iterate over geometric scales. Derive mixing from the log-Sobolev inequality by hypercontractivity.

## Depends on

- [Log-Sobolev constant of a finite Markov kernel](../../markov-chains/dirichlet-forms/log-sobolev-constant.md)
- [Gibbs specifications and the general DLR equation](../../../StatisticalMechanics/ensembles-and-thermodynamic-limit/dobrushin-and-pirogov-sinai/gibbs-specification-and-dlr-equation.md)

## Proof depends on

- [Log-Sobolev inequality with the log-Sobolev constant](../../markov-chains/dirichlet-forms/log-sobolev-constant-mul-entropy-functio.md)
- [Dobrushin's uniqueness theorem for Gibbs specifications](../../../StatisticalMechanics/ensembles-and-thermodynamic-limit/dobrushin-and-pirogov-sinai/dobrushin-uniqueness-theorem.md)
- [The log-Sobolev constant is at most half the spectral gap](../../markov-chains/dirichlet-forms/two-mul-log-sobolev-constant-le-spectral.md)

## Sources

- F. Martinelli and E. Olivieri, Approach to equilibrium of Glauber dynamics in the one phase region I. The attractive case, Communications in Mathematical Physics 161 (1994), 447-486, <https://doi.org/10.1007/BF02101929>.
