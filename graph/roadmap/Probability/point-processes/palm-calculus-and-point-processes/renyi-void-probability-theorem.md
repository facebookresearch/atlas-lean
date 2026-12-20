# Renyi's theorem: void probabilities determine simple point processes

The law of a simple point process is determined by its void probabilities, so a simple process whose voids look Poisson is Poisson.

**Theorem (Rényi).** Let $\mathbb X$ be a complete separable metric space and let $N,N'$ be simple point processes on $\mathbb X$ (random locally finite counting measures with no multiple points). If

$$\Pr(N(A)=0)=\Pr(N'(A)=0)\qquad\text{for all bounded Borel sets }A\subseteq\mathbb X$$

(or for all $A$ in a dissecting ring of bounded Borel sets), then $N$ and $N'$ have the same distribution. In particular, if $\Lambda$ is a diffuse locally finite measure and $\Pr(N(A)=0)=e^{-\Lambda(A)}$ for all bounded Borel $A$, then $N$ is a Poisson process with intensity $\Lambda$.

## Expansion

Introduce dissecting systems and show that for a simple point process the number of points in A equals the limit of the number of occupied cells of finer and finer partitions. Express the joint laws of occupancy indicators of finitely many cells through inclusion-exclusion over void probabilities. Conclude equality of finite-dimensional laws of counts by passing to the limit, and identify the Poisson case by computing void probabilities of a Poisson process.

## Depends on

- [Poisson point process with finite intensity](../poisson-point-processes/poisson-point-process.md)

## Proof depends on

- [Point counts of a Poisson point process are Poisson](../poisson-point-processes/map-apply-eq-poisson-measure.md)

## Sources

- D. J. Daley and D. Vere-Jones, An Introduction to the Theory of Point Processes, Volume II: General Theory and Structure, 2nd ed., Springer (2008), Chapter 9, Theorem 9.2.XII, <https://doi.org/10.1007/978-0-387-49835-5>.
- O. Kallenberg, Random Measures, Theory and Applications, Springer (2017), Chapter 3, <https://doi.org/10.1007/978-3-319-41598-7>.
