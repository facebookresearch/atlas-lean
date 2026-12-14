# Stable four-particle-cluster potentials have canonical thermodynamics

Let $M_L$ be the largest size of a unit-separated subset of $[-L/2,L/2]^3$, let $p=\lim_{L\to\infty}M_L/L^3>0$, and put $A=3/(2p)$. Fix $\delta=10^{-3}$ and a nonnegative radial $C^1$ kernel $w$ supported in the unit ball, positive on the ball of radius $1/2$, and normalized by $\int_{\mathbb R^3}w=1$. For $t>1$, let $\psi_t$ be the divergent radial core that vanishes exactly on the shell $[e^{-t},(1+\delta)e^{-t}]$ and outside the unit ball, and has height at least $t^2$ at every other positive radius below $1$. Write $w_R(x)=R^{-3}w(x/R)$.

For nonnegative masses $(\sigma_j)$ and ranges $R_j\ge1$ with $\sum_j\sigma_j\le A+1$, set

$$\Phi=\psi_t-t\sum_j\sigma_j w_{R_j}.$$

For all sufficiently large $t$, every such $\Phi$ is stable, with $U_N^\Phi\ge-(t^2/2)N$, and satisfies a uniform quadratic lower bound in the occupation numbers of cubes of side $1/4$. For every $\beta>0$ and $d\ge0$, the canonical limit

$$H_\Phi(\beta,d)=-\lim_{\substack{L\to\infty\\N/L^3\to d}}\frac{\log Z_{L,N}^\Phi(\beta)}{tL^3}$$

exists and is finite. Extended by $+\infty$ for $d<0$, it is closed and convex in $d$ and finite and concave in $\beta$. The grand-canonical pressure $Q_\Phi$ exists locally uniformly and is its partial Legendre transform:

$$Q_\Phi(\beta,h)=\sup_{d\ge0}\{hd-H_\Phi(\beta,d)\},\qquad H_\Phi(\beta,d)=\sup_{h\in\mathbb R}\{hd-Q_\Phi(\beta,h)\}.$$

## Depends on

- [Canonical radial Gibbs weight in a finite box](canonical-radial-weight.md)

## Sources

- Formal development at openai/math commit `3344da59`: [`physicalProfile_stable` and `admissible_physicalProfile`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ContinuumTransition/Stability.lean#L119-L139), and [`finiteCanonical_tendsto`, `hasCanonicalFreeEnergy_of_core`, and `concaveOn_canonicalDensity`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ContinuumTransition/CanonicalLimit.lean#L163-L229).
- OpenAI, *A continuum temperature singularity for a radial pair potential* (24 September 2026), Section 2, especially Lemma 2.1 and Propositions 2.2–2.4, [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-continuum-temperature-singularity-for-a-radial-pair-potential-September-24-2026/paper.pdf).
