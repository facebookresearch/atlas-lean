# Physical Kac attractions converge to the quadratic pressure transform

Use the stable potential class and thermodynamic functions $H_\Phi,Q_\Phi$ from [Stable four-particle-cluster potentials have canonical thermodynamics](stable-four-particle-cluster-potentials.md). For $\sigma\ge0$, define

$$ (T_\sigma Q_\Phi)(\beta,h)=\sup_{d\ge0}\left\{hd-H_\Phi(\beta,d)+\frac{\beta\sigma d^2}{2}\right\}. $$

Suppose $\Phi=\psi_t-t\sum_{j=1}^k\sigma_jw_{R_j}$ has finitely many attractive summands and $\sum_{j=1}^k\sigma_j+\sigma\le A+1$. Then, as the range $R\to\infty$,

$$ Q_{\Phi-t\sigma w_R}\longrightarrow T_\sigma Q_\Phi $$

uniformly on compact subsets of $(0,\infty)\times\mathbb R$. Moreover, on every compact parameter set the local occupation moments are bounded independently of the attractive ranges, and changing or truncating an attractive tail changes pressure by at most a constant times the omitted total mass.

## Depends on

- [Stable four-particle-cluster potentials have canonical thermodynamics](stable-four-particle-cluster-potentials.md)

## Sources

- Formal development at openai/math commit `3344da59`: [`physical_kac_tendsto`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ContinuumTransition/KacLimit.lean#L10-L35), with the uniform moment and perturbation estimates in the imported `PhysicalMoments` and `PhysicalPerturbation` modules.
- OpenAI, *A continuum temperature singularity for a radial pair potential* (24 September 2026), Section 3, Propositions 3.1–3.3, [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-continuum-temperature-singularity-for-a-radial-pair-potential-September-24-2026/paper.pdf).
