# Physical Kac attractions converge to the quadratic pressure transform

Use the potentials and normalized pressures from [Stable four-particle-cluster potentials have canonical thermodynamics](stable-four-particle-cluster-potentials.md). For a finite convex pressure $Q$ on $\Omega=(0,\infty)\times\mathbb R$ and each $a>0$, define

$$ (T_aQ)(\beta,h)=\sup_{d\in\mathbb R}
\left\{Q(\beta,h+\beta ad)-\frac{\beta ad^2}{2}\right\}. $$

Let $a,M>0$ and suppose

$$1<t,\qquad 140608\,\kappa_0M\le t,\qquad 1024M<t,$$

where $\kappa_0$ is the kernel height. Let $(\sigma_j)$ be summable and nonnegative, let $R_j\ge1$, and suppose there is $\bar R\ge0$ such that $\sigma_j\ne0$ implies $R_j\le\bar R$. If

$$a+\sum_j\sigma_j\le M,$$

write $\Phi=\psi_t-t\sum_j\sigma_j\kappa_{R_j}$ and, for each integer $q\ge4$, put

$$S_q=(q/4)^2,
\qquad
\Phi_q=\Phi-ta\kappa_{S_q}.$$

Then

$$Q_{\Phi_q}\longrightarrow T_aQ_\Phi$$

locally uniformly on $\Omega$ as $q\to\infty$.

## Depends on

- [Stable four-particle-cluster potentials have canonical thermodynamics](stable-four-particle-cluster-potentials.md)

## Proof depends on

- [Stable four-particle-cluster potentials have canonical thermodynamics](stable-four-particle-cluster-potentials.md): stability and thermodynamic limits for the unperturbed pressure

## Sources

- Formal development at openai/math commit `3344da59`: [`ConstructionCap`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ContinuumTransition/ConstructionCap.lean#L11-L30) and [`physical_kac_locally_uniform`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ContinuumTransition/KacUniform.lean#L11-L35).
- OpenAI, *A continuum temperature singularity for a radial pair potential* (24 September 2026), Section 3, Propositions 3.1–3.3, [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-continuum-temperature-singularity-for-a-radial-pair-potential-September-24-2026/paper.pdf).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
