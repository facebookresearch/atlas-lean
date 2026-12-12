# Fixed-stopping success with subquadratic memory

Use the finite kernel learner model in dimension $d$, with horizon $T$ and $2^M$ states for a nonnegative integer memory budget $M$. A probability law $\rho$ on the seeds selects completed rules for almost every seed. For fixed seed, signal and Gaussian row array, iterate the rule on the exact labels and take the angular-success mass at radius $\epsilon$. Write $S$ for its lower integral over sphere and rows, then over the seed; $S_t$ inserts the additional event of terminal time $t$ before taking those lower integrals. An active run at horizon $T$ contributes to $S_T$. Use $0<\epsilon\le 1/10$.

Put $k=\lfloor d/16\rfloor$ and $\alpha=(d-1)/2$. For $M(d)=o(d^2)$ and sufficiently large $d$ (depending on the memory sequence), $S_t\le e^{Cd(1+\lceil t/k\rceil)}(\epsilon/2)^\alpha$ at each $t\le T$ for some universal $C>0$.

## Depends on

- [Finite kernel learner and terminal-tagged success](models/kernel-learner-terminal-law.md)

## Proof depends on

In the [Cap-based joint success at a fixed stopping time](cap-fixed-stopping-success-bound.md), absorb the factor $2^{M/k}$ per block using $k=\lfloor d/16\rfloor$ and $M(d)=o(d^2)$. The dimension threshold can depend on the memory sequence.

## Sources

- OpenAI, [*Projection moments, positive cap domination, and Riesz estimates on the sphere*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Projection-moments-positive-cap-domination-and-Riesz-estimates-on-the-sphere-September-27-2026/paper.pdf), September 27, 2026, §4.3, (31).
- Exact fixed-version formulation: [`CapFixedStoppingAsymptotic`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ProjectionMoments.lean#L665-L676); solution component [`cap_fixed_stop_asymptotic`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ProjectionMoments/Asymptotics.lean#L181), assembled in [`OAI.ProjectionMoments.main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ProjectionMoments/Main.lean#L14-L26).
- [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ProjectionMoments.json). [Public kernel-check record](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L12697-L12733) for the development at `fd4aeeb2`.
