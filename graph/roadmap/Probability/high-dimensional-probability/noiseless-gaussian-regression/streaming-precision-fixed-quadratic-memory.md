# Streaming precision lower bound for fixed quadratic memory

Use the finite kernel learner model in dimension $d$, with horizon $T$ and $2^M$ states for a nonnegative integer memory budget $M$. A probability law $\rho$ on the seeds selects completed rules for almost every seed. For fixed seed, signal and Gaussian row array, iterate the rule on the exact labels and take the angular-success mass at radius $\epsilon$. Write $S$ for its lower integral over sphere and rows, then over the seed; $S_t$ inserts the additional event of terminal time $t$ before taking those lower integrals. An active run at horizon $T$ contributes to $S_T$. Use $0<\epsilon\le 1/10$.

For each fixed $A_0>0$ there are $c>0$ and a dimension threshold $d_0$, both allowed to depend on $A_0$. For all $d\ge d_0$, all $M\le A_0d^2$ and horizons $T$, and every such seeded learner, $S\ge2/3$ implies $T\ge c d\log(1/\epsilon)$.

## Depends on

- [Finite kernel learner and terminal-tagged success](models/kernel-learner-terminal-law.md)

## Proof depends on

Use the fixed-quadratic branch of [Sample lower bounds for angular accuracy at two memory scales](angular-precision-memory-sample-theorem.md), the [Tape realization of a completed finite kernel rule](terminal-kernel-equivalent-tape.md) and existence of a successful completed seed. The constant can depend on the fixed memory coefficient.

## Sources

- OpenAI, [*Projection moments, positive cap domination, and Riesz estimates on the sphere*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Projection-moments-positive-cap-domination-and-Riesz-estimates-on-the-sphere-September-27-2026/paper.pdf), September 27, 2026, Corollary 2.5 and §3.4.
- Exact fixed-version formulation: [`FixedQuadraticMemory`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ProjectionMoments.lean#L270-L277); solution component [`fixed_quadratic_memory`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ProjectionMoments/Seeded.lean#L199), assembled in [`OAI.ProjectionMoments.main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ProjectionMoments/Main.lean#L14-L26).
- [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ProjectionMoments.json). [Public kernel-check record](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L12697-L12733) for the development at `fd4aeeb2`.
