# Streaming precision lower bound for subquadratic memory

Use the finite kernel learner model in dimension $d$, with horizon $T$ and $2^M$ states for a nonnegative integer memory budget $M$. A probability law $\rho$ on the seeds selects completed rules for almost every seed. For fixed seed, signal and Gaussian row array, iterate the rule on the exact labels and take the angular-success mass at radius $\epsilon$. Write $S$ for its lower integral over sphere and rows, then over the seed; $S_t$ inserts the additional event of terminal time $t$ before taking those lower integrals. An active run at horizon $T$ contributes to $S_T$. Use $0<\epsilon\le 1/10$.

With $M(d)=o(d^2)$, an absolute $c>0$ works for all sufficiently large $d$ (with a threshold that can depend on the memory sequence): if $S\ge2/3$, or if both the following pointwise condition and the separate joint measurability condition hold, then $T\ge cd\log(1/\epsilon)$. Let $q_\xi(s,A)$ be the angular-success mass for seed $\xi$, unit signal $s$, and row array $A$. Write $\sigma$ for uniform sphere probability and $\gamma_T$ for the law of the $T$ Gaussian rows. The pointwise condition is that for every fixed unit $s$, the lower integral of $q_\xi(s,A)$ under $\rho\otimes\gamma_T$ is at least $2/3$. The joint measurability condition is almost-everywhere measurability of $(s,\xi,A)\mapsto q_\xi(s,A)$ under $\sigma\otimes(\rho\otimes\gamma_T)$.

## Depends on

- [Finite kernel learner and terminal-tagged success](models/kernel-learner-terminal-law.md)

## Proof depends on

Transfer the subquadratic branch of [Sample lower bounds for angular accuracy at two memory scales](angular-precision-memory-sample-theorem.md) via the [Tape realization of a completed finite kernel rule](terminal-kernel-equivalent-tape.md). For the pointwise branch, use the separate joint measurability condition before comparing success lower integrals.

## Sources

- OpenAI, [*Projection moments, positive cap domination, and Riesz estimates on the sphere*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Projection-moments-positive-cap-domination-and-Riesz-estimates-on-the-sphere-September-27-2026/paper.pdf), September 27, 2026, Theorem 2.4 and §3.4; the pointwise branch has separate hypotheses.
- Exact fixed-version formulation: [`SubquadraticMemoryWithPointwise`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ProjectionMoments.lean#L300-L309); solution component [`subquadratic_memory_with_pointwise`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ProjectionMoments/Asymptotics.lean#L126), assembled in [`OAI.ProjectionMoments.main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ProjectionMoments/Main.lean#L14-L26).
- [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ProjectionMoments.json). [Public kernel-check record](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L12697-L12733) for the development at `fd4aeeb2`.
