# Finite-horizon streaming success from Riesz potentials

Use the finite kernel learner model in dimension $d$, with horizon $T$ and $2^M$ states for a nonnegative integer memory budget $M$. A probability law $\rho$ on the seeds selects completed rules for almost every seed. For fixed seed, signal and Gaussian row array, iterate the rule on the exact labels and take the angular-success mass at radius $\epsilon$. Write $S$ for its lower integral over sphere and rows, then over the seed; $S_t$ inserts the additional event of terminal time $t$ before taking those lower integrals. An active run at horizon $T$ contributes to $S_T$. Use $0<\epsilon\le 1/10$.

For $d\ge16$, $q=\lfloor d/8\rfloor$, $S\le C_0^d\epsilon^{d/2-1}[1+C_0^d(1+\log(1/\epsilon))((T+2)2^M)^{1/q}]^{\lceil T/q\rceil}$ for a universal $C_0\ge1$.

## Depends on

- [Finite kernel learner and terminal-tagged success](models/kernel-learner-terminal-law.md)

## Proof depends on

For each completed seed, use the [Tape realization of a completed finite kernel rule](terminal-kernel-equivalent-tape.md) before applying the deterministic rule bound.

Use the [Gaussian projection density at every fixed offset](gaussian-density-at-fixed-offsets.md) in the backwards Riesz-potential recurrence, retaining the distance shells and the global terminal clock.

## Sources

- OpenAI, [*Projection moments, positive cap domination, and Riesz estimates on the sphere*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Projection-moments-positive-cap-domination-and-Riesz-estimates-on-the-sphere-September-27-2026/paper.pdf), September 27, 2026, §§5.3–5.5, Proposition 5.4.
- Exact fixed-version formulation: [`RieszStreamingCost`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ProjectionMoments.lean#L633-L641); solution component [`riesz_success`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ProjectionMoments/Seeded.lean#L140), assembled in [`OAI.ProjectionMoments.main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ProjectionMoments/Main.lean#L14-L26).
- [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ProjectionMoments.json). [Public kernel-check record](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L12697-L12733) for the development at `fd4aeeb2`.
