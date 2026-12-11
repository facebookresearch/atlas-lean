# Tape realization of a completed finite kernel rule

At dimension at least three, for each individual probability-measure learner with completed rules, there are a probability law on the tape space and a deterministic learner on that tape. The tape is an element of $(\{0,1\}\times\mathrm{State})\times([0,1]^T\times[0,1])$: initial action, observation-indexed uniform coordinates and a terminal uniform coordinate. The tape law is independent of the signal and row experiment through the product law; the existence clause does not prescribe the internal joint distribution of the tape. The deterministic learner has measurable initial choice, jointly measurable next action on tape and observation at each time and state, and measurable output at each time and state. It is admissible for this tape law: initial choice, transitions and outputs satisfy the corresponding almost-everywhere measurability conditions, and the final estimate is almost-everywhere measurable both for each fixed signal and jointly under the sphere prior. It preserves all angular-success probabilities at every radius and all joint success-and-terminal-time probabilities. The terminal-time event includes an unstopped run evaluated at $T$. This representation is not a claim of equality of full joint output measures or of one common tape law for all learners.

## Depends on

- [Finite kernel learner and terminal-tagged success](models/kernel-learner-terminal-law.md)
- [Seeded finite-state noiseless Gaussian learner](seeded-noiseless-gaussian-learner.md)

## Proof depends on

Use measurable sampling of the finite action distribution and a measurable realization of the terminal output laws. Preserve the initialized and horizon tags as events.

## Expansion

Keep the tape-law measurability and its independence from the experiment distinct. This is a success-event identity, not equality of complete output laws.

## Sources

- OpenAI, [*Projection moments, positive cap domination, and Riesz estimates on the sphere*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Projection-moments-positive-cap-domination-and-Riesz-estimates-on-the-sphere-September-27-2026/paper.pdf), September 27, 2026, §2.3, measurable continuations and shared randomness.
- Exact fixed-version formulation: [`KernelModelBridge`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ProjectionMoments.lean#L688-L693); solution component [`exists_equivalent_tape`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ProjectionMoments/Seeded.lean#L92), assembled in [`OAI.ProjectionMoments.main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ProjectionMoments/Main.lean#L14-L26).
- [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ProjectionMoments.json). [Public kernel-check record](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L12697-L12733) for the development at `fd4aeeb2`.
