# Gaussian projection estimates and streaming bounds

Haar projection moments, positive cap domination and fixed-offset Riesz estimates control different aspects of noiseless Gaussian observations. The accompanying manuscript applies them through three separate arguments: backwards mass-control propagation, forward positive cap domination, and backwards Riesz-potential propagation.

## Geometric estimates

- [Integrated density moment of Haar projections](integrated-haar-projection-moment.md)
- [Normalized moment at Gaussian polar frames](normalized-gaussian-polar-moment.md)
- [All-radii projection moment for weighted sphere measure](all-radii-spherical-projection-moment.md)
- [Positive cap domination after one Gaussian block](positive-cap-domination-after-one-block.md)
- [Gaussian projection density at every fixed offset](gaussian-density-at-fixed-offsets.md)
- [All-radii mass control after one Gaussian block](one-block-all-radii-mass-control.md)

## Finite-size bounds and subquadratic consequences

- [Finite-horizon streaming success from Haar moments](haar-streaming-success-bound.md)
- [Finite-horizon streaming success from Riesz potentials](riesz-streaming-success-bound.md)
- [Cap-based joint success at a fixed stopping time](cap-fixed-stopping-success-bound.md)
- [Cap-based success after summing stopping times](cap-total-stopping-success-bound.md)
- [Fixed-stopping success with subquadratic memory](cap-fixed-stopping-subquadratic-bound.md)
- [Total stopping success with subquadratic memory](cap-total-stopping-subquadratic-bound.md)

## Learner representation and lower bounds

- [Tape realization of a completed finite kernel rule](terminal-kernel-equivalent-tape.md)
- [Streaming precision lower bound for subquadratic memory](streaming-precision-subquadratic-memory.md)
- [Streaming precision lower bound for fixed quadratic memory](streaming-precision-fixed-quadratic-memory.md)

## Observation and stopping conventions

For the streaming clauses the learner has $2^M$ states, a probability law of an initial stop bit and state, at each time and state a probability law of the next stop bit and state from a row and its exact label, and a unit-sphere output law depending on the terminal time and state. A stop, including one at initialization, tags the state with its time. At the horizon, assign terminal time $T$ to every still-active run. A seed $\xi$ of probability law $\rho$ selects the rules $K_\xi$. For almost every seed, the rules are completed: for every time, active state, and destination action, the transition atom probability is almost-everywhere measurable under Gaussian row times Lebesgue label.

At fixed $(\xi,s,A)$ let $Q_\xi(s,A)$ be the law of the terminal time and state and the output, formed by iterating $K_\xi$ on the exact row/label array for $s$. Let $q_\xi(s,A)$ be its mass of outputs at angle at most $\epsilon$ to $s$, and let $q_{\xi,t}(s,A)$ be its mass of the intersection of that event with terminal time $t$. Thus $q_{\xi,T}$ includes runs still active at the horizon. With $\gamma_T$ the law of the $T$ Gaussian rows, set

$$
S=\int_\Xi\!\left[\int_{(s,A)} q_\xi(s,A)\,d(\sigma\otimes\gamma_T)(s,A)\right]d\rho(\xi),\qquad
S_t=\int_\Xi\!\left[\int_{(s,A)} q_{\xi,t}(s,A)\,d(\sigma\otimes\gamma_T)(s,A)\right]d\rho(\xi).
$$

All these integrals are nonnegative lower integrals. The order is part of the definition: integrate over sphere and rows at fixed seed, then over the seed. The per-seed completion assumption does not assert joint experiment measurability or replace these expressions by a single product lower integral. The listed cost and precision bounds use $0<\epsilon\le1/10$ and apply for the indicated memory budgets, horizons and seed laws. Constants on different pages need not agree.

## Sources

- [Accompanying manuscript](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Projection-moments-positive-cap-domination-and-Riesz-estimates-on-the-sphere-September-27-2026/paper.pdf), §§2–5.
- [Fixed-version comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ProjectionMoments.lean#L695-L708) and [separate solution module](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ProjectionMoments/Main.lean#L14-L26).
- [Scope of the noiseless Gaussian regression development](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/140.md).
- [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ProjectionMoments.json). [Public kernel-check record](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L12697-L12733) for the development at `fd4aeeb2`.
