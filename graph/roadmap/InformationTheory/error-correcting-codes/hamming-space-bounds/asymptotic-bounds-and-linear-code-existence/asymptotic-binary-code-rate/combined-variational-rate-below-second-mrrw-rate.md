# Combined variational rate strictly below the second MRRW rate

For every real $\delta$ with $0 < \delta < 1/2$,

$$V(\delta) < R_2(\delta),$$

where $V(\delta) = \min\bigl(V_H(\delta), V_J(\delta)\bigr)$ is the smaller of the [Hamming and Johnson variational rates](hamming-and-johnson-variational-rates.md)
and $R_2(\delta)$ is the [second McEliece–Rodemich–Rumsey–Welch rate](second-mrrw-rate.md). This compares variational objectives, before
either is used to bound the actual code rate.

## Depends on

- [Hamming and Johnson variational rates](hamming-and-johnson-variational-rates.md)
- [Second McEliece–Rodemich–Rumsey–Welch rate](second-mrrw-rate.md)

## Proof depends on

- [Minimizers of the second MRRW objective](minimizers-of-the-second-mrrw-objective.md)
- [The Hamming variational rate is strictly below the first MRRW rate](hamming-rate-strictly-below-first-mrrw-rate.md)
- [The Johnson variational rate is strictly below the second MRRW objective at interior parameters](johnson-rate-below-second-mrrw-objective.md)

## Expansion

A good expansion takes a minimizer of the second MRRW objective and treats two cases: a minimizer at the right end point, where the Hamming step applies, and an interior minimizer, where the Johnson step applies.

## Sources

- The main result is derived here, from the pages listed under Proof depends on.
- OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, preprint, Chapter 2 (not read; unverified).
- The only source given for this statement is OpenAI's published material (OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*), which we have not read; we have not checked the statement against a source.
