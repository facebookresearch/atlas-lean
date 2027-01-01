# A stopped output is witnessed by a fixed-budget prefix

The following is claimed in the openai/math noiseless Gaussian regression formal development (revision 3344da59).

Fix a seeded learner with $2^M$ states and horizon $T$. For a signal $s$, seed $\omega$ and pre-generated rows $x_1,\ldots,x_T$, run the same state updates but ignore every stop bit. Write $F_0$ for the state returned at initialization and $F_t$ for the state after the first $t$ labeled rows in this forced run.

On every input, the original terminal tag is $(t,F_t)$ for some $0\le t\le T$. Thus angular success implies membership in the union, over these $T+1$ fixed budgets, of the events that the original time-$t$ output at $(\omega,F_t)$ is within angle $\varepsilon$ of $s$. This is an inclusion, not equality: a later forced prefix might succeed after the actual learner has stopped.

## Depends on

- [Seeded finite-state noiseless Gaussian learner](seeded-noiseless-gaussian-learner.md)
- [Terminal](terminal.md)
- [Estimate](estimate.md)

## Proof depends on

- [Run](run-2.md)

## Sources

- [Claimed proof of the forced execution and the terminal witness, `forcedRun` through `terminal_forced_witness`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianRegression/Execution.lean#L33-L77)
- [Claimed proof that the witness covers success by prefix events](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianRegression/Success.lean#L41-L69)
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
