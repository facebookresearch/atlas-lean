# Joint experiment for a completed-kernel Gaussian learner

Fix natural $d,M,T$, an arbitrary measurable seed space $\Omega$ and a seed probability $\rho$. Independently draw a uniform unit signal $S$ and $T$ independent standard Gaussian rows $X=(X_1,\ldots,X_T)$. For each seed $\omega$, take a finite kernel learner with state set $\{0,\ldots,2^M-1\}$. Its initial law is a probability on the stop bit and state. Each time/state transition is a Markov kernel on a row and real label, with input measurable space completed under standard Gaussian row law times Lebesgue label measure. Each time/state output is a probability on the unit sphere. Observed labels are $\langle X_i,S\rangle$. A stopped tag is retained forever, including at time zero, and an active state at the horizon receives time $T$. The per-seed iterated output law binds the terminal time/state to its unit-output probability.

In addition, the experiment supplies a jointly measurable Markov kernel for the output $\widehat S$ on inputs $(\omega,S,X)$. For $\rho$-almost every seed it agrees for sphere–row-product-almost every $(S,X)$ with that seed's iterated output law. Under the independent seed–signal–rows product composed with this joint kernel, the uniform-prior success at $\varepsilon$ is the extended nonnegative mass of $\arccos\langle\widehat S,S\rangle\le\varepsilon$. Separate completed transitions do not alone supply the jointly measurable kernel.

## Depends on

- [Finite kernel learner and terminal-tagged success](../models/kernel-learner-terminal-law.md)
- [Noiseless Gaussian row and label density models](../gaussian-projection-density-model.md)

## Proof depends on

None.

## Sources

- [Pinned completed learner, terminal and output laws, and joint kernel](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PosteriorReplicas.lean#L339-L421)
