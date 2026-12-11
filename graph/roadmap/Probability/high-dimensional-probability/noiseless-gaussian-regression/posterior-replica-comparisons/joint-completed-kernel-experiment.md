# Joint experiment for a completed-kernel Gaussian learner

Fix natural $d,M,T$, a measurable seed space $\Omega$, and a seed probability $\rho$ on it. This is the probability-seed case of the pinned joint experiment, whose underlying structure allows an arbitrary seed measure. Let $\sigma_d$ be spherical measure on the unit sphere $S_d\subset\mathbb R^d$ scaled by the extended nonnegative reciprocal of its total mass. For $d>0$ this is a probability. At $d=0$, $S_d$ is empty and $\sigma_d$ is the zero measure. Let $\gamma_d$ be standard Gaussian probability on $\mathbb R^d$.

For each seed $\omega$, take a finite kernel learner with state set $\{0,\ldots,2^M-1\}$. Its initial law is a probability on the stop bit and state. Each time/state transition is a Markov kernel on a row and real label, with input measurable space completed under standard Gaussian row law times Lebesgue label measure. Each time/state output is a probability on $S_d$. Thus at $d=0$ there is no such learner for a seed, and in particular no experiment with a seed probability. For a signal $s$ and row array $x=(x_1,\ldots,x_T)$, the observed labels are $\langle x_i,s\rangle$. A stopped tag is retained forever, including at time zero, and an active state at the horizon receives time $T$. The per-seed iterated output law binds the terminal time/state to its unit-output probability.

The experiment also supplies a jointly measurable Markov output kernel on inputs $(\omega,s,x)$, with values on $S_d$. For $\rho$-almost every seed it agrees for $(\sigma_d\otimes\gamma_d^{\otimes T})$-almost every $(s,x)$ with that seed's iterated output law. Compose the product measure $\rho\otimes(\sigma_d\otimes\gamma_d^{\otimes T})$ with this kernel. The uniform-prior success at $\varepsilon$ is the extended nonnegative mass of $\arccos\langle\widehat s,s\rangle\le\varepsilon$ under the resulting law, where $\widehat s$ is the output. The precision bounds use a seed probability and positive dimension, so this product samples the seed, uniform unit signal and Gaussian rows independently. Separate completed transitions do not alone supply the jointly measurable kernel.

## Depends on

- [Finite kernel learner and terminal-tagged success](../models/kernel-learner-terminal-law.md)
- [Noiseless Gaussian row and label density models](../gaussian-projection-density-model.md)

## Proof depends on

None.

## Sources

- [Pinned unit sphere and Gaussian row law, lines 327–337](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PosteriorReplicas.lean#L327-L337)
- [Pinned completed learner, terminal and output laws, and joint kernel](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PosteriorReplicas.lean#L339-L421)
- [The seed-probability assumption in the precision theorem, lines 425–433](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PosteriorReplicas.lean#L425-L433)
