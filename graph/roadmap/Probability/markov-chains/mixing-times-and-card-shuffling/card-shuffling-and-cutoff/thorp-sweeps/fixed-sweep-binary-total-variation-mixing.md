# Total-variation distance after a fixed number of binary sweeps

Let $G_d$ be the symmetric group on the binary $d$-cube slots, $\mu_d$ the law of one coordinate sweep in increasing coordinate order, and $U_d$ the uniform law on $G_d$. For $w\ge 1$, let $\mu_d^{*w}$ denote the law of the composition of $w$ independent sweeps, with earliest acting first. For a deterministic initial permutation $\tau$, the final law has mass $\mu_d^{*w}(g\tau^{-1})$ at $g\in G_d$.

The statement that there is one positive integer $w$ such that, for each $\varepsilon>0$, for all sufficiently large $d$ and every $\tau\in G_d$,

$$
\frac12\sum_{g\in G_d}\left|\mu_d^{*w}(g\tau^{-1})-U_d(g)\right|\le\varepsilon.
$$

The count $w$ is in sweeps, not individual pair-swap-and-rotate steps. The law here is a full permutation law, not its projection onto a marked list.

## Depends on

- [Coordinate-fiber sweeps on the binary cube](binary-sweep-step-law.md)
- [Convolution powers on a finite group](../../../../../RepresentationTheory/finite-group-representations/fourier-transform-on-finite-groups/conv-pow.md)
- [Total variation distance of functions on a finite set](../../mixing-times-of-markov-chains/tv-dist.md)

## Proof depends on

- [Operator-norm bound for a binary coordinate sweep](binary-sweep-operator-power-contraction.md)
- [Mean of the sign of a binary coordinate sweep](binary-sweep-expected-sign-zero.md)
- [Restricted reciprocal Specht degree sum](reciprocal-degrees-and-fourier/vanishing-nonextreme-reciprocal-specht-degrees.md), using the vanishing sum that excludes the one-row and one-column representations.
- [Fourier transform of a convolution power](../../../../../RepresentationTheory/finite-group-representations/fourier-transform-on-finite-groups/fourier-conv-pow.md)
- [Upper bound lemma (Diaconis–Shahshahani)](../../../../random-walks/recurrence-and-walks-on-graphs-and-groups/random-walks-on-finite-groups/upper-bound-lemma.md)

## Sources

- OpenAI, [*Conditional coordinate sweeps and analytic transfer*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Conditional-coordinate-sweeps-and-analytic-transfer-September-26-2026/main.pdf), September 26, 2026, Theorem 1.1 and the last part of §7. Theorem 1.1: "There is an absolute positive integer $w$ such that the law after $w$ independent sweeps converges to uniform in total variation as $d\to\infty$, uniformly over deterministic initial decks." The source is an unrefereed preprint.
- OpenAI Math, commit fd4aeeb2: [`UniformSweepMixingTarget`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/BinarySweep.lean#L84-L88) in the comparator challenge file, the third conjunct of [`OAI.binary_sweep_contraction_and_mixing`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/BinarySweep/Main.lean#L10-L15); [comparator configuration](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/BinarySweep.json).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revisions 3344da59 and fd4aeeb2), which we have not read; we have not checked the statement against a source.
