# Uniform weighted Schatten moment bound for Thorp sweeps

For each integer $d\ge1$ and Young diagram $\mu$ of size $2^d$, let $D_\mu$ be the dimension of its tabloid Hilbert Specht space and $Q_{d,\mu}$ the Fourier average of one sweep, consisting of $d$ independent physical Thorp steps. For real $p>0$, use $\|Q\|_{S_p}^p=\sum_i s_i(Q)^p$, with the singular values counted with multiplicity and no division by dimension.

There exist one positive weight function $W$ on all Young diagrams, one real $p_*\ge2$, and a function $p:\mathbb N\to\mathbb R$ such that $2\le p_d\le p_*$ for every $d\ge1$ and, for every such $d$ and $\mu$,

$$
D_\mu^{3/4}\le W(\mu)\le D_\mu,
\qquad
W(\mu)\|Q_{d,\mu}\|_{S_{p_d}}^{p_d}\le 1.
$$

The real exponent $p_d$ is chosen before the shape $\mu$; the weight function does not vary with $d$.

## Depends on

- [Physical Thorp pair steps and Specht Fourier averages](physical-thorp-step-and-specht-averages.md)
- [Tabloid Specht modules and all-copy subgroups on occupied boards](occupied-board-specht-model.md)

## Proof depends on

The uniform dimension-decay estimate for the sweep operator used in the named solution, together with the finite-dimensional comparison of a singular-value moment with dimension times the same power of the operator norm.

## Expansion

Separate the dimension-decay input from the moment comparison. In the named Lean proof the weight is the dimension and the common exponent is the constant $2/b$, with $b$ the uniform decay exponent. Keep the dimension factor in the moment comparison; the choice of exponent must absorb it as well as the weight.

## Sources

- [Named Lean solution `OAI.CubeShuffle.WeightedSweep.weighted_sweep_moments`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/CubeShuffle/WeightedMoments.lean#L19-L62) and [its comparator statement](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/WeightedSweepMoments.lean#L287-L297), at the certified release.
- [Comparator configuration](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/WeightedSweepMoments.json); [recorded comparator and kernel verdicts](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json) (`WeightedSweepMoments`); [corresponding check job](https://github.com/carlostoledo1891/cert-machine/actions/runs/38051470892/job/114211363258).
- OpenAI, [*Row–column symmetry and contraction of coordinate sweeps*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Row-column-symmetry-and-contraction-of-coordinate-sweeps-September-26-2026/paper.pdf), unrefereed preprint, for context on the row–column estimates.
