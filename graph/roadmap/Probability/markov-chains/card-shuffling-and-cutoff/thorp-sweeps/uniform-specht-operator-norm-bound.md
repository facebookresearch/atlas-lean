# Uniform Specht operator-norm bound for Thorp sweeps

One may choose the witnesses of the [uniform weighted Schatten moment bound](weighted-sweep-moments/weighted-schatten-bound-for-physical-thorp-sweeps.md) so that, for every integer $d\ge1$ and every Young diagram $\mu$ of size $2^d$,

$$
\|Q_{d,\mu}\|_{\mathrm{op}}\le D_\mu^{-3/(4p_*)}.
$$

Here $D_\mu$ is the dimension of the tabloid Hilbert Specht space and $Q_{d,\mu}$ is the Fourier average of one sweep of $d$ physical Thorp steps. The exponent uses the same real $p_*$ as the moment bound and applies even at $d=1$; it is not restricted to asymptotically large cubes or to nontrivial Specht types.

## Depends on

- [Weighted Schatten moment bound for the physical Thorp sweep](weighted-sweep-moments/weighted-schatten-bound-for-physical-thorp-sweeps.md)
- [Physical Thorp pair steps and Specht Fourier averages](physical-thorp-step-and-specht-averages.md)
- [Tabloid Specht modules and all-copy subgroups on occupied boards](occupied-board-specht-model.md)

## Proof depends on

- [Uniform dimension decay of the physical Thorp sweep](weighted-sweep-moments/physical-thorp-sweep-dimension-decay.md)
- [Schatten moment bound by the operator norm](weighted-sweep-moments/schatten-moment-by-operator-norm.md), for the moment inequality with the shared witnesses.

The named solution also uses the comparison of real powers for $D_\mu\ge1$.

## Expansion

This is the operator-norm clause of the same claimed statement, using the same witnesses as its moment clause. Work with the operator of the physical sweep, and keep the real upper exponent $p_*$ and the dimension convention explicit. The named proof compares exponents in the decay bound; it does not use a separate claimed implication from a trace or total-variation estimate.

## Sources

- [Named Lean solution `OAI.CubeShuffle.WeightedSweep.weighted_sweep_moments`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/CubeShuffle/WeightedMoments.lean#L19-L62) and [its comparator statement](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/WeightedSweepMoments.lean#L287-L297), at commit `fd4aeeb2`.
- [Comparator configuration](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/WeightedSweepMoments.json); [public record](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json) (`WeightedSweepMoments`); [job run](https://github.com/carlostoledo1891/cert-machine/actions/runs/38051470892/job/114211363258).
- OpenAI, [*Row–column symmetry and contraction of coordinate sweeps*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Row-column-symmetry-and-contraction-of-coordinate-sweeps-September-26-2026/paper.pdf), unrefereed preprint, for context on the row–column estimates.
