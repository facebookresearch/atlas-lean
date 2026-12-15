# Weighted Schatten moment bound for the physical Thorp sweep

For each integer $d\ge 1$ and Young diagram $\mu$ of size $2^d$, let $D_\mu$ be the dimension of the tabloid Hilbert Specht space and $Q_{d,\mu}$ the Fourier average of one sweep of $d$ independent physical Thorp steps. There exist a single positive real-valued function $W$ on all Young diagrams, a real $p_*\ge 2$, and a function $p:\mathbb N\to\mathbb R$ such that $2\le p(d)\le p_*$ for every $d\ge 1$ and, for each such $d$ and $\mu$,

$$
D_\mu^{3/4}\le W(\mu)\le D_\mu,
\qquad
W(\mu)\sum_{i=1}^{D_\mu}s_i(Q_{d,\mu})^{p(d)}\le 1.
$$

The exponent is chosen before the shape, and the singular values $s_i$ are counted with multiplicity and no division by dimension. This includes one-dimensional representations and $d=1$.

## Depends on

- [Physical Thorp pair steps and Specht Fourier averages](../physical-thorp-step-and-specht-averages.md)
- [Tabloid Specht modules and all-copy subgroups on occupied boards](../occupied-board-specht-model.md)
- [Singular values of a linear map](../../../../../LinearAlgebra/matrix-decompositions/singular-values/singular-values.md)
- [Real power of a real number](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)

## Proof depends on

- [Uniform dimension decay of the physical Thorp sweep](physical-thorp-sweep-dimension-decay.md)
- [Schatten moment bound by the operator norm](schatten-moment-by-operator-norm.md)
- [Monotonicity of real powers in the base](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow-le-rpow.md), for the monotonicity step of the pinned proof.

## Sources

- [Named Lean proof `OAI.CubeShuffle.WeightedSweep.weighted_sweep_moments`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/CubeShuffle/WeightedMoments.lean#L19-L62) and [comparator statement](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/WeightedSweepMoments.lean#L287-L297), at commit `fd4aeeb2`.
- [Comparator configuration](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/WeightedSweepMoments.json); [public check record](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json) (`WeightedSweepMoments`); [job run](https://github.com/carlostoledo1891/cert-machine/actions/runs/38051470892/job/114211363258).
