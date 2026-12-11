# Specht operator-norm bound with the Thorp moment witnesses

For each integer $d\ge1$ and Young diagram $\mu$ of size $2^d$, let $D_\mu$ be the dimension of the tabloid Hilbert Specht space. Let $Q_{d,\mu}$ be the Fourier average of one sweep of $d$ independent physical Thorp steps on this space. The weight function $W$, real upper exponent $p_*$ and exponents $p_d$ in the [uniform weighted Schatten moment bound](uniform-weighted-schatten-moment-bound.md) can be chosen so that, for every such $d$ and $\mu$,

$$
\|Q_{d,\mu}\|_{\mathrm{op}}\le D_\mu^{-3/(4p_*)}.
$$

The operator norm uses the inherited Hilbert norm. The same $p_*$ works for all dimensions, including $d=1$, and all Specht types are included.

## Depends on

- [Uniform weighted Schatten moment bound for Thorp sweeps](uniform-weighted-schatten-moment-bound.md)
- [Physical Thorp pair steps and Specht Fourier averages](physical-thorp-step-and-specht-averages.md)
- [Tabloid Specht modules and all-copy subgroups on occupied boards](occupied-board-specht-model.md)

## Proof depends on

- The uniform dimension-decay theorem for the physical sweep: one real $b$ with $0<b\le1$ gives $\|Q_{d,\mu}\|_{\mathrm{op}}\le D_\mu^{-b}$ for every $d\ge1$ and every $\mu$ of size $2^d$. The common-witness proof uses this same $b$ to take $W(\mu)=D_\mu$ on all Young diagrams and $p_d=p_*=2/b$.
- [Decay exponent comparison for the Thorp sweep bound](thorp-sweep-decay-exponent-comparison.md), applied with $D=D_\mu\ge1$ and $P=p_*$. This is a comparison of exponents for the physical sweep, not a transfer from a trace or total-variation estimate.

## Sources

- [`uniform_sweep_dimension_decay`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/CubeShuffle/UniformDecay.lean#L142-L161), for the uniform exponent for the physical sweep.
- [`OAI.CubeShuffle.WeightedSweep.weighted_sweep_moments`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/CubeShuffle/WeightedMoments.lean#L19-L62), especially lines 30–36 and 59–62. The [comparator statement](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/WeightedSweepMoments.lean#L287-L297) specifies the simultaneous conclusions; the [comparator configuration](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/WeightedSweepMoments.json) names the solution and permitted axioms. The [public check record](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json) records `WeightedSweepMoments` as certified in [run 38051470892](https://github.com/carlostoledo1891/cert-machine/actions/runs/38051470892/job/114211363258).
- OpenAI, [*Row–column symmetry and contraction of coordinate sweeps*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Row-column-symmetry-and-contraction-of-coordinate-sweeps-September-26-2026/paper.pdf), unrefereed preprint, for context rather than the proof of this bound.
