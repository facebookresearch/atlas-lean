# Specht operator-norm bound with the Thorp moment witnesses

For each integer $d\ge1$ and Young diagram $\mu$ of size $2^d$, let $D_\mu$ be the dimension of the tabloid Hilbert Specht space. Let $Q_{d,\mu}$ be the Fourier average of one sweep of $d$ independent physical Thorp steps on this space. There exist a positive weight function $W$ on all Young diagrams, a real $p_*\ge2$ and real exponents $p_d$ with $2\le p_d\le p_*$ for every $d\ge1$ that satisfy every conclusion of the [uniform weighted Schatten moment bound](uniform-weighted-schatten-moment-bound.md), namely that for every such $d$ and $\mu$

$$
D_\mu^{3/4}\le W(\mu)\le D_\mu,
\qquad
W(\mu)\|Q_{d,\mu}\|_{S_{p_d}}^{p_d}\le 1,
$$

and that also satisfy, for every such $d$ and $\mu$,

$$
\|Q_{d,\mu}\|_{\mathrm{op}}\le D_\mu^{-3/(4p_*)}.
$$

The operator norm uses the inherited Hilbert norm, and $\|Q\|_{S_p}^p=\sum_i s_i(Q)^p$ with the singular values counted with multiplicity, as in the moment bound. The same $p_*$ works for all dimensions, including $d=1$, and all Specht types are included.

## Depends on

- [Uniform weighted Schatten moment bound for Thorp sweeps](uniform-weighted-schatten-moment-bound.md)
- [Physical Thorp pair steps and Specht Fourier averages](physical-thorp-step-and-specht-averages.md)
- [Tabloid Specht modules and all-copy subgroups on occupied boards](occupied-board-specht-model.md)

## Proof depends on

- The [uniform weighted Schatten moment bound](uniform-weighted-schatten-moment-bound.md), which supplies $W$, $p_*$ and $p_d$ with $D_\mu^{3/4}\le W(\mu)$ and $W(\mu)\|Q_{d,\mu}\|_{S_{p_d}}^{p_d}\le1$ for every $d\ge1$ and every $\mu$ of size $2^d$.
- The [spectral norm is the largest singular value](../../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-value-decomposition/singular-value-decomposition-theorem/op-norm-eq-singular-values-zero.md), so $\|Q\|_{\mathrm{op}}=s_1(Q)$ for the operator $Q$ on a finite-dimensional Hilbert space. For every real $p>0$ this gives $\|Q\|_{\mathrm{op}}^p=s_1(Q)^p\le\sum_i s_i(Q)^p=\|Q\|_{S_p}^p$, because all the terms are nonnegative. At $p=p_d$ this gives $\|Q_{d,\mu}\|_{\mathrm{op}}^{p_d}\le W(\mu)^{-1}\le D_\mu^{-3/4}$, that is, $\|Q_{d,\mu}\|_{\mathrm{op}}\le D_\mu^{-3/(4p_d)}$.
- The [decay exponent comparison](thorp-sweep-decay-exponent-comparison.md), applied with $D=D_\mu\ge1$, $p=p_d$ and $q=p_*$, which gives $D_\mu^{-3/(4p_d)}\le D_\mu^{-3/(4p_*)}$.

## Sources

- [`OAI.CubeShuffle.WeightedSweep.weighted_sweep_moments`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/CubeShuffle/WeightedMoments.lean#L19-L62) states all these conclusions together. The [comparator statement](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/WeightedSweepMoments.lean#L287-L297) specifies the simultaneous conclusions; the [comparator configuration](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/WeightedSweepMoments.json) names the solution and permitted axioms. The [public check record](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json) records `WeightedSweepMoments` as certified in [run 38051470892](https://github.com/carlostoledo1891/cert-machine/actions/runs/38051470892/job/114211363258). The named solution proves the operator-norm bound from the uniform dimension-decay theorem [`uniform_sweep_dimension_decay`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/CubeShuffle/UniformDecay.lean#L142-L161); the proof above does not use that theorem.
- OpenAI, [*Row–column symmetry and contraction of coordinate sweeps*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Row-column-symmetry-and-contraction-of-coordinate-sweeps-September-26-2026/paper.pdf), unrefereed preprint, for context rather than the proof of this bound. Its Consequently sentence after Theorem 1.1 states the operator-norm bound as a consequence of the moment conclusions.
