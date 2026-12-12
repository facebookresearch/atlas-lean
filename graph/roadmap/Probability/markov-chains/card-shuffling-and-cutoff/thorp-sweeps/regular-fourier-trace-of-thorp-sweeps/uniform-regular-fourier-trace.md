# Uniform regular Fourier trace bound for Thorp sweeps

There is one real $P\ge2$ such that for every integer $d\ge1$, with $N=2^d$,

$$
 \sum_{\lambda\vdash N}D_\lambda\operatorname{Tr}\bigl(|Q_{d,\lambda}|^P\bigr)
 \le 1+N^{-10}.
$$

Here $Q_{d,\lambda}$ is the complex Specht Fourier average of one sweep of $d$ physical Thorp steps, $D_\lambda$ is the block dimension, $|Q|=(Q^*Q)^{1/2}$, and the trace is unnormalized. The sum includes every block, including the trivial and sign representations. The exponent is chosen before the dimension and shape.

## Depends on

- [Physical Thorp pair steps and Specht Fourier averages](../physical-thorp-step-and-specht-averages.md), for the sweep operator.
- [Tabloid Specht modules and all-copy subgroups on occupied boards](../occupied-board-specht-model.md), for the block spaces and their dimensions.

## Proof depends on

- [One integer threshold for the nontrivial tail](uniform-nontrivial-sweep-tail.md) gives $B_d(u)\le N^{-10}$ simultaneously for every $d$ at its threshold $u$.
- [Trace comparison at the even exponent](regular-trace-from-sweep-tail.md) then gives the result with $P=2u$. This is the regular-trace clause of `MainStatement`; its proof chooses the same $P$ for the separate total-variation clause.

## Sources

- OpenAI Math, [`regular_trace_smoothing`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/ThorpRouting/RegularTrace.lean#L69-L87) and the [exact `MainStatement`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/CoordinateTrace.lean#L343-L364), at commit `fd4aeeb2`.
- [Comparator configuration](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/CoordinateTrace.json), [public certificate record](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json) (`CoordinateTrace`), and [checker run](https://github.com/carlostoledo1891/cert-machine/actions/runs/38051470892/job/114211363967).
- OpenAI, [*Random-subspace tests and trace smoothing for coordinate sweeps*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Random-subspace-tests-and-trace-smoothing-for-coordinate-sweeps-September-26-2026/paper.pdf), unrefereed preprint, Theorem 1.1 (p. 2), for the formulation.
