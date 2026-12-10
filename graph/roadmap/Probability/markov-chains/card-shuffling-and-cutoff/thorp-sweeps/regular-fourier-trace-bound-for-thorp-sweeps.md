# Uniform regular Fourier trace bound for Thorp sweeps

For each integer $d\ge1$, put $N=2^d$. In the complex Specht representation indexed by a partition $\lambda\vdash N$, let $Q_{d,\lambda}$ be the Fourier operator of one coordinate sweep, or $d$ physical Thorp steps, and let $D_\lambda$ be the dimension. Write $|Q|=(Q^*Q)^{1/2}$, and take unnormalized traces. Define the regular trace by

$$\mathcal T_d(P)=\sum_{\lambda\vdash N}D_\lambda\operatorname{Tr}(|Q_{d,\lambda}|^P).$$

The sum includes every Specht block, including the trivial and sign representations. There exists one real $P\ge2$ such that $\mathcal T_d(P)\le 1+N^{-10}$ for every $d\ge1$.

## Depends on

- [Physical Thorp pair steps and Specht Fourier averages](physical-thorp-step-and-specht-averages.md)
- [Tabloid Specht modules and all-copy subgroups on occupied boards](occupied-board-specht-model.md)

## Proof depends on

The uniform bound on the operator-norm tail over nontrivial Specht blocks and the inequality transferring that bound to the regular trace, as used by `uniform_tail_bound` and `regularTrace_le` in the checked solution.

## Expansion

Separate the uniform tail estimate from its use in bounding the trace. Keep the representation multiplicities and account for the one-dimensional trivial block. This is the trace clause of the checked `MainStatement`: the source uses one witness $P$ for both clauses of that theorem.

## Sources

- [Named solution `OAI.ThorpNine.Harmonic.Thorp.LowPlanes.regular_trace_smoothing`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/ThorpRouting/RegularTrace.lean#L69-L87) and [its Lean statement `MainStatement`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/CoordinateTrace.lean#L360-L364), at the certified release.
- [Comparator configuration](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/CoordinateTrace.json); [recorded kernel checks](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json) (`CoordinateTrace`); [successful check job](https://github.com/carlostoledo1891/cert-machine/actions/runs/38051470892/job/114211363967).
- OpenAI, [*Random-subspace tests and trace smoothing for coordinate sweeps*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Random-subspace-tests-and-trace-smoothing-for-coordinate-sweeps-September-26-2026/paper.pdf), unrefereed preprint, Theorem 1.1 (p. 2), for the mathematical formulation.
