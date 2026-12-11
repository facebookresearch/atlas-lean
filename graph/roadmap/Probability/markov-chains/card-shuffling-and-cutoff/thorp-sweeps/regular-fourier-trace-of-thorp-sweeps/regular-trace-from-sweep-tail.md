# The regular trace is bounded by one plus the operator-norm tail

For an integer $d\ge1$, put $N=2^d$. Write $Q_{d,\lambda}$ for the complex Specht Fourier average of one physical Thorp sweep, $D_\lambda$ for its block dimension, and $|Q|=(Q^*Q)^{1/2}$. For a real $P\ge2$, write

$$
 \mathcal T_d(P)=\sum_{\lambda\vdash N}D_\lambda\operatorname{Tr}(|Q_{d,\lambda}|^P),
$$

where the trace is unnormalized and the sum includes **all** shapes. For an integer $u\ge1$, write $K_{d,\lambda}=Q_{d,\lambda}^*Q_{d,\lambda}$ and

$$
 B_d(u)=\sum_{\substack{\lambda\vdash N\\\lambda\ne(N)}}D_\lambda^2\|K_{d,\lambda}\|_{\mathrm{op}}^u.
$$

Then

$$
 \mathcal T_d(2u)\le 1+B_d(u).
$$

## Depends on

- [Physical Thorp pair steps and Specht Fourier averages](../physical-thorp-step-and-specht-averages.md) and [tabloid Specht spaces](../occupied-board-specht-model.md).

## Proof depends on

- At even exponent $2u$, the positive-square-root power equals $K_{d,\lambda}^u$. The unnormalized trace of this positive operator is at most $D_\lambda\|K_{d,\lambda}\|_{\mathrm{op}}^u$. The outer dimension weight contributes the second factor of $D_\lambda$.
- The full-row Specht block is the unique trivial block, has dimension one and has $K_{d,(N)}=1$. Its regular-trace contribution is exactly one. All other blocks are accounted for by the tail, including the sign block.

## Sources

- OpenAI Math, [`absoluteTrace_even` and `Q_square`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/ThorpRouting/TraceDecay.lean#L13-L29) and [`trace_power_le_dimension_norm`, `full_row_trace` and `regularTrace_le`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/ThorpRouting/TraceBound.lean#L13-L99).
- [Comparator configuration](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/CoordinateTrace.json), [public certificate record](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json) (`CoordinateTrace`), and [checker run](https://github.com/carlostoledo1891/cert-machine/actions/runs/38051470892/job/114211363967).
