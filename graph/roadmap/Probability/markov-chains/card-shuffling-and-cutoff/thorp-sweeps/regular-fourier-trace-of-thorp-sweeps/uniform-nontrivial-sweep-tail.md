# Uniform operator-norm tail for nontrivial Thorp sweep blocks

For an integer $d\ge1$, put $N=2^d$. Let $Q_{d,\lambda}$ be the complex Specht Fourier average of one physical Thorp sweep for a partition $\lambda\vdash N$, let $D_\lambda$ be the dimension of that block, and set $K_{d,\lambda}=Q_{d,\lambda}^*Q_{d,\lambda}$. For an integer $v\ge1$, define

$$
 B_d(v)=\sum_{\substack{\lambda\vdash N\\\lambda\ne(N)}}D_\lambda^2\,\|K_{d,\lambda}\|_{\mathrm{op}}^v.
$$

There is an integer $u\ge1$ such that $B_d(v)\le N^{-10}$ for every $d\ge1$ and every integer $v\ge u$. The exclusion is only the full-row shape $(N)$, not the sign shape.

## Depends on

- [Physical Thorp pair steps and Specht Fourier averages](../physical-thorp-step-and-specht-averages.md), for $Q_{d,\lambda}$ and a sweep of $d$ physical steps.
- [Tabloid Specht modules and all-copy subgroups on occupied boards](../occupied-board-specht-model.md), for the Hilbert Specht spaces and operator norm.

## Proof depends on

- The palindrome identity in `Q_square` identifies the source's `K` with $Q_{d,\lambda}^*Q_{d,\lambda}$.
- The [level and dimension bounds for the harmonic palindrome](../thorp-harmonic-palindrome-contraction.md) yield `uniform_nonconstant_decay`: combine both using an exponent large enough to absorb $D_\lambda^2$, uniformly over the nontrivial shapes. The estimate persists for larger powers since $\|K_{d,\lambda}\|_{\mathrm{op}}\le1$.
- For the nontrivial shapes let $k=N-\lambda_1$. The resulting summands are at most $N^{-12}4^{-k}$ by `level_shape_term`. Summing over shapes with `shape_weight_sum` bounds the tail by $2N^{-12}\le N^{-10}$ since $N\ge2$.

## Sources

- OpenAI Math, [`Q_square`, `uniform_nonconstant_decay` and `uniform_tail_bound`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/ThorpRouting/TraceDecay.lean#L23-L174), and the [checked trace theorem using the tail bound](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/ThorpRouting/RegularTrace.lean#L69-L87).
- [Comparator configuration](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/CoordinateTrace.json), [public certificate record](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json) (`CoordinateTrace`), and [checker run](https://github.com/carlostoledo1891/cert-machine/actions/runs/38051470892/job/114211363967).
