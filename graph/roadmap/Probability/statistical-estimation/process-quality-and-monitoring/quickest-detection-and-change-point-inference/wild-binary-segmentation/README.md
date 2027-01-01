# When can wild binary segmentation fail?

Let a real signal of length $T\ge2$ be constant between $N\ge0$ jumps,
with jump sizes $\Delta_i>0$ and minimum block length $\delta$. Give each
jump an error radius $0\le r_i<\delta/3$. Suppose the fixed interval list
includes, for each jump, an interval with endpoints in the closed middle
thirds of the two neighboring blocks, measured between successive cut
positions including $0$ and $T$. Add noise whose absolute CUSUM on every
interval at every split is at most $\lambda\ge0$. Use a threshold

$$
\lambda+\sqrt{2}\max_i\Delta_i\sqrt{r_i}\le\zeta
<\sqrt{\delta/6}\min_i\Delta_i-\lambda.
$$

Wild binary segmentation starts on the full signal. Each call picks a
largest absolute data CUSUM over splits of listed intervals contained in
its segment. It stops if there are none or the score is at most $\zeta$;
otherwise it cuts there and repeats on both sides, with arbitrary tie breaking.

If the count is wrong or an ordered estimate misses its radius, some call
bounded by two correctly matched cuts has a jump between their true positions
but cuts outside **all** intervening jumps' radii. The outer boundaries $0,T$
count as exact matches. For the largest intervening jump size $D$, that split
scores at least $D\sqrt{\delta/6}-\lambda$ in absolute value on the data and
at least $D\sqrt{\delta/6}-2\lambda$ on the signal alone. With no jumps only
$\zeta\ge\lambda$ is required, and the procedure makes no cuts.

## Idea

An interval that isolates a jump gives the search a score to beat. It need
not win. The useful question is whether a different interval can beat that
score yet put its split far from every remaining jump. At the other extreme,
two consecutive estimated cuts can leave small pieces of neighboring blocks
inside a segment. The products $\Delta_i\sqrt{r_i}$ measure how much those
pieces can contribute to a contrast.

## Statements

- [A local obstruction to recovery by wild binary segmentation](recursion-obstruction.md)
- [Isolation of change points by random intervals](middle-third-isolation.md) controls the chance that a jump lacks a suitable interval.
- [CUSUM and the two-block least-squares fit](cusum-projection.md) gives the unit contrast and the residual identity.
- [CUSUM loss away from a single change point](single-jump-cusum.md) gives the reference score on an isolating interval.
- [Uniform Gaussian bounds for CUSUMs and interval sums](uniform-gaussian-noise.md) control the noise before any interval is selected.
