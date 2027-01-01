# Halting time of the clocked simulation

On an input of length $n$, the clocked simulation of a one-tape machine halts after exactly $n + 1$ steps, unless the one-tape machine halts on the empty input within $n$ steps, in which case the simulation runs forever.

Let $H$ be a deterministic one-tape Turing machine, $\tilde{H}$ its [clocked simulation on the empty input](clocked-simulation-on-the-empty-input.md), and $w$ a word of length $n \ge 0$ over the input alphabet of $H$.

1. If $H$, started on the empty input, has not halted after $n$ steps, then $\tilde{H}$ accepts $w$ after exactly $n + 1$ steps.
2. If $H$, started on the empty input, halts after at most $n$ steps, then $\tilde{H}$ never halts on $w$.

For $n = 0$ only the first case occurs, since every machine makes at least one step on every input. Consequently, $\tilde{H}$ halts on every input if and only if $H$ does not halt on the empty input.

## Depends on

- [Turing machines running within a time bound](turing-machines-running-within-a-time-bound.md)
- [Clocked simulation of a one-tape machine on the empty input](clocked-simulation-on-the-empty-input.md)

## Proof depends on

None.

## Sources

- D. Gajser, "Verifying time complexity of Turing machines", *Theoretical Computer Science* 600:86–97, 2015, doi:[10.1016/j.tcs.2015.07.028](https://doi.org/10.1016/j.tcs.2015.07.028). Numbering and printed page of the version read, arXiv:1307.3648v2 (titled "Verifying Time Complexity of Deterministic Turing Machines"): Lemma 3.2 and its proof (p. 6).
