# Reduction from empty-input non-halting to multi-tape time bounds at least n+1

In the model of [Turing machines running within a time bound](turing-machines-running-within-a-time-bound.md), there is a computable transformation sending each deterministic one-tape Turing machine $H$ to a deterministic multi-tape Turing machine $\tilde{H}$ such that:

- if $H$ never halts on the empty input, then on every input $w$ of length $n$, $\tilde{H}$ halts in exactly $n + 1$ steps;
- if $H$ halts on the empty input (say after $t \ge 1$ steps), then on every input $w$ of length at least $t$, $\tilde{H}$ loops forever and never halts.

In particular, for every function $T : \mathbb{N} \to \mathbb{R}_{\ge 0}$ satisfying $T(n) \ge n + 1$ for all $n \in \mathbb{N}$,

$$
H \text{ does not halt on the empty input}
\iff \tilde{H} \in \mathrm{HALT}_{n + 1}
\iff \tilde{H} \in \mathrm{HALT}_{T(n)}.
$$

## Depends on

- [Turing machines running within a time bound](turing-machines-running-within-a-time-bound.md)
- [Time-bounded multi-tape machine](../../../complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/time-bounded-by.md)
- [Turing computable equals recursive](../../../equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/computable-iff-nonempty-tm2-computable.md): computable functions, here on codes of machines

## Proof depends on

- [Clocked simulation of a one-tape machine on the empty input](clocked-simulation-on-the-empty-input.md): the machine $\tilde{H}$
- [Halting time of the clocked simulation](halting-time-of-the-clocked-simulation.md)
- [The clocked simulation is computable on codes of machines](clocked-simulation-is-computable-on-codes.md)

## Sources

- D. Gajser, "Verifying time complexity of Turing machines", *Theoretical Computer Science* 600:86–97, 2015, doi:[10.1016/j.tcs.2015.07.028](https://doi.org/10.1016/j.tcs.2015.07.028). Numbering of the version read, arXiv:1307.3648v2 (titled "Verifying Time Complexity of Deterministic Turing Machines"): Section 3, Lemma 3.2 and its proof.
