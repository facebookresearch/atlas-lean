# A Turing machine for the heap machine

There is a Turing machine $M_{\mathrm{heap}}$ which, given a number $k$ and a closed term
$s$ of [the weak call-by-value λ-calculus $\mathsf{L}$](weak-call-by-value-lambda-calculus-and-its-cost-measures.md), halts in time
$O(\mathrm{poly}(\lVert s \rVert, k))$ and space $O(\lVert s \rVert \cdot
\mathrm{poly}(k))$. If $s$ has a normal form $t$ and $k \ge 4\lVert s \rVert_T + 2$, it
computes a heap $H$ and a closure $g$ with $g \mathbin{\rhd_H} t$; otherwise it halts in a
distinguished failure state.

The machine is a deterministic multi-tape Turing machine, [bounded in time](../../complexity-classes/time-and-space-classes-on-multi-tape-machines/time-bounded-by.md) and
[bounded in space](../../complexity-classes/time-and-space-classes-on-multi-tape-machines/space-bounded-by.md) as those pages define, with [the space of a
computation](../../complexity-classes/containments-between-time-and-space-classes/space-used.md) read there and the inputs and outputs encoded as [computability in
time and space](../../turing-machines/universal-machines/codes-for-multi-tape-turing-machines/computable-in-time-and-space-iff-exists.md) asks: injective encodings of the data on tapes, here the source's —
a program as one symbol per command with a fifth symbol for de Bruijn indices in unary, and
every other natural number in unary unless the statement calls it binary.

The machine runs [the heap machine](the-heap-machine.md) on $\sigma_s$ for $k$ steps; its bounds
are in $k$ and $\lVert s \rVert$ only.

## Depends on

- [The heap machine](the-heap-machine.md)
- [Closures, heaps and the unfolding of a closure](closures-heaps-and-the-unfolding-of-a-closure.md)
- [The weak call-by-value λ-calculus and its time and space measures](weak-call-by-value-lambda-calculus-and-its-cost-measures.md)
- [Time-bounded multi-tape machines](../../complexity-classes/time-and-space-classes-on-multi-tape-machines/time-bounded-by.md)
- [Space-bounded multi-tape machines](../../complexity-classes/time-and-space-classes-on-multi-tape-machines/space-bounded-by.md)
- [The space of a computation](../../complexity-classes/containments-between-time-and-space-classes/space-used.md)
- [Computability in time and space](../../turing-machines/universal-machines/codes-for-multi-tape-turing-machines/computable-in-time-and-space-iff-exists.md)

## Proof depends on

- [The heap machine's state size is bounded by its step count and the term size](the-heap-machine-state-size-is-bounded-by-its-step-count-and-the-term-size.md)
- [The heap machine takes linearly many steps](the-heap-machine-takes-linearly-many-steps.md)

## Sources

- Yannick Forster, Fabian Kunze and Marc Roth, "The Weak Call-by-Value λ-Calculus Is Reasonable for Both Time and Space", Proceedings of the ACM on Programming Languages 4 (POPL), Article 27, 2020: Theorem 4.2 and its proof, with the opening paragraph of Section 4 for the tape
  encodings. In arXiv:1902.07515v1 this is Theorem 19.
