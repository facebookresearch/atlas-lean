# Successful low-product tape runs compress into small block relation networks

For each fixed finite multitape machine whose choice set is finite and nonempty, suppose the choice at a step selects a deterministic local write/move or halt rule based only on scanned symbols and control. Use distinct bit, separator and blank symbols. Its two $n$-bit inputs are most-significant first, either separated on one tape with the standard blank initialization or inserted into two disjoint intervals of an input-independent length-dependent background configuration. The designated output interval on one tape can depend on length. A timely accepting run consumes up to $T$ transitions and uses a choice at the halting test; a schedule specifies $T+1$ choices. Its output is read on the designated interval, not necessarily blank outside it: the run writes the $n$-bit output word $z$ when the $n$ cells of that interval hold the bit symbols of $z$ in order. The target is the lowest $n$ bits of the product in most-significant-first order. The machine is *sound* if for every $n,T$, schedule, input pair and output word, whenever that schedule yields a timely accepting run writing that output, the output is the exact low product word.

**Theorem.** For each such machine there are naturals $D$ and $A\ge1$ and a natural $n_0$ such that the following holds for every $n\ge n_0$ and every deadline $T$. Suppose that

1. some single schedule of length $T+1$ gives, on at least a $2^{-n/100}$ fraction of the $2^{2n}$ input pairs, a timely accepting run writing an $n$-bit output word that differs from the low product word in at most $n/100$ positions; or
2. the machine is sound, and at least a $2^{-n/100}$ fraction of the input pairs have **some** timely accepting schedule whose accepting configuration writes an $n$-bit output word on the designated interval.

Then, with $b=\lfloor\sqrt n\rfloor+1$, there are a $D$-bounded [block relation network](low-product-block-relation-networks.md) $G$ for $(n,b)$ with $|V|\,b\le A\,(b+T+n)$ and a family of relations $R_y$ on $G$ whose good density is at least

$$
2^{-n/100-A(1+T/b)}.
$$

The constants $D$ and $A$ depend only on the machine. In the first case the schedule is the same for all the counted input pairs; in the second the schedule may depend on the input pair, and soundness is what makes the output unique.

## Depends on

- [Block relation networks for the low product bits](low-product-block-relation-networks.md)
- The local tape/schedule semantics above.

## Proof depends on

- The run of a schedule frozen at its first halting test, so that a timely accepting run is a frozen run that stops by the deadline in an accepting state.
- The coarse trace of a run: time cut into $\lfloor T/b\rfloor+1$ epochs of length $b$ and, for each tape and epoch, the change by $-1$, $0$ or $1$ of the block of $b$ cells holding its head, so that there are at most $3^{k(\lfloor T/b\rfloor+1)}$ traces for a machine with $k$ tapes; and a choice of one trace shared by a large part of the successful input pairs.
- The network of consecutive uses of tape blocks and of the controller along a common trace, with its degree and width bounds, and local tables testing the input, the frozen epochs and the output.

## Expansion

Break out the frozen-run description of timely runs, the coarse trace of head motion over epochs of length $\lfloor\sqrt n\rfloor+1$ and the bound on the number of traces, the pigeonhole choice of a common trace with its loss in density, and the construction of the network with its local tables from that trace. Keep the two success notions separate: the attained output is unique because the schedule is fixed in the first case and because the machine is sound in the second.

## Sources

- OpenAI, [the coarse trace bound and the two success notions it covers](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/MultitapeWeakETH/Tables.lean#L80-L91) with its [complete Lean proof `coarseTraceBound`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/MultitapeWeakETH/CoarseTrace.lean#L128-L179), part of the proof of `main_of_weakETH` that the repository's [formalization catalogue](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/formalization.yaml#L1599-L1601) and [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MultitapeWeakETH.json) check with only the axioms `propext`, `Quot.sound` and `Classical.choice`.
- OpenAI, [machine definitions, timely runs, soundness and densities](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MultitapeWeakETH.lean#L177-L383).
