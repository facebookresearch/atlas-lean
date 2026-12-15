# Successful low-product tape runs compress into small block relation networks

The machines are the [scheduled multitape machines for the low product bits](scheduled-multitape-machines-for-low-product-bits.md), with the schedules, timely accepting runs writing an output word, soundness, accurate density and nondeterministic density defined there: a choice at each step selects a local transition rule, and a schedule of choices $s_0,\dots,s_T$ gives a timely accepting run writing $z\in\{0,1\}^n$ when the run under it halts after some $t\le T$ steps, because the rule chosen by $s_t$ has no transition, in an accepting control state with the bits of $z$ on the designated output interval.

**Theorem.** For each such machine there are naturals $D$ and $A\ge1$ and a natural $n_0$ such that the following holds for every $n\ge n_0$ and every deadline $T$. Suppose that

1. some single schedule of length $T+1$ has accurate density at least $2^{-n/100}$: on at least a $2^{-n/100}$ fraction of the $2^{2n}$ input pairs it gives a timely accepting run writing an $n$-bit output word that differs from the low product word in at most $n/100$ positions; or
2. the machine is sound and its nondeterministic density at $(n,T)$ is at least $2^{-n/100}$: at least a $2^{-n/100}$ fraction of the input pairs have **some** schedule of length $T+1$ giving a timely accepting run that writes an $n$-bit output word on the designated interval.

Then, with $b=\lfloor\sqrt n\rfloor+1$, there are a $D$-bounded [block relation network](low-product-block-relation-networks.md) $G$ for $(n,b)$ with $|V|\,b\le A\,(b+T+n)$ and a family of relations $R_y$ on $G$ whose good density is at least

$$
2^{-n/100-A(1+T/b)}.
$$

The constants $D$ and $A$ depend only on the machine. In the first case the schedule is the same for all the counted input pairs; in the second the schedule may depend on the input pair.

## Depends on

- [Scheduled multitape machines for the low product bits](scheduled-multitape-machines-for-low-product-bits.md)
- [Block relation networks for the low product bits](low-product-block-relation-networks.md)

## Proof depends on

None.

## Expansion

Break out the frozen-run description of timely runs, the coarse trace of head motion over epochs of length $\lfloor\sqrt n\rfloor+1$ and the bound on the number of traces, the pigeonhole choice of a common trace with its loss in density, and the construction of the network with its local tables from that trace. Keep the two success notions separate: the attained output is unique because the schedule is fixed in the first case and because the machine is sound in the second.

## Sources

- OpenAI, [the coarse trace bound and the two success notions it covers](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/MultitapeWeakETH/Tables.lean#L80-L91) with its [complete Lean proof `coarseTraceBound`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/MultitapeWeakETH/CoarseTrace.lean#L128-L179), part of the proof of `main_of_weakETH` that the repository's [formalization catalogue](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/formalization.yaml#L1599-L1601) and [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MultitapeWeakETH.json) check with only the axioms `propext`, `Quot.sound` and `Classical.choice`.
- OpenAI, [machine definitions, timely runs, soundness and densities](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MultitapeWeakETH.lean#L177-L383).
