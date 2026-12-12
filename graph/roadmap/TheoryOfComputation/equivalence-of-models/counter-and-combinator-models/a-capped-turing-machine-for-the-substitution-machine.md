# A capped Turing machine for the substitution machine

There is a Turing machine $M_{\mathrm{subst}}$ which, given two binary numbers $k$ and $m$
and a term $s$ of [the weak call-by-value λ-calculus $\mathsf{L}$](weak-call-by-value-lambda-calculus-and-its-cost-measures.md), halts in time
$O(k \cdot \mathrm{poly}(\min(m, \lVert s \rVert_S)))$ and space $O(\min(m, \lVert s
\rVert_S) + \log m + \log k)$, and ends in one of three ways:

- it outputs a term $t$, and then $s$ has normal form $t$, $m \ge \lVert s \rVert_S$ and $k
  \ge 3\lVert s \rVert_T + 1$;
- it halts in a state named *space bound reached*, and then $m \le 2\lVert s \rVert_S$;
- it halts in a state named *space bound not reached*, and then $k < 3\lVert s \rVert_T + 1$.

The machine is a deterministic multi-tape Turing machine, [bounded in time](../../complexity-classes/time-and-space-classes-on-multi-tape-machines/time-bounded-by.md) and
[bounded in space](../../complexity-classes/time-and-space-classes-on-multi-tape-machines/space-bounded-by.md) as those pages define, with [the space of a
computation](../../complexity-classes/containments-between-time-and-space-classes/space-used.md) read there and the inputs and outputs encoded as [computability in
time and space](../../turing-machines/universal-machines/codes-for-multi-tape-turing-machines/computable-in-time-and-space-iff-exists.md) asks: injective encodings of the data on tapes, here the source's —
a program as one symbol per command with a fifth symbol for de Bruijn indices in unary, and
every other natural number in unary unless the statement calls it binary.

Here $s$ ranges over all terms of the calculus. The machine runs [the substitution
machine](the-substitution-machine.md) on $\tau_s$ for at most $k$ steps, abandoning the run as soon as the next
state is known to exceed size $m$ and before it spends more than $\Theta(m)$ space; the source
notes this is necessary because a program substitution can have size quadratic in the sizes of
the programs it is given. Which of the last two states the machine ends in is not determined
when both bounds are exceeded. For a term with no normal form the source reads $\lVert s
\rVert_T$ as infinite, so the third case cannot be concluded for it and only the last two
states can occur; the bounds are then read through $m$.

## Depends on

- [The substitution machine](the-substitution-machine.md)
- [The weak call-by-value λ-calculus and its time and space measures](weak-call-by-value-lambda-calculus-and-its-cost-measures.md)
- [Time-bounded multi-tape machines](../../complexity-classes/time-and-space-classes-on-multi-tape-machines/time-bounded-by.md)
- [Space-bounded multi-tape machines](../../complexity-classes/time-and-space-classes-on-multi-tape-machines/space-bounded-by.md)
- [The space of a computation](../../complexity-classes/containments-between-time-and-space-classes/space-used.md)
- [Computability in time and space](../../turing-machines/universal-machines/codes-for-multi-tape-turing-machines/computable-in-time-and-space-iff-exists.md)

## Proof depends on

- [The substitution machine's state size matches the space measure up to a factor of two](the-substitution-machine-state-size-matches-the-space-measure.md)
- [The substitution machine takes linearly many steps](the-substitution-machine-takes-linearly-many-steps.md)

## Sources

- Yannick Forster, Fabian Kunze and Marc Roth, "The Weak Call-by-Value λ-Calculus Is Reasonable for Both Time and Space", Proceedings of the ACM on Programming Languages 4 (POPL), Article 27, 2020: Theorem 4.1 and its proof, with the opening paragraph of Section 4 for the tape
  encodings. In arXiv:1902.07515v1 this is Theorem 18.
