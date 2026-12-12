# Weak call-by-value normal forms are computed in polynomial time as shared representations

There is a Turing machine which, given a closed term $s$ of [the weak call-by-value λ-calculus
$\mathsf{L}$](weak-call-by-value-lambda-calculus-and-its-cost-measures.md) that has a normal form $t$, computes a heap $H$ and a closure $g$ with
$g \mathbin{\rhd_H} t$, in time $O(\mathrm{poly}(\lVert s \rVert, \lVert s \rVert_T))$ and
space $O(\lVert s \rVert_S)$.

The machine is a deterministic multi-tape Turing machine, [bounded in time](../../complexity-classes/time-and-space-classes-on-multi-tape-machines/time-bounded-by.md) and
[bounded in space](../../complexity-classes/time-and-space-classes-on-multi-tape-machines/space-bounded-by.md) as those pages define, with [the space of a
computation](../../complexity-classes/containments-between-time-and-space-classes/space-used.md) read there and the inputs and outputs encoded as [computability in
time and space](../../turing-machines/universal-machines/codes-for-multi-tape-turing-machines/computable-in-time-and-space-iff-exists.md) asks: injective encodings of the data on tapes, here the source's —
a program as one symbol per command with a fifth symbol for de Bruijn indices in unary, and
every other natural number in unary unless the statement calls it binary.

The output is a [shared representation](closures-heaps-and-the-unfolding-of-a-closure.md) of the normal form, not the normal form
written out. Size explosion is the reason: the closed terms $s_E\,\overline{n}$ of the source
normalize in $\Theta(n)$ β-steps but pass through an intermediate term of size
$\Omega(2^n)$, so a simulation that writes every term out explicitly can take time exponential
in the number of β-steps.

The machine interleaves the two simulations. For $k = 0, 1, 2, \dots$ it sets $m := \lVert s
\rVert \cdot p(k)$, where $O(\lVert s \rVert \cdot p(k))$ is the space bound of [the heap
simulation](a-turing-machine-for-the-heap-machine.md) at $k$, and runs [the capped substitution machine](a-capped-turing-machine-for-the-substitution-machine.md) on $s$, $k$
and $m$. If that computes the normal form $t = \lambda u$, the output is the closure $(\gamma u,
0)$ with the empty heap, which represents $t$. If it reports that the space bound was not reached, $k$ grows by one. If it
reports that the space bound was reached, so that $m \le 2\lVert s \rVert_S$ and the heap
simulation's space $O(\lVert s \rVert \cdot p(k)) = O(m)$ is $O(\lVert s \rVert_S)$, the
machine runs [the heap simulation](a-turing-machine-for-the-heap-machine.md) at that $k$ and outputs its heap and closure if it produced one, and
otherwise $k$ grows by one. Keeping the counter $k$ in binary is what holds the space bound,
by [the bound on the logarithm of the time measure](the-logarithm-of-the-time-measure-is-linear-in-the-space-measure.md).

## Depends on

- [Closures, heaps and the unfolding of a closure](closures-heaps-and-the-unfolding-of-a-closure.md)
- [The weak call-by-value λ-calculus and its time and space measures](weak-call-by-value-lambda-calculus-and-its-cost-measures.md)
- [Time-bounded multi-tape machines](../../complexity-classes/time-and-space-classes-on-multi-tape-machines/time-bounded-by.md)
- [Space-bounded multi-tape machines](../../complexity-classes/time-and-space-classes-on-multi-tape-machines/space-bounded-by.md)
- [The space of a computation](../../complexity-classes/containments-between-time-and-space-classes/space-used.md)
- [Computability in time and space](../../turing-machines/universal-machines/codes-for-multi-tape-turing-machines/computable-in-time-and-space-iff-exists.md)

## Proof depends on

- [A capped Turing machine for the substitution machine](a-capped-turing-machine-for-the-substitution-machine.md)
- [A Turing machine for the heap machine](a-turing-machine-for-the-heap-machine.md)
- [The logarithm of the time measure is linear in the space measure](the-logarithm-of-the-time-measure-is-linear-in-the-space-measure.md)

## Sources

- Yannick Forster, Fabian Kunze and Marc Roth, "The Weak Call-by-Value λ-Calculus Is Reasonable for Both Time and Space", Proceedings of the ACM on Programming Languages 4 (POPL), Article 27, 2020: Theorem 4.3 with its proof, and the size-explosion example $s_E\,\overline{n}$ in
  Section 1.1, with the opening paragraph of Section 4 for the tape encodings.
  In arXiv:1902.07515v1 these are Theorem 20 and Section 1.
- Ugo Dal Lago and Simone Martini, "On Constructor Rewrite Systems and the Lambda Calculus",
  Logical Methods in Computer Science 8(3:12), 2012: Theorem 4.16 (the normal form of a
  term-graph translation is computed in time polynomial in the term size and the number of
  β-steps) and the remark after it that reading back a λ-term from a term graph can take
  exponential time.
