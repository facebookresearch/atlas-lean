# Weak call-by-value normal forms are computed in polynomial time as shared representations

There is a Turing machine which, given a closed term $s$ of [the weak call-by-value λ-calculus
$\mathsf{L}$](weak-call-by-value-lambda-calculus-and-its-cost-measures.md) that has a normal form $t$, computes a heap $H$ and a closure $g$ with
$g \mathbin{\rhd_H} t$, in time $O(\mathrm{poly}(\lVert s \rVert, \lVert s \rVert_T))$ and
space $O(\lVert s \rVert_S)$.

The machines are deterministic Turing machines with finitely many tapes over a fixed finite alphabet, their inputs and outputs written on tapes in the source's encodings (programs by one symbol per command and a fifth symbol for de Bruijn indices in unary, and every other natural number in unary unless it is said to be binary); time is the number of steps and space the number of tape cells visited.

The output is a [shared representation](closures-heaps-and-the-unfolding-of-a-closure.md) of the normal form, not the normal form
written out. Size explosion is the reason: the closed terms $s_E\,\overline{n}$ of the source
normalize in $\Theta(n)$ β-steps but pass through an intermediate term of size
$\Omega(2^n)$, so a simulation that writes every term out explicitly can take time exponential
in the number of β-steps.

The machine interleaves the two simulations. For $k = 0, 1, 2, \dots$ it sets $m := \lVert s
\rVert \cdot p(k)$, where $O(\lVert s \rVert \cdot p(k))$ is the space bound of [the heap
simulation](a-turing-machine-for-the-heap-machine.md) at $k$, and runs [the capped substitution machine](a-capped-turing-machine-for-the-substitution-machine.md) on $s$, $k$
and $m$. If that computes the normal form $t$, the output is the closure $(\gamma t, 0)$ with
the empty heap. If it reports that the space bound was not reached, $k$ grows by one. If it
reports that the space bound was reached, so that $m$, and with it the heap simulation's space
at $k$, is within a constant factor of $\lVert s \rVert_S$, the machine runs [the heap
simulation](a-turing-machine-for-the-heap-machine.md) at that $k$ and outputs its heap and closure if it produced one, and
otherwise $k$ grows by one. Keeping the counter $k$ in binary is what holds the space bound,
by [the bound on the logarithm of the time measure](the-logarithm-of-the-time-measure-is-linear-in-the-space-measure.md).

## Depends on

- [Closures, heaps and the unfolding of a closure](closures-heaps-and-the-unfolding-of-a-closure.md)
- [The weak call-by-value λ-calculus and its time and space measures](weak-call-by-value-lambda-calculus-and-its-cost-measures.md)
- The Turing-machine model and the tape encodings described above.

## Proof depends on

- [A capped Turing machine for the substitution machine](a-capped-turing-machine-for-the-substitution-machine.md)
- [A Turing machine for the heap machine](a-turing-machine-for-the-heap-machine.md)
- [The logarithm of the time measure is linear in the space measure](the-logarithm-of-the-time-measure-is-linear-in-the-space-measure.md)

## Sources

- Yannick Forster, Fabian Kunze and Marc Roth, "The Weak Call-by-Value λ-Calculus Is Reasonable for Both Time and Space", Proceedings of the ACM on Programming Languages 4 (POPL), Article 27, 2020: Theorem 4.3, with the size-explosion example $s_E\,\overline{n}$ in Section 1.1.
  In arXiv:1902.07515v1 these are Theorem 20 and Section 1.
- Ugo Dal Lago and Simone Martini, "On Constructor Rewrite Systems and the Lambda Calculus",
  Logical Methods in Computer Science 8(3:12), 2012: Theorem 4.16 (the normal form of a
  term-graph translation is computed in time polynomial in the term size and the number of
  β-steps) and the remark after it that reading back a λ-term from a term graph can take
  exponential time.
