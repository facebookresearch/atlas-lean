# A Turing machine for the heap machine

There is a Turing machine $M_{\mathrm{heap}}$ which, given a number $k$ and a closed term
$s$ of [the weak call-by-value λ-calculus $\mathsf{L}$](weak-call-by-value-lambda-calculus-and-its-cost-measures.md), halts in time
$O(\mathrm{poly}(\lVert s \rVert, k))$ and space $O(\lVert s \rVert \cdot
\mathrm{poly}(k))$. If $s$ has a normal form $t$ and $k \ge 4\lVert s \rVert_T + 2$, it
computes a heap $H$ and a closure $g$ with $g \mathbin{\rhd_H} t$; otherwise it halts in a
distinguished failure state.

The machines are deterministic Turing machines with finitely many tapes over a fixed finite alphabet, their inputs and outputs written on tapes in the source's encodings (programs by one symbol per command and a fifth symbol for de Bruijn indices in unary, and every other natural number in unary unless it is said to be binary); time is the number of steps and space the number of tape cells visited.

The machine runs [the heap machine](the-heap-machine.md) on $\sigma_s$ for $k$ steps. Its bounds are in
$k$ and $\lVert s \rVert$ only, so a caller that does not know $\lVert s \rVert_T$ cannot read
a space bound in terms of $\lVert s \rVert_S$ off this statement.

## Depends on

- [The heap machine](the-heap-machine.md)
- [Closures, heaps and the unfolding of a closure](closures-heaps-and-the-unfolding-of-a-closure.md)
- [The weak call-by-value λ-calculus and its time and space measures](weak-call-by-value-lambda-calculus-and-its-cost-measures.md)
- The Turing-machine model and the tape encodings described above.

## Proof depends on

- [The heap machine takes linearly many steps](the-heap-machine-takes-linearly-many-steps.md)
- [The heap machine's state size is bounded by its step count and the term size](the-heap-machine-state-size-is-bounded-by-its-step-count-and-the-term-size.md)

## Sources

- Yannick Forster, Fabian Kunze and Marc Roth, "The Weak Call-by-Value λ-Calculus Is Reasonable for Both Time and Space", Proceedings of the ACM on Programming Languages 4 (POPL), Article 27, 2020: Theorem 4.2 and its proof. In arXiv:1902.07515v1 this is Theorem 19, with
  Section 4 for the tape encodings.
