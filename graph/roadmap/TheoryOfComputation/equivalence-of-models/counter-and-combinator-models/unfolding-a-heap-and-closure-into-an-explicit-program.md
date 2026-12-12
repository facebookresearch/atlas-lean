# A Turing machine unfolds a heap and a closure into the represented program

There is a Turing machine $M_{\mathrm{unf}}$ that, given a heap $H$ and a closure $g$ that represents a term $s$ of the [weak call-by-value λ-calculus](weak-call-by-value-lambda-calculus-and-its-cost-measures.md) relative to $H$ ($g \gg_H s$), computes the program $\gamma s$ that encodes $s$ explicitly, in time $O(\mathrm{poly}(\|s\|, \|H\|, \|g\|))$ and space $O(\|s\| \cdot (\|g\| + \|H\|))$.

Here $\gamma$ compiles a term to a list of the commands $\mathsf{ret}$, $\mathsf{var}\,n$, $\mathsf{lam}$ and $\mathsf{app}$, a closure $(P, a)$ is a program with an address of its environment in the heap, its size is $\|(P, a)\| = \|P\| + a$, and the size of a heap is the sum of the sizes of its entries, a heap entry $(g, a)$ having size $\|g\| + a$.

## Depends on

- [The weak call-by-value λ-calculus and its time and space measures](weak-call-by-value-lambda-calculus-and-its-cost-measures.md)
- [Time-bounded multi-tape machine](../../complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/time-bounded-by.md)
- [Space-bounded multi-tape machine](../../complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/space-bounded-by.md)

## Proof depends on

The proof uses only the definitions listed in Expansion: it computes the unfolding by a recursion on programs that follows the unfolding relation.

## Expansion

Before this node becomes ready, add or link:

- Programs, the compilation $\gamma$ of terms to programs, the relation $P \gg s$ by which a program represents a value, and the size of a program (Forster, Kunze and Roth, Section 2.2, Definitions 2.3 and 2.4 and the size definition after Definition 2.4 of the published version; Definitions 5 and 6 and the size definition after Definition 6 of arXiv:1902.07515v1) (statement prerequisite).
- Heaps, closures, their sizes, the unfolding relation and the relation $g \gg_H s$ by which a closure represents a term relative to a heap (same source, Section 2.3 with Definitions 2.7 and 2.8, and Section 3.2 for the sizes; Definitions 12 and 13 and Section 3.2 of arXiv v1) (statement prerequisites).
- The encoding of programs, natural numbers, closures and heaps on the tapes of a Turing machine, with which its input and output are given (same source, Section 4 of both versions) (statement prerequisite).

## Sources

- Yannick Forster, Fabian Kunze and Marc Roth, "The Weak Call-by-Value λ-Calculus Is Reasonable for Both Time and Space", Proceedings of the ACM on Programming Languages 4 (POPL), Article 27, 2020: Lemma 4.2 and its proof in the appendix (Lemma 22 of arXiv:1902.07515v1).
