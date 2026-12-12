# Reading off a Boolean normal form from a heap and a closure

Let $\Sigma$ be a finite alphabet with $\{\mathsf{true}, \mathsf{false}\} \subseteq \Sigma$, let $\ulcorner \cdot \urcorner$ be the Scott encoding of strings over $\Sigma$ as terms of the [weak call-by-value λ-calculus](weak-call-by-value-lambda-calculus-and-its-cost-measures.md), and let $b = \max\{\|\ulcorner \mathsf{true} \urcorner\|, \|\ulcorner \mathsf{false} \urcorner\|\}$, a constant that depends only on $\Sigma$. There is a Turing machine that, given a heap $H$ and a closure $g$ with $g \gg_H \ulcorner v \urcorner$ for some $v \in \{\mathsf{true}, \mathsf{false}\}$, outputs $v$ in time $O(\mathrm{poly}(b, \|H\|, \|g\|))$ and space $O(b \cdot (\|g\| + \|H\|))$.

Since $b$ is a constant, the time is polynomial in $\|H\| + \|g\|$ and the space is linear in $\|H\| + \|g\|$.

## Depends on

- [The weak call-by-value λ-calculus and its time and space measures](weak-call-by-value-lambda-calculus-and-its-cost-measures.md)
- [Time-bounded multi-tape machine](../../complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/time-bounded-by.md)
- [Space-bounded multi-tape machine](../../complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/space-bounded-by.md)

## Proof depends on

- [A Turing machine unfolds a heap and a closure into the represented program](unfolding-a-heap-and-closure-into-an-explicit-program.md)

## Expansion

Before this node becomes ready, add or link:

- Heaps, closures, their sizes and the relation $g \gg_H s$ by which a closure represents a term relative to a heap (Forster, Kunze and Roth, Section 2.3 with Definitions 2.7 and 2.8, and Section 3.2 for the sizes, of the published version; Definitions 12 and 13 and Section 3.2 of arXiv:1902.07515v1) (statement prerequisites).
- The encoding of closures and heaps on the tapes of a Turing machine (same source, Section 4 of both versions) (statement prerequisite).
- The Scott encoding of strings over $\Sigma$ as terms (same source, Section 5; Dal Lago and Accattoli, arXiv:1711.10078, Section 4) (statement prerequisite).

## Sources

- Yannick Forster, Fabian Kunze and Marc Roth, "The Weak Call-by-Value λ-Calculus Is Reasonable for Both Time and Space", Proceedings of the ACM on Programming Languages 4 (POPL), Article 27, 2020: the proof of Theorem 1.2 in Section 6, which runs $M_{\mathrm{unf}}$ of Lemma 4.2 on $H$ and $g$, compares the result with $\ulcorner \mathsf{true} \urcorner$ and $\ulcorner \mathsf{false} \urcorner$, and bounds these final steps by time $O(\mathrm{poly}(b, \|H\|, \|g\|))$ and space $O(b \cdot (\|g\| + \|H\|))$ (proof of Theorem 2 of arXiv:1902.07515v1).
