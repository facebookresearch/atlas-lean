# The heap machine takes linearly many steps

Let $s$ be a closed term of [the weak call-by-value λ-calculus $\mathsf{L}$](weak-call-by-value-lambda-calculus-and-its-cost-measures.md) that
reduces in exactly $k$ β-steps to an abstraction $t$. Then [the heap machine](the-heap-machine.md) started
in $\sigma_s$ reaches, in exactly $4k + 2$ steps, a state $([], [g], H)$ with empty task stack
and one closure $g$ on the value stack, and that closure
[represents](closures-heaps-and-the-unfolding-of-a-closure.md) $t$ relative to the heap $H$, that is $g \mathbin{\rhd_H} t$.

In particular the machine takes $4\lVert s \rVert_T + 2$ steps on a closed term $s$ that has a
normal form, so its step count is linear in the time measure. What it leaves behind is a
shared representation of the normal form, not the normal form written out.

## Depends on

- [The heap machine](the-heap-machine.md)
- [Closures, heaps and the unfolding of a closure](closures-heaps-and-the-unfolding-of-a-closure.md)
- [The weak call-by-value λ-calculus and its time and space measures](weak-call-by-value-lambda-calculus-and-its-cost-measures.md)

## Proof depends on

The source proves this by induction on its big-step characterisation of the time measure,
using its lemmas on heap extension and on unfolding under an extended environment. Those lemmas are
internal to the source.

## Sources

- Yannick Forster, Fabian Kunze and Marc Roth, "The Weak Call-by-Value λ-Calculus Is Reasonable for Both Time and Space", Proceedings of the ACM on Programming Languages 4 (POPL), Article 27, 2020: Section 3 (the two abstract machines; its Lemmas 3.1 to 3.4 are their step and
  state-size bounds). In arXiv:1902.07515v1 this bound is Theorem 16 (heap machine runtime),
  with the big-step time measure of Definition 24 and Lemma 26.
