# The heap machine's state size is bounded by its step count and the term size

Let $s$ be a closed term of [the weak call-by-value λ-calculus $\mathsf{L}$](weak-call-by-value-lambda-calculus-and-its-cost-measures.md) and let
$\sigma$ be the state [the heap machine](the-heap-machine.md) reaches from $\sigma_s$ in $k$ steps. Then

$$\lVert \sigma \rVert \le (k + 1)\,(3k + 4\lVert s \rVert),$$

with the state size of the heap machine and the term size $\lVert s \rVert$ of
[the calculus](weak-call-by-value-lambda-calculus-and-its-cost-measures.md).

## Remarks

The source's claims beyond the statement above. Forster, Kunze and Roth, Section 3.2
(p. 27:10): "One important feature of this machine is that the size of intermediate states
only depends on the size of the initial term s and the number of machine steps, but not on
$\lVert s \rVert_S$."

## Depends on

- [The heap machine](the-heap-machine.md)
- [The weak call-by-value λ-calculus and its time and space measures](weak-call-by-value-lambda-calculus-and-its-cost-measures.md)

## Proof depends on

The source proves this by induction on the run, bounding each stack and the heap by the steps
taken so far; the invariants are internal to the source.

## Sources

- Yannick Forster, Fabian Kunze and Marc Roth, "The Weak Call-by-Value λ-Calculus Is Reasonable for Both Time and Space", Proceedings of the ACM on Programming Languages 4 (POPL), Article 27, 2020: Lemma 3.4 (heap machine state size). In arXiv:1902.07515v1 this is Theorem 17.
