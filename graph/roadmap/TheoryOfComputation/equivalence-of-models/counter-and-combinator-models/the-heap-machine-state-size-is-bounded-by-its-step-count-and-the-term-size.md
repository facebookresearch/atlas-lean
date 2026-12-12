# The heap machine's state size is bounded by its step count and the term size

Let $s$ be a closed term of [the weak call-by-value λ-calculus $\mathsf{L}$](weak-call-by-value-lambda-calculus-and-its-cost-measures.md) and let
$\sigma$ be the state [the heap machine](the-heap-machine.md) reaches from $\sigma_s$ in $k$ steps. Then

$$\lVert \sigma \rVert \le (k + 1)\,(3k + 4\lVert s \rVert),$$

with the state size of the heap machine and the term size $\lVert s \rVert$ of
[the calculus](weak-call-by-value-lambda-calculus-and-its-cost-measures.md).

The bound names only the number of steps taken and the size of the initial term: unlike the
[substitution machine](the-substitution-machine-state-size-matches-the-space-measure.md), the heap machine's state size does not follow the size of the
largest intermediate term. That is what sharing buys, and it is why a simulation that runs
this machine needs a separate argument to stay within the space measure.

## Depends on

- [The heap machine](the-heap-machine.md)
- [The weak call-by-value λ-calculus and its time and space measures](weak-call-by-value-lambda-calculus-and-its-cost-measures.md)

## Proof depends on

The source proves this by induction on the run, bounding each stack and the heap by the steps
taken so far; the invariants are internal to the source.

## Sources

- Yannick Forster, Fabian Kunze and Marc Roth, "The Weak Call-by-Value λ-Calculus Is Reasonable for Both Time and Space", Proceedings of the ACM on Programming Languages 4 (POPL), Article 27, 2020: Section 3 (the two abstract machines; its Lemmas 3.1 to 3.4 are their step and
  state-size bounds). In arXiv:1902.07515v1 this bound is Theorem 17 (heap machine state
  size).
