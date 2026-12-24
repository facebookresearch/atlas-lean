# The Černý function

For a positive integer $n$, the **Černý function** returns the maximum reset threshold $C(n)$,
with proofs that some machine attains it and every machine in the class has threshold at most
$C(n)$. The class consists of synchronizing total deterministic automata with $n$ states. Their
alphabets are finite and nonempty, and may vary freely in size. A machine is synchronizing
when it has a finite word whose actions from all pairs of states agree. Its
[reset threshold](reset-threshold.md) is the least length of such a word.

An attaining machine has state set $\{0,\ldots,n-1\}$ and a finite nonempty alphabet. It has a
reset word of length $C(n)$, and no shorter reset word. The bound asserts that for every
automaton in the class, its threshold is attained by a reset word, is at most the length of
any reset word for that automaton, and is at most $C(n)$.
The bundled statement puts the witness alphabet and the carriers in its bound in Lean's base
universe `Type`. The [bound for arbitrary universes](bound-of-card.md) removes the restriction
on the carriers in the bound.

## Related topics

- [The one-state value](cerny-function-one.md)

## Sources

- M. V. Volkov, *List of results on the Černý conjecture and reset thresholds for synchronizing
  automata*, [arXiv:2508.15655v4](https://arxiv.org/abs/2508.15655v4), §1.2, definition of $C(n)$.
