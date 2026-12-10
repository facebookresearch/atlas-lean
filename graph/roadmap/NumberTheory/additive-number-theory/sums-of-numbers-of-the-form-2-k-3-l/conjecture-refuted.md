# Negation of Erdős Problem 845, as a statement

There is a real number $C > 0$ such that the set of all sums
$\sum_{(k, l) \in B} 2^k 3^l$, where $B$ is a nonempty finite set of pairs of natural numbers such
that $\max_{(k, l) \in B} 2^k 3^l \le C \min_{(k, l) \in B} 2^k 3^l$, does not have natural
density $0$.

Van Doorn and Everts write in their abstract (arXiv:2511.04585v1): "Solving a problem by Erdős, we prove
that every positive integer $n$ can be written as a sum $n = b_{1} + b_{2} + \ldots + b_{r}$ of distinct
$3$-smooth integers with $1 \le b_{1} \lt b_{2} \lt \ldots \lt b_{r} \lt 6b_{1}$."

As of 7 December 2026, the Lean statement `conjecture_refuted` is proved in this library (Lean 4,
Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only `propext`,
`Classical.choice`, `Quot.sound`, as verified at commit 398e3c3677d0b7ad804cbe247d1529e838b1a9ee).

## Sources

- Wouter van Doorn and Anneroos R. F. Everts, *Smooth sums with small spacings*, arXiv:2511.04585v1 (2025), https://arxiv.org/abs/2511.04585v1.
