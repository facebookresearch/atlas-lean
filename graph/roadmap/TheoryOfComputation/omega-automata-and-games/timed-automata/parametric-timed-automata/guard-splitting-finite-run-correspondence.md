# Guard splitting preserves finite runs at original locations

Let $A$ be a parametric timed automaton with every location invariant equal to $\top$, and let $T(A)$ be its guard-to-invariant transformation. Fix a valuation $v$ assigning a nonnegative rational number to each parameter. A finite run starts at the initial location with all clocks zero and takes a nonnegative delay before each discrete edge. Location invariants must hold throughout each delay and at the source and target of each discrete step. The guard is checked before the step's resets, which set the selected clocks to zero. The state at index $0$ is the initial state, and the state at index $i>0$ is the pair of location and clock valuation immediately after the $i$th discrete edge.

For every integer $n\ge 0$, every list $e_1,\ldots,e_n$ of edges of $A$, and every list $s_0,\ldots,s_n$ of pairs consisting of an original location and a nonnegative real clock valuation, the following are equivalent:

1. There is a finite run of $v(A)$ taking exactly $e_1,\ldots,e_n$ and having state $s_i$ at index $i$ for every $0\le i\le n$.
2. There is a finite run of $v(T(A))$ taking exactly $e_1^-,e_1^+,\ldots,e_n^-,e_n^+$ and having state $s_i$ at index $2i$ for every $0\le i\le n$, where $e_i^-,e_i^+$ are the two edges replacing $e_i$.

## Depends on

- [Parametric timed automata](parametric-timed-automata.md)
- [Moving edge guards to intermediate location invariants](guard-to-invariant-transformation.md)

## Proof depends on

None.

## Sources

- É. André, D. Lime and M. Ramparison, "On the expressive power of invariants in parametric timed automata", IEEE ICECCS (2019), pp. 87–96, doi:10.1109/ICECCS.2019.00017; arXiv:1908.06633v1, Section III-B, Lemma 1, p. 4.
