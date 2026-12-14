# State complexity of concatenation

Concatenating two regular languages whose minimal automata have m and n states needs at most m times two to the n minus two to the n minus one states, and this bound is attained.

**Theorem (Yu, Zhuang and Salomaa, 1994).** A deterministic finite automaton (DFA) over a finite alphabet $\Sigma$ is complete unless stated otherwise, and the state complexity $\mathrm{sc}(L)$ of a regular language $L \subseteq \Sigma^{\ast}$ is the number of states of its minimal complete DFA. For all $m \ge 1$ and $n \ge 2$: if $\mathrm{sc}(L_1) = m$ and $\mathrm{sc}(L_2) = n$, then $\mathrm{sc}(L_1 L_2) \le m 2^n - 2^{n-1}$; and for all $m \ge 2$ and $n \ge 2$ there are languages $L_1, L_2$ over a three-letter alphabet with $\mathrm{sc}(L_1) = m$, $\mathrm{sc}(L_2) = n$ and $\mathrm{sc}(L_1 L_2) = m 2^n - 2^{n-1}$.

## Expansion

For the upper bound, let $A_1$ be a complete DFA for $L_1$ with $m$ states, $f$ of them final, and $A_2$ a complete DFA for $L_2$ with $n$ states and initial state $s_2$. The subset construction gives a DFA for $L_1L_2$ whose reachable states are pairs $(p, S)$ with $p$ a state of $A_1$ and $S$ a set of states of $A_2$, where $s_2 \in S$ whenever $p$ is final. Hence there are at most $(m - f)\, 2^n + f\, 2^{n-1} = m 2^n - f 2^{n-1}$ such pairs. If $f \ge 1$ this is at most $m 2^n - 2^{n-1}$. If $f = 0$, then $L_1 = \emptyset$, so $L_1 L_2 = \emptyset$ and $\mathrm{sc}(L_1 L_2) = 1 \le m 2^n - 2^{n-1}$. In particular, for $m = 1$ the first language is $\emptyset$ (with $f = 0$, giving $1$) or $\Sigma^{\ast}$ (with $f = 1$, giving at most $2^{n-1}$). For tightness, explicit DFAs over three letters are given for which all pairs allowed by this count are reachable and pairwise distinguishable, verified with the Myhill–Nerode theorem.

Key unstated prerequisites needed before this node is ready for formalization:

- Product and subset constructions for concatenation
- Reachability and distinguishability of states in a DFA
- The Myhill–Nerode theorem

## Depends on

- [Nerode classes bound the number of DFA states](../../automaton-minimization-and-algebraic-theory/myhill-nerode-theorem/card-nerode-class-le-card-state.md)
- [Kleene's theorem](../kleene-s-theorem/is-regular-iff-exists-regex.md)

## Proof depends on

- [Nerode classes bound the number of DFA states](../../automaton-minimization-and-algebraic-theory/myhill-nerode-theorem/card-nerode-class-le-card-state.md)
- [Kleene's theorem](../kleene-s-theorem/is-regular-iff-exists-regex.md)

## Sources

- S. Yu, Q. Zhuang and K. Salomaa, "The state complexities of some basic operations on regular languages", *Theoretical Computer Science* 125 (1994), 315–328, [https://doi.org/10.1016/0304-3975(92)00011-F](https://doi.org/10.1016/0304-3975(92)00011-F) (state complexity of catenation).
