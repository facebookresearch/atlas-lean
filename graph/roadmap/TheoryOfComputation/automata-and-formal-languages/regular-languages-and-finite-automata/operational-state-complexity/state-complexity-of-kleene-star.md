# State complexity of Kleene star

The Kleene star of a regular language whose minimal automaton has n states needs at most three quarters of two to the n states, and this bound is attained over a two-letter alphabet.

**Theorem (Yu, Zhuang and Salomaa, 1994).** A deterministic finite automaton (DFA) over a finite alphabet $\Sigma$ is complete unless stated otherwise, and the state complexity $\mathrm{sc}(L)$ of a regular language $L \subseteq \Sigma^{\ast}$ is the number of states of its minimal complete DFA. For every $n \ge 2$: if $\mathrm{sc}(L) = n$, then $\mathrm{sc}(L^{\ast}) \le 2^{n-1} + 2^{n-2}$; and for every $n \ge 2$ there is a language $L$ over a two-letter alphabet with $\mathrm{sc}(L) = n$ and $\mathrm{sc}(L^{\ast}) = 2^{n-1} + 2^{n-2}$.

## Expansion

Let $A$ be a complete DFA for $L$ with $n$ states, initial state $s$ and final states $F$, and let $F_0 = F \setminus \{s\}$. If $F_0 = \emptyset$, then $L^{\ast}$ is easy: if $F = \emptyset$ then $L = \emptyset$ and $L^{\ast} = \{\varepsilon\}$, with $\mathrm{sc}(L^{\ast}) = 2$; if $F = \{s\}$ then every word of $L$ returns to $s$, so $L^{\ast} = L$ and $\mathrm{sc}(L^{\ast}) = n$; both are at most $2^{n-1} + 2^{n-2}$ for $n \ge 2$. Otherwise $k = |F_0| \ge 1$. The construction for $L^{\ast}$ uses a new initial state $s'$, which is final (it accepts the empty word) and on each letter $a$ moves like $s$, together with the subsets $S$ of states of $A$ reached afterwards, where a subset containing a final state also contains $s$. The subsets are nonempty: $A$ is complete, so the image of a nonempty set is nonempty, and the empty subset is never reached; it must not be confused with the new initial state. The subsets $S$ with $S \cap F_0 \ne \emptyset$ must contain $s$, so the number of admissible nonempty subsets is $(2^{n-k} - 1) + (2^k - 1)\, 2^{n-k-1} = 2^{n-1} + 2^{n-k-1} - 1$, and adding $s'$ gives at most $2^{n-1} + 2^{n-k-1} \le 2^{n-1} + 2^{n-2}$ states. For tightness, a specific binary DFA is given (by the count above it must have exactly one final state other than the initial state) for which all these states are reachable and pairwise distinguishable.

Key unstated prerequisites needed before this node is ready for formalization:

- The subset construction for Kleene star
- Reachability and distinguishability of subsets
- The Myhill–Nerode theorem

## Depends on

- [Nerode classes bound the number of DFA states](../../automaton-minimization-and-algebraic-theory/myhill-nerode-theorem/card-nerode-class-le-card-state.md)
- [Kleene's theorem](../kleene-s-theorem/is-regular-iff-exists-regex.md)

## Proof depends on

- [Nerode classes bound the number of DFA states](../../automaton-minimization-and-algebraic-theory/myhill-nerode-theorem/card-nerode-class-le-card-state.md)
- [Kleene's theorem](../kleene-s-theorem/is-regular-iff-exists-regex.md)

## Sources

- S. Yu, Q. Zhuang and K. Salomaa, "The state complexities of some basic operations on regular languages", *Theoretical Computer Science* 125 (1994), 315–328, [https://doi.org/10.1016/0304-3975(92)00011-F](https://doi.org/10.1016/0304-3975(92)00011-F) (state complexity of star).
