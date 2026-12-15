# Exponential lower bound for determinizing finite automata

The subset construction is optimal: for every n there is an n-state nondeterministic automaton over a two-letter alphabet whose minimal deterministic automaton has exactly two to the n states.

**Theorem (Moore, 1971).** A deterministic finite automaton (DFA) over a finite alphabet $\Sigma$ is complete unless stated otherwise, and the state complexity $\mathrm{sc}(L)$ of a regular language $L \subseteq \Sigma^{\ast}$ is the number of states of its minimal complete DFA. For every $n \ge 1$ there is a nondeterministic finite automaton with $n$ states over a two-letter alphabet whose language $L$ satisfies $\mathrm{sc}(L) = 2^n$. Since the subset construction turns every $n$-state NFA into a complete DFA with at most $2^n$ states, this is the largest possible blow-up.

## Expansion

Moore's automaton has states $\{1, \dots, n\}$; one letter permutes the states cyclically and the other acts nondeterministically so that, starting from the initial subset, the subset construction reaches all $2^n$ subsets of states. Pairwise inequivalence of distinct subsets follows by choosing, for two distinct subsets, a word that rotates a state of their symmetric difference onto the final state while the other subset stays away from it. By the Myhill–Nerode theorem, the minimal DFA then has exactly $2^n$ states.

Key unstated prerequisites needed before this node is ready for formalization:

- The subset construction from NFAs to DFAs
- The Myhill–Nerode theorem and distinguishability of states
- Reachability of all subsets under a cyclic permutation and a merging letter

## Depends on

- [Kleene's theorem](../kleene-s-theorem/is-regular-iff-exists-regex.md)
- [Nerode classes bound the number of DFA states](../../automaton-minimization-and-algebraic-theory/myhill-nerode-theorem/card-nerode-class-le-card-state.md)

## Proof depends on

- [Kleene's theorem](../kleene-s-theorem/is-regular-iff-exists-regex.md)
- [Nerode classes bound the number of DFA states](../../automaton-minimization-and-algebraic-theory/myhill-nerode-theorem/card-nerode-class-le-card-state.md)

## Sources

- F. R. Moore, "On the bounds for state-set size in the proofs of equivalence between deterministic, nondeterministic, and two-way finite automata", *IEEE Transactions on Computers* C-20 (1971), 1211–1214, [https://doi.org/10.1109/T-C.1971.223108](https://doi.org/10.1109/T-C.1971.223108) (the $2^n$ lower bound).
