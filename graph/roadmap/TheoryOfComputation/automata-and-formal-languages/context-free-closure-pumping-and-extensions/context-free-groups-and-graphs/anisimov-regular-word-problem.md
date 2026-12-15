# Anisimov's theorem on regular word problems

A finitely generated group has a regular word problem exactly when it is finite.

**Theorem (Anisimov, 1971).** All groups are finitely generated; for a finite generating set $X$ of $G$ with $\pi : (X \cup X^{-1})^{\ast} \to G$ the evaluation map, the *word problem* of $G$ is $W(G, X) = \{w : \pi(w) = 1\}$. For a finitely generated group $G$ and a finite generating set $X$, the language $W(G, X)$ is regular if and only if $G$ is finite.

## Expansion

If $G$ is finite, its Cayley graph with respect to $X$ is a finite automaton (states the group elements, initial and final state $1$) recognizing $W(G, X)$. Conversely, if a DFA with $n$ states recognizes $W(G, X)$, then two words reaching the same state from the initial state have the same right contexts in $W(G, X)$; in particular $u$ and $v$ reaching the same state satisfy $uv^{-1}$-type cancellation: $u u^{-1} \in W$ implies $v u^{-1} \in W$, so $\pi(u) = \pi(v)$. Hence $G$ has at most $n$ elements, by the Myhill–Nerode theorem.

Key unstated prerequisites needed before this node is ready for formalization:

- Cayley graphs of groups as automata
- The Myhill–Nerode theorem
- Word problems of finitely generated groups

## Depends on

- [Kleene's theorem](../../regular-languages-and-finite-automata/kleene-s-theorem/is-regular-iff-exists-regex.md)
- [Novikov–Boone theorem (unsolvability of the word problem)](../../../../GroupTheory/presentations-and-decision-problems/word-problem-for-groups/novikov-unsolvable.md)

## Proof depends on

- [Kleene's theorem](../../regular-languages-and-finite-automata/kleene-s-theorem/is-regular-iff-exists-regex.md)
- [Novikov–Boone theorem (unsolvability of the word problem)](../../../../GroupTheory/presentations-and-decision-problems/word-problem-for-groups/novikov-unsolvable.md)
- [Nerode classes bound the number of DFA states](../../automaton-minimization-and-algebraic-theory/myhill-nerode-theorem/card-nerode-class-le-card-state.md)

## Sources

- A. V. Anisimov, "Group languages", *Cybernetics* 7(4) (1971), 594–601, [https://doi.org/10.1007/BF01071030](https://doi.org/10.1007/BF01071030) (main theorem).
