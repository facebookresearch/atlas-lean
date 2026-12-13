# Deciding local testability of a regular language

Given a finite deterministic automaton over a finite alphabet $A$ for a language $L\subseteq A^+$, it is decidable whether $L$ is locally testable. Compute the syntactic semigroup $S(L)$ from the minimal automaton. The test accepts exactly when, for every idempotent $e\in S(L)$, all elements of $eS(L)e$ are idempotent and commute pairwise.

## Depends on

- [Local testability](../is-locally-testable.md)
- [Syntactic semigroup of a language of nonempty words](../syntactic-semigroup-of-a-language.md)
- [Local monoid at an idempotent](../local-monoid-at-an-idempotent.md)

## Proof depends on

- [Syntactic semigroup criterion for local testability](syntactic-criterion.md)
- [Computing the syntactic semigroup from the minimal automaton](compute-the-syntactic-semigroup.md)
- [Moore's automaton is the minimal automaton](../../../minimization/moore-s-algorithm/reindex-moore-dfa.md)

## Sources

- J.-É. Pin, “Syntactic semigroups,” *Handbook of Formal Languages*, vol. 1 (Springer, 1997), [author’s copy](https://www.irif.fr/~jep/PDF/HandBook.pdf), §3.4, p. 14, §5.3, Theorem 5.19, p. 25, and §5.4, p. 28 of the author’s copy.
- J. A. Brzozowski and I. Simon, [“Characterizations of locally testable events”](https://doi.org/10.1016/S0012-365X%2873%2980005-6), *Discrete Mathematics* 4 (1973), 243–271 (decision problems in the abstract).
