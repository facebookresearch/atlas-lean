# Acyclic subword constraints have doubly exponential small models

Let $C$ be a satisfiable [acyclic subword-order string constraint](acyclic-subword-order-constraints-with-transducers.md). Let $m$ be the greatest number of right-hand occurrences of one variable, $t$ the greatest number of states of a transducer, $p$ the greatest number of states of a finite automaton or the greatest number of states plus stack symbols of a pushdown automaton, and $k$ the number of variables. Taking these parameters to be at least $1$ when a defining maximum is empty, put

$$
B=2^{2^{O(m\log t+\log p+\log k)}}.
$$

Then $C$ has a satisfying assignment $\sigma$ with $|\sigma(x)|\leq B$ for every variable $x$.

## Depends on

- [Acyclic subword-order constraints with rational transducers](acyclic-subword-order-constraints-with-transducers.md)

## Proof depends on

- [Bounded extended assignments for acyclic subword constraints](bounded-extended-assignments-for-acyclic-subword-constraints.md)

## Sources

- C. Aiswarya, S. Mal and P. Saivasan, "Satisfiability of context-free string constraints with subword-ordering and transducers", 41st International Symposium on Theoretical Aspects of Computer Science (STACS 2024), LIPIcs 289, Article 5, 2024, doi:[10.4230/LIPIcs.STACS.2024.5](https://doi.org/10.4230/LIPIcs.STACS.2024.5): Section 5, Theorem 17, with the parameter definitions in its statement; Lemma 18 supplies the extended assignment from which the theorem follows.
