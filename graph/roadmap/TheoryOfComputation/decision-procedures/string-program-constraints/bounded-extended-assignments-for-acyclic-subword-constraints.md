# Bounded extended assignments for acyclic subword constraints

Let $C$ be a satisfiable [acyclic subword-order string constraint](acyclic-subword-order-constraints-with-transducers.md). For every occurrence of a pair $(x,T)$ in a right-hand multiset, introduce a separate output variable $o_i^x$. An *extended assignment* assigns words to the original and output variables so that the original memberships hold, $(\widehat\sigma(x),\widehat\sigma(o_i^x))\in R(T)$ for each occurrence, and every left-hand value is a scattered subword of a shuffle of the output witnesses belonging to that constraint.

Put

- $m$ for the greatest number of right-hand occurrences of one original variable,
- $t$ for the greatest number of states of a transducer,
- $p$ for the greatest number of states of a finite automaton or the greatest number of states plus stack symbols of a pushdown automaton, and
- $k=|V|$.

Take each of these parameters to be at least $1$ when its defining maximum is empty, and set

$$
B=2^{2^{O(m\log t+\log p+\log k)}}.
$$

Let $c$ be the greatest length of a word emitted by one transducer transition, again taken to be at least $1$ if there is no such transition. Then $C$ has a satisfying extended assignment $\widehat\sigma$ such that

$$
|\widehat\sigma(x)|\leq B\quad(x\in V),
\qquad
|\widehat\sigma(o_i^x)|\leq 2ctB
$$

for every output variable $o_i^x$.

## Depends on

- [Acyclic subword-order constraints with rational transducers](acyclic-subword-order-constraints-with-transducers.md)

## Proof depends on

None.

## Sources

- C. Aiswarya, S. Mal and P. Saivasan, "Satisfiability of context-free string constraints with subword-ordering and transducers", 41st International Symposium on Theoretical Aspects of Computer Science (STACS 2024), LIPIcs 289, Article 5, 2024, doi:[10.4230/LIPIcs.STACS.2024.5](https://doi.org/10.4230/LIPIcs.STACS.2024.5): Section 5, the definition of extended assignments preceding Lemma 18, Lemma 18, and its proof through the end of Section 5.
