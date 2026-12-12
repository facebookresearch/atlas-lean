# Acyclic context-free subword constraints are 2NEXPTIME-complete

For explicitly encoded [subword-order string constraints with rational transducers](acyclic-subword-order-constraints-with-transducers.md), in which each membership is given by a pushdown automaton or a nondeterministic finite automaton and the directed dependency graph is acyclic, satisfiability is 2NEXPTIME-complete. Here 2NEXPTIME is the class of decision problems decidable by a nondeterministic Turing machine in time $2^{2^{p(n)}}$ for some polynomial $p$.

The upper bound also holds when concatenation is used in place of shuffle: the source gives a linear translation from concatenation to shuffle that preserves acyclicity. The lower bound already holds when every relational constraint has a singleton right-hand multiset, so it uses no genuine shuffle.

## Depends on

- [Acyclic subword-order constraints with rational transducers](acyclic-subword-order-constraints-with-transducers.md)

## Proof depends on

- [Bounded extended assignments for acyclic subword constraints](bounded-extended-assignments-for-acyclic-subword-constraints.md)
- [Doubly exponentially bounded PCP is 2NEXPTIME-complete](doubly-exponentially-bounded-pcp-is-2nexptime-complete.md)
- [Doubly exponentially bounded PCP reduces to acyclic subword constraints](doubly-exponentially-bounded-pcp-reduces-to-acyclic-subword-constraints.md)

## Sources

- C. Aiswarya, S. Mal and P. Saivasan, "Satisfiability of context-free string constraints with subword-ordering and transducers", 41st International Symposium on Theoretical Aspects of Computer Science (STACS 2024), LIPIcs 289, Article 5, 2024, doi:[10.4230/LIPIcs.STACS.2024.5](https://doi.org/10.4230/LIPIcs.STACS.2024.5): Theorem 5; Remark 9; Section 4, Definition 10, Theorem 11 and Claims 12–16 (lower bound); Section 5, Theorem 17 and Lemma 18 (upper bound).
