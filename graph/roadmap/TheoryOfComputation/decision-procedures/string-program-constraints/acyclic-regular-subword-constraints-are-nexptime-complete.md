# Acyclic regular subword constraints are NEXPTIME-complete

For explicitly encoded [subword-order string constraints with rational transducers](acyclic-subword-order-constraints-with-transducers.md), in which every membership is given by a nondeterministic finite automaton and the directed dependency graph is acyclic, satisfiability is [NEXPTIME](../../complexity-classes/time-and-space-complexity-classes/nexp.md)-complete. The transducers remain arbitrary nondeterministic rational transducers of the constraint model; they are not required to be functional, deterministic, length-preserving or non-erasing.

The upper bound also holds when concatenation is used in place of shuffle, through the source's linear acyclicity-preserving translation from concatenation to shuffle.

## Depends on

- [Acyclic subword-order constraints with rational transducers](acyclic-subword-order-constraints-with-transducers.md)
- [The complexity class NEXP](../../complexity-classes/time-and-space-complexity-classes/nexp.md)

## Proof depends on

None.

## Sources

- C. Aiswarya, S. Mal and P. Saivasan, "Satisfiability of context-free string constraints with subword-ordering and transducers", 41st International Symposium on Theoretical Aspects of Computer Science (STACS 2024), LIPIcs 289, Article 5, 2024, doi:[10.4230/LIPIcs.STACS.2024.5](https://doi.org/10.4230/LIPIcs.STACS.2024.5): Theorem 6 and Remark 9; full version arXiv:2401.07996v1, <https://arxiv.org/abs/2401.07996v1>, Section 6 and Lemma 27 (the exponential extended-assignment bound used for the upper bound).
