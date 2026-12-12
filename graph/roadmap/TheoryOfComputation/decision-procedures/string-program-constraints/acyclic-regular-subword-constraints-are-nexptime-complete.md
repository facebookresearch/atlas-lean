# Acyclic regular subword constraints are NEXPTIME-complete

For explicitly encoded [subword-order string constraints with rational transducers](acyclic-subword-order-constraints-with-transducers.md), in which every membership is given by a nondeterministic finite automaton and the directed dependency graph is acyclic, satisfiability is [NEXPTIME](../../complexity-classes/time-and-space-complexity-classes/nexp.md)-complete. The transducers remain arbitrary nondeterministic rational transducers of the constraint model; they are not required to be functional, deterministic, length-preserving or non-erasing.

The upper bound also holds when concatenation is used in place of shuffle, through the source's linear acyclicity-preserving translation from concatenation to shuffle.

## Depends on

- [Acyclic subword-order constraints with rational transducers](acyclic-subword-order-constraints-with-transducers.md)
- [The complexity class NEXP](../../complexity-classes/time-and-space-complexity-classes/nexp.md)

## Proof depends on

None.

## Expansion

This node still needs its proof split into the upper and lower bounds. For the upper bound, Section 6 of the full version proves Lemma 27: a satisfiable acyclic regular constraint has a satisfying extended assignment of exponential size, $2^{O(mk\log t)}$, where $m$ is the greatest right-hand multiplicity, $k$ the number of variables and $t$ the greatest state count among its transducers and finite automata. The decision procedure guesses such an assignment and verifies the memberships, transductions and subword-of-shuffle conditions.

For the lower bound, the published STACS paper states that NEXPTIME-hardness already holds for regular acyclic constraints without transducers and attributes this result to the authors' LICS 2022 paper. A proof expansion should first state that transducer-free hardness result from its published source, then use the inclusion of that fragment in the model above. No further claim about the LICS proof is made here.

## Sources

- C. Aiswarya, S. Mal and P. Saivasan, "Satisfiability of context-free string constraints with subword-ordering and transducers", 41st International Symposium on Theoretical Aspects of Computer Science (STACS 2024), LIPIcs 289, Article 5, 2024, doi:[10.4230/LIPIcs.STACS.2024.5](https://doi.org/10.4230/LIPIcs.STACS.2024.5): Section 3, the paragraph before Theorem 5, Theorem 6 and Remark 9; full version arXiv:2401.07996v1, <https://arxiv.org/abs/2401.07996v1>, Section 6 and Lemma 27 (the exponential extended-assignment bound used for the upper bound).
- C. Aiswarya, S. Mal and P. Saivasan, "On the satisfiability of context-free string constraints with subword-ordering", 37th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2022), doi:[10.1145/3531130.3533329](https://doi.org/10.1145/3531130.3533329): the transducer-free NEXPTIME-hardness result, as attributed by Section 3 of the STACS 2024 paper.
