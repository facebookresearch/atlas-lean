# Chain-free and weakly chaining string constraints are decidable

Satisfiability of chain-free string formulas, combining transducer relations, word equations, regular memberships and linear length constraints, is decidable, and so is that of weakly chaining ones.

Use the string formulas and the chain-free and weakly chaining formulas of [chain-free string constraints](chain-free-string-constraints.md).

1. There is an algorithm that decides, given a chain-free formula over a finite alphabet with its automata and transducers written out, whether it is satisfiable.
2. There is such an algorithm for weakly chaining formulas.

## Depends on

- [Chain-free string constraints](chain-free-string-constraints.md)

## Proof depends on

- [Weakly chaining string constraints reduce to chain-free ones](weakly-chaining-string-constraints-reduce-to-chain-free-ones.md)
- [Splitting eliminates concatenation from chain-free string constraints](splitting-eliminates-concatenation-from-chain-free-string-constraints.md)
- [Chain-free concatenation-free string constraints are decidable](chain-free-concatenation-free-string-constraints-are-decidable.md)

## Expansion

Item 1 (Theorem 2 and Section 7 of the conference version; Sections 6–8 of the extended report). Negations are first normalized as in the definition page, with the unequal-length disjuncts for negated length-preserving relations, and the formula is distributed to its disjunctive normal form; the source takes memberships and equations to be expressed by transducer constraints, which it calls no loss of generality. [Splitting](splitting-eliminates-concatenation-from-chain-free-string-constraints.md) gives an equisatisfiable chain-free and concatenation-free formula, and the formula is satisfiable exactly when one of its clauses is, which is decided as for [chain-free concatenation-free string constraints](chain-free-concatenation-free-string-constraints-are-decidable.md).

Item 2 (Theorem 1). A weakly chaining formula is first [transformed into an equisatisfiable chain-free formula](weakly-chaining-string-constraints-reduce-to-chain-free-ones.md), which item 1 decides.

## Sources

- P. A. Abdulla, M. F. Atig, B. P. Diep, L. Holík and P. Janků, "Chain-free string constraints", Automated Technology for Verification and Analysis (ATVA 2019), Lecture Notes in Computer Science 11781, Springer, 2019, pp. 277–293, doi:[10.1007/978-3-030-31784-3_16](https://doi.org/10.1007/978-3-030-31784-3_16): Section 1 (the decision procedure in outline and the summary of contributions) and Sections 5–7 (Theorem 1, Theorem 2 and the decision procedure for chain-free and concatenation-free formulae); extended technical report arXiv:2307.03970v1 (author list there run together as "Mohamed Faouzi Atig Bui Phi Diep"), <https://arxiv.org/abs/2307.03970v1>: Sections 5–8 (Theorem 1, the splitting algorithm, Theorem 2 with its proof, and transducer and length constraints for chain-free, concatenation-free formulas).
