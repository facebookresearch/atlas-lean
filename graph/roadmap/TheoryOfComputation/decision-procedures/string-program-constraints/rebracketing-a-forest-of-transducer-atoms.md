# Rebracketing a forest of transducer atoms

This node records the proof step between two input descriptions: a conjunction indexed by a forest of variable pairs, and the positive, parenthesized binary fragment of Holík et al.'s Definition 3.1. The former constrains the binary atom occurrences; the latter tests the intersection of the sets of variables of the two children at **every** conjunction.

## Expansion

For the passage from a forest instance to the syntactic input of Theorem 5.3, supply an ordering and parenthesization, verify the one-shared-variable condition at each internal node, and account for the cost and preservation of all assignments. Include disconnected components, unary memberships, and isolated vertices. The comparison concerns a choice of parentheses, not the parentheses of every presentation of the input.

## Depends on

- [Forest conjunctions of binary transducer atoms](forest-conjunctions-of-binary-transducer-atoms.md)
- [Acyclic parenthesized conjunctions of binary transducer atoms](acyclic-binary-transducer-conjunctions.md)

## Proof depends on

None.

## Sources

- A. W. Lin and P. Barceló, [“String solving with word equations and transducers: towards a logic for analysing mutation XSS”](https://doi.org/10.1145/2837614.2837641), POPL 2016, pp. 123–136, [full version](https://arxiv.org/abs/1511.01633v1), §3.2, the graph before Proposition 2.
- L. Holík, P. Janků, A. W. Lin, P. Rümmer and T. Vojnar, [“String constraints with concatenation and transducers solved efficiently”](https://doi.org/10.1145/3158092), *Proceedings of the ACM on Programming Languages* 2 (POPL), Article 4, 2018, [technical report](https://arxiv.org/abs/2010.15975v1), Definition 3.1 and the paragraph following Corollary 5.4 (the two presentations being compared).
