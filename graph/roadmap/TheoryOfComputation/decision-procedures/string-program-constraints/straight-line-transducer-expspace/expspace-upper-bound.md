# Exponential-space decision for straight-line transducer constraints

Satisfiability of straight-line string constraints with concatenation, rational transductions and Boolean regular tests is in EXPSPACE. The automata and the transducers are explicitly written parts of the input, not fixed parameters.

Over a finite alphabet, take a straight-line formula $\varphi$ with its explicitly written relational assignments and a Boolean combination of NFA membership atoms. Guess a truth valuation of the distinct atoms making the Boolean part true. Its signed literals have polynomial written size before automata construction. For each negative literal, determinize its NFA by the subset construction (including the empty subset, so transitions are total) and complement acceptance. Flipping the accepting states of a nondeterministic automaton is not complementation. Intersect the resulting positive languages on the same variable by the product construction: transitions on a letter act coordinatewise, as in the [DFA product for symmetric difference](../../decision-procedures-for-finite-automata/symm-diff.md), but a tuple is accepting here when every coordinate accepts. For no tests, use the full language. A single guessed valuation can be checked and normalized in exponential time, with a written result of at most exponential size in $|\varphi|$. A word assignment satisfies the original Boolean part exactly when it satisfies the normalized positive tests for some such valuation.

Next guess only one branch of the copy translation of the normalized constraint. Its dimension is at most exponential in the written input, and its explicit acyclic conjunction has size at most exponential in $|\varphi|$, even accounting for the regular-test automata from the first step. The acyclic satisfiability procedure uses polynomial space in that branch size. The complete nondeterministic computation therefore uses exponential space in $|\varphi|$; Savitch's theorem gives deterministic exponential space. Neither the Boolean disjuncts nor the boundary-state disjuncts have to be materialized as a single formula. The transducers here may be genuinely relational.

## Depends on

- [Straight-line string constraints](../straight-line-string-constraints.md)
- [The class EXPSPACE](../../../complexity-classes/time-and-space-complexity-classes/expspace.md)

## Proof depends on

- [The copy translation preserves assignments after reassembly](assignment-preserving-copy-translation.md)
- [Each chosen copy branch is an acyclic conjunction](acyclic-copy-branches.md)
- [The complement DFA accepts the complement language](../../encoded-finite-automata/mem-language-compl.md)
- [Acyclic transducer constraints: decision and witness bounds](../acyclic-transducer-constraints-are-pspace-complete.md)
- [Savitch's theorem](../../../complexity-classes/savitch.md)

## Sources

- A. W. Lin and P. Barceló, “String solving with word equations and transducers: towards a logic for analysing mutation XSS”, POPL 2016, pp. 123–136, doi:[10.1145/2837614.2837641](https://doi.org/10.1145/2837614.2837641), [full version arXiv:1511.01633v1](https://arxiv.org/abs/1511.01633v1): Theorem 5, Section 4.2.1, Steps 1–3, including the use of Proposition 2 and space determinization.
