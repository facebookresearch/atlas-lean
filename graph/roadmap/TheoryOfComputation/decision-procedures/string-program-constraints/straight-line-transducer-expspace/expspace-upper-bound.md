# Exponential-space decision for straight-line transducer constraints

Satisfiability of straight-line string constraints with concatenation, rational transductions and Boolean regular tests is in EXPSPACE. The automata and the transducers are explicitly written parts of the input, not fixed parameters.

Over a finite alphabet, take a straight-line formula $\varphi$ with explicitly written relational assignments and a Boolean combination of NFA membership atoms. Guess one acyclic branch of the reduction. Normalizing a chosen Boolean valuation produces at most exponentially large automata, and the exponential bound on the copy dimension keeps the selected branch at most exponential in $|\varphi|$. A branch is satisfiable for some choice exactly when $\varphi$ is satisfiable. The acyclic decision procedure uses polynomial space in the branch size, so the complete nondeterministic computation uses exponential space in $|\varphi|$. Savitch's theorem gives deterministic exponential space. The transducers here may be genuinely relational.

## Depends on

- [Straight-line string constraints](../straight-line-string-constraints.md)
- [The class EXPSPACE](../../../complexity-classes/time-and-space-complexity-classes/expspace.md)

## Proof depends on

- [Exponentially sized acyclic branches for full straight-line constraints](exponential-acyclic-branches.md)
- [Exponential bound on the copy dimension](exponential-copy-dimension-bound.md)
- [Acyclic transducer constraints: decision and witness bounds](../acyclic-transducer-constraints-are-pspace-complete.md)
- [Savitch's theorem](../../../complexity-classes/savitch.md)

## Sources

- A. W. Lin and P. Barceló, “String solving with word equations and transducers: towards a logic for analysing mutation XSS”, POPL 2016, pp. 123–136, doi:[10.1145/2837614.2837641](https://doi.org/10.1145/2837614.2837641), [full version arXiv:1511.01633v1](https://arxiv.org/abs/1511.01633v1): Theorem 5, Section 4.2.1, Steps 1–3, including the use of Proposition 2 and space determinization.
