# Straight-line transducer satisfiability is EXPSPACE-complete

Satisfiability of straight-line string constraints with concatenation, rational transductions and Boolean regular tests is EXPSPACE-complete under polynomial-time many-one reductions. The same classification holds for the fragment with only functional transducers.

The input is a straight-line conjunction of single assignments over a finite alphabet, each assigning a concatenation of one or more earlier or free variables, or using an explicitly given finite-state transducer on one such variable. A Boolean combination of NFA membership tests is conjoined to the assignments. A solution assigns a word to every variable so that every assignment and the Boolean constraint hold. The upper bound allows all rational transductions represented by these transducers; the polynomial-time lower-bound reduction lands in the subclass where each transducer represents a partial function. Thus both classifications follow from the same upper bound and the restricted lower bound.

## Depends on

- [Straight-line string constraints](../straight-line-string-constraints.md)
- [The class EXPSPACE](../../../complexity-classes/time-and-space-complexity-classes/expspace.md)

## Proof depends on

- [Exponential-space decision for straight-line transducer constraints](expspace-upper-bound.md)
- [Straight-line satisfiability is EXPSPACE-hard with functional transducers](functional-transducer-hardness.md)

## Sources

- A. W. Lin and P. Barceló, “String solving with word equations and transducers: towards a logic for analysing mutation XSS”, POPL 2016, pp. 123–136, doi:[10.1145/2837614.2837641](https://doi.org/10.1145/2837614.2837641), [full version arXiv:1511.01633v1](https://arxiv.org/abs/1511.01633v1): Theorem 5 and Sections 4.2.1 and 4.2.3, and the appendix for the hardness reduction.
- T. Chen, M. Hague, A. W. Lin, P. Rümmer and Z. Wu, “Decision procedures for path feasibility of string-manipulating programs with complex operations”, POPL 2019, Article 49, doi:[10.1145/3290362](https://doi.org/10.1145/3290362), [full version arXiv:1811.03167v1](https://arxiv.org/abs/1811.03167v1): Section 5.1, paragraph after Proposition 5.4 (functionality in the cited lower bound).
