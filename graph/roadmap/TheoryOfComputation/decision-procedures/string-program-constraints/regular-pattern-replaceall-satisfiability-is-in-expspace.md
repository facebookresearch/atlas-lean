# Satisfiability of straight-line replaceAll constraints with regular patterns is in EXPSPACE

When every pattern of replaceAll is a constant regular expression, while subjects and replacements may be variables, satisfiability of straight-line replaceAll constraints with regular-expression memberships is decidable in exponential space.

Fix a finite alphabet $\Sigma$. Consider the class $\mathrm{SL}[\mathrm{replaceAll}]$ of [straight-line replaceAll constraints](straight-line-replaceall-constraints.md) under the [leftmost-longest replaceAll](leftmost-longest-replaceall.md) semantics, restricted to the *regular-expression case*: every pattern term of every replaceAll term is a regular expression over $\Sigma$ (subjects and replacements may be variables or constant words, and concatenation is allowed). Satisfiability of such a formula is decidable in [EXPSPACE](../../complexity-classes/time-and-space-complexity-classes/expspace.md).

This page states only the upper bound. A lower bound for regular constraints given by automata is recorded with the [EXPSPACE fragments with replaceAll, reverse and transducers](expspace-fragments-with-replaceall-reverse-and-transducers.md).

## Depends on

- [Leftmost-longest replaceAll](leftmost-longest-replaceall.md)
- [Straight-line replaceAll constraints](straight-line-replaceall-constraints.md)
- [The class EXPSPACE](../../complexity-classes/time-and-space-complexity-classes/expspace.md)

## Proof depends on

- [Satisfiability of a single-letter replaceAll constraint by guessed state pairs](satisfiability-of-single-letter-replaceall-by-guessed-state-pairs.md)
- [Leftmost-longest parsing automaton](leftmost-longest-parsing-automaton.md)
- [Replacement automaton for a regular pattern](regular-pattern-replacement-automaton.md)
- [Pre-images of regular constraints under replaceAll with regular patterns](preimages-under-replaceall-with-regular-patterns.md)
- [Savitch's theorem](../../complexity-classes/savitch.md)

## Remarks

The source's claims beyond the statement above. "Next, let us assume that L(e0) ≠ {ε}. For simplicity of presentation, we assume ε ∉ L(e0). The case that ε ∈ L(e0) can be dealt with in a slightly more technical albeit similar way." (Section 8, p. 3:20). "For the more general case that the SL[replaceAll] formula C contains more than one occurrence of replaceAll(−, −, −) terms, we still nondeterministically remove the edges in the dependency graph GC in a top-down manner and reduce the satisfiability of C to the satisfiability of a collection of regular constraints for source variables." (Section 8, p. 3:24). "Thus, after the reduction, for each source variable x, E(x) may contain exponentially many elements, and each of them may have a state space of exponential size, […] To solve the nonemptiness problem of the intersection of all these regular constraints, the exponential space is sufficient. Consequently, for the most general case of regular expressions, we still obtain an EXPSPACE upper-bound." (Appendix E, p. 3:32). The source states these steps without proof.

## Sources

- T. Chen, Y. Chen, M. Hague, A. W. Lin and Z. Wu, "What is decidable about string constraints with the ReplaceAll function", Proceedings of the ACM on Programming Languages 2 (POPL), Article 3, 2018, doi:[10.1145/3158091](https://doi.org/10.1145/3158091); full version arXiv:1711.03363v1, <https://arxiv.org/abs/1711.03363v1>: Theorem 4.2 (p. 3:9), which states the result, with Sections 5–8 and Appendices B, D and E as the proof the source gives.
