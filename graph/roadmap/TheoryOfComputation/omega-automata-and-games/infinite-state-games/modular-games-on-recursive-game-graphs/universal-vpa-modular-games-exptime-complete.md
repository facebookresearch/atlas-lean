# Modular games with universal visibly pushdown winning conditions are EXPTIME-complete

**Theorem (De Crescenzo, La Torre and Velner).** Deciding whether some modular strategy of player 0 is winning in a [visibly pushdown modular game](visibly-pushdown-modular-game-problem.md) whose winning condition is a universal Büchi [visibly pushdown automaton](../../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/visibly-pushdown-languages/buchi-and-co-buchi-visibly-pushdown-automata.md) is complete for the class [EXP](../../../complexity-classes/time-and-space-complexity-classes/exp.md) under [polynomial-time many-one reductions](../../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md), and so is the same question for universal co-Büchi visibly pushdown automata: each of the two problems is in EXP, and every problem in EXP reduces to it in polynomial time.

## Depends on

- [Visibly pushdown modular games](visibly-pushdown-modular-game-problem.md)
- [Büchi and co-Büchi visibly pushdown automata](../../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/visibly-pushdown-languages/buchi-and-co-buchi-visibly-pushdown-automata.md)
- [The class EXP](../../../complexity-classes/time-and-space-complexity-classes/exp.md)
- [Polynomial-time many-one reduction](../../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

- [Modular games with deterministic visibly pushdown winning conditions are EXPTIME-complete](deterministic-vpa-modular-games-exptime-complete.md): the upper bound.
- [Modular games with deterministic or universal Büchi or co-Büchi winning conditions are EXPTIME-complete](finite-state-modular-games-exptime-complete.md): hardness for universal finite-state automata.
- [Transitivity of polynomial-time many-one reductions](../../../np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/poly-many-one-red-trans.md): the lower bound.

## Expansion

This page becomes ready once:

- Every universal visibly pushdown automaton with the Büchi or the co-Büchi condition can be replaced by one with that condition that accepts the same words and has, from each state, exactly two transitions on each letter tagged call or int and exactly two on each letter tagged ret and each top stack symbol (proof prerequisite; not yet stated)
- For universal visibly pushdown automata with the Büchi or the co-Büchi condition in that normal form, the extension of the reduction to finite-state winning conditions in which a new single-exit module of player 1, whose choices player 0 does not see, resolves the automaton's choice between its two transitions (Section 4, p. 267) (proof prerequisite; not yet stated)
- A problem with a polynomial-time many-one reduction to a problem in EXP is in EXP (proof prerequisite; not yet stated)
- The ω-modular game problem for universal Büchi automata, and for universal co-Büchi automata, reduces in polynomial time to the same question for visibly pushdown modular games with universal visibly pushdown automata of the same condition (proof prerequisite; not yet stated)

## Sources

- I. De Crescenzo, S. La Torre and Y. Velner, *Visibly pushdown modular games*, in *GandALF 2014*, Electronic Proceedings in Theoretical Computer Science 161, pp. 260–274, 2014, doi:10.4204/EPTCS.161.22, read as arXiv:1408.5969v1, the proceedings version, <https://arxiv.org/abs/1408.5969v1>: Section 1 (p. 261) and Section 4 (the extension of the reduction to universal automata and Theorem 3, p. 267).
