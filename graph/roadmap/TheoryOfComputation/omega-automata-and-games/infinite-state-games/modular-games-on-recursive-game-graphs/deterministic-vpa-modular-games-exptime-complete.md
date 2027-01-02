# Modular games with deterministic visibly pushdown winning conditions are EXPTIME-complete

**Theorem (De Crescenzo, La Torre and Velner).** Deciding whether some modular strategy of player 0 is winning in a [visibly pushdown modular game](visibly-pushdown-modular-game-problem.md) whose winning condition is a deterministic Büchi [visibly pushdown automaton](../../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/visibly-pushdown-languages/buchi-and-co-buchi-visibly-pushdown-automata.md) is complete for the class [EXP](../../../complexity-classes/time-and-space-complexity-classes/exp.md) under [polynomial-time many-one reductions](../../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md), and so is the same question for deterministic co-Büchi visibly pushdown automata: each of the two problems is in EXP, and every problem in EXP reduces to it in polynomial time.

## Remarks

The source's claims beyond the statement above. When $G$ has at least one exit and the automaton at least one state, the problem can be solved in time linear in the size of $G$ and exponential in $2k(dg)^2 \log(2kdg)$, where $k \ge 1$ is the total number of exits of the modules of $G$ and the automaton has $d \ge 1$ states and $g$ stack symbols, the bottom symbol $\gamma_\bot$ included (Section 4, p. 267).

## Depends on

- [Visibly pushdown modular games](visibly-pushdown-modular-game-problem.md)
- [Büchi and co-Büchi visibly pushdown automata](../../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/visibly-pushdown-languages/buchi-and-co-buchi-visibly-pushdown-automata.md)
- [The class EXP](../../../complexity-classes/time-and-space-complexity-classes/exp.md)
- [Polynomial-time many-one reduction](../../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

- [Deterministic visibly pushdown winning conditions reduce to finite-state ones](visibly-pushdown-to-finite-state-modular-games.md): the upper bound.
- [Modular games with deterministic or universal Büchi or co-Büchi winning conditions are EXPTIME-complete](finite-state-modular-games-exptime-complete.md): membership and hardness for finite-state automata.
- [Transitivity of polynomial-time many-one reductions](../../../np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/poly-many-one-red-trans.md): the lower bound.

## Expansion

This page becomes ready once:

- A problem with a polynomial-time many-one reduction to a problem in EXP is in EXP (proof prerequisite; not yet stated)
- The ω-modular game problem for deterministic Büchi automata, and for deterministic co-Büchi automata, reduces in polynomial time to the same question for visibly pushdown modular games with deterministic visibly pushdown automata of the same condition (proof prerequisite; not yet stated)

## Sources

- I. De Crescenzo, S. La Torre and Y. Velner, *Visibly pushdown modular games*, in *GandALF 2014*, Electronic Proceedings in Theoretical Computer Science 161, pp. 260–274, 2014, doi:10.4204/EPTCS.161.22, read as arXiv:1408.5969v1, the proceedings version, <https://arxiv.org/abs/1408.5969v1>: Section 1 (p. 261) and Section 4 (Theorem 2 and the reduction before it, pp. 266–267).
